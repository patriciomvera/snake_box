import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s39197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440961) (lf 7674521149379438624776) (lf 90117)) (node (lf 56628540153895) (lf 128657222615126) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874249) (lf 9150666019036560490540) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720617126) (lf 1144050653250650184) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 614411) (lf 3482023) (lf 8781316788803793485836) (lf 614411)) (node (lf 26941055131661) (lf 7527136358968959959068) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8855446060660679245876) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332567834702) (lf 9150593984532266614870) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10134659219) (lf 1008922873824018516) (lf 7674728322658879438870) (lf 10134659219)) (node (lf 8855301943827497287824) (lf 8486313014205142695976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798002144061571222) (lf 139646433181750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 1130517864806744072) (lf 1859763) (lf 1859763))) (node (node (lf 87971467526284) (lf 136351522422836) (lf 792726999885283370) (lf 87971467526284)) (node (lf 15235326147) (lf 8855491090059883266088) (lf 15235326147) (lf 15235326147)) (node (lf 139653010940110) (lf 1026926274868363328) (lf 139653010940110) (lf 139653010940110)) (node (lf 3195149) (lf 1130517866820010022) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3195211) (lf 7305658325498614562824) (lf 1204359)) (node (lf 2751782949) (lf 139653010145376) (lf 2751782949) (lf 2751782949)) (node (lf 113263389532354) (lf 864790089333997620) (lf 113263389532354) (lf 113263389532354)) (node (lf 66527500738601) (lf 1117004865827717196) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828892453732493) (lf 3359103) (lf 792710507210866700) (lf 918828892453732493)) (node (lf 1062946280693907596) (lf 1053928081825792028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353681) (lf 918839882200645686) (lf 132506252353681) (lf 132506252353681)) (node (lf 131407411994831) (lf 1144039658134208602) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108525670547) (lf 116558702215196) (lf 8191327230915257237530) (lf 117108525670547)) (node (lf 134152566751380) (lf 8855274917277769089064) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709622509781) (lf 1144042956669141046) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798647) (lf 1130517865075179532) (lf 7986798647) (lf 7986798647))) (node (node (lf 123708011454621) (lf 12482838586) (lf 8781650074967428808752) (lf 123708011454621)) (node (lf 117111747289283) (lf 963864884029079596) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709555343520) (lf 8634112159970596012096) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326231) (lf 1130514568956166192) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 7674728314962298044424) (lf 10000343173)) (node (lf 7046832169) (lf 7822176177757792567324) (lf 7046832169) (lf 7046832169)) (node (lf 130305886871693) (lf 1080962874132201524) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630361895557480490) (lf 1035944469373599828) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695889) (lf 1105992) (lf 7969669061156398088212) (lf 1695889)) (node (lf 16040452267) (lf 1026906483659063324) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 128649974579254) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 9150621011627589025888) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 84023517546408279781031942) (lf 117659019165736) (lf 7969786163542802956324) (lf 84023517546408279781031942)) (node (lf 1405158271735988264) (lf 1080956277062434856) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 50033349713947) (lf 8855446063959214129210) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056427) (lf 137998776467478) (lf 2056427) (lf 2056427))) (node (node (lf 12013887651) (lf 136352327729216) (lf 8191327255104513048646) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1035922479140896812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603338648727339076) (lf 1117009263874179144) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260711) (lf 1130522267282505802) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3228009) (lf 8781650052977196253192) (lf 1630343)) (node (lf 58827831894059) (lf 85766739247132) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 963869282344288308) (lf 6375989323) (lf 6375989323)) (node (lf 16175177933) (lf 8855491114249139077204) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 1080956278606266408) (lf 7674755343157132083220) (lf 9731940489)) (node (lf 106114751783081) (lf 9371999917527620468764) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 1080980466318344246) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 9150639029324633423974) (lf 811059) (lf 811059))) (node (node (lf 102265051635858) (lf 123156845821996) (lf 882796793409601574) (lf 102265051635858)) (node (lf 17047224506) (lf 9371900844932887904296) (lf 17047224506) (lf 17047224506)) (node (lf 69825498701911) (lf 8265060184905422045248) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195139) (lf 1130500274231050272) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 123158993305676) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 1026915279752085548) (lf 57729259987013) (lf 57729259987013)) (node (lf 65428391780391) (lf 1117015860944044104) (lf 65428391780391) (lf 65428391780391)) (node (lf 3326257) (lf 7453115184498247565320) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 7453178234893030866952) (lf 286727)) (node (lf 88859811120682653817520134) (lf 15033172058) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033081294923) (lf 98960878780468) (lf 50033081294923) (lf 50033081294923)) (node (lf 57731273498697) (lf 8486457149184428113996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 7969714092754625363980) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 8265006121918684200988) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192781) (lf 8855464075059188760628) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332299202606) (lf 9371981935014948159574) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 128649974726663) (lf 8191246163922941165590) (lf 10403111059)) (node (lf 12550840499) (lf 92363809013800) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 1080987063388209206) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 1130534357481406472) (lf 2007269) (lf 2007269))) (node (node (lf 2080595991) (lf 13690830902) (lf 936842187961401386) (lf 2080595991)) (node (lf 14161633475) (lf 9372026945722454507560) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 1116998268757950528) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211535) (lf 1130534359494672422) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3178833) (lf 8191102041038283653128) (lf 1597587)) (node (lf 26940786663433) (lf 136354743648356) (lf 26940786663433) (lf 26940786663433)) (node (lf 128656686538946) (lf 8412580087702768582708) (lf 128656686538946) (lf 128656686538946)) (node (lf 62129453998121) (lf 8634085144969901506636) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 385041) (lf 3473791) (lf 882782499758440460) (lf 385041)) (node (lf 3288719403) (lf 8265060165114212745244) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 1008911876090232886) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773452495) (lf 1144040757645852762) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136348821) (lf 125354795368476) (lf 7969876233336327274528) (lf 117110136348821)) (node (lf 3691405335) (lf 864783493472190504) (lf 3691405335) (lf 3691405335)) (node (lf 1117015867454570708) (lf 864793389076840506) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16712130775) (lf 1130514567077117972) (lf 16712130775) (lf 16712130775))) (node (node (lf 123158188531856) (lf 123157785346106) (lf 7674755369545411149892) (lf 123158188531856)) (node (lf 117111747289221) (lf 1116987273641377836) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 112156226453576) (lf 15504023779) (lf 15504023779)) (node (lf 3326235) (lf 138000521297968) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 7969885227341442498568) (lf 11074117765)) (node (lf 92919941079177) (lf 774704903854850076) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 8265060178308352278580) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411765419) (lf 1144030862041104468) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 113261375783046) (lf 1106010) (lf 7674539170375017906196) (lf 113261375783046)) (node (lf 1450033) (lf 1116978477548650524) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 112156226453558) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107217) (lf 9150666047623862812768) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 126455112319016) (lf 7969885242734605287460) (lf 1269787)) (node (lf 172627285393450) (lf 918826689000734760) (lf 172627285393450) (lf 172627285393450)) (node (lf 745501) (lf 8855491099955487916090) (lf 745501) (lf 745501)) (node (lf 16779215084) (lf 1130494776270176282) (lf 16779215084) (lf 16779215084))) (node (node (lf 55528357404707) (lf 14362001480) (lf 8781650087062056714310) (lf 55528357404707)) (node (lf 98531217821735768159698950) (lf 8633995055385167888428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307497681061) (lf 1117010363385823304) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195179) (lf 1130525566220091472) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205138888510980100) (lf 3391851) (lf 5903624713299868942348) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 85767947206684) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 9150548929844295155764) (lf 7449862223) (lf 7449862223)) (node (lf 15906480301) (lf 9372026969911710318676) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715081) (lf 954862086109429812) (lf 972858890352525332) (lf 10805715081)) (node (lf 97318390276241) (lf 774711500924616744) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441748167) (lf 1026938369496236086) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 9150666053121420951658) (lf 2056437) (lf 2056437))) (node (node (lf 18143888236557) (lf 12080037940) (lf 891803992664358950) (lf 18143888236557)) (node (lf 1581121) (lf 1035920280117788712) (lf 1581121) (lf 1581121)) (node (lf 69825364418639) (lf 7896161332227578953792) (lf 69825364418639) (lf 69825364418639)) (node (lf 3285391) (lf 1130525562998865952) (lf 3285391) (lf 3285391))) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 1116987273641672748) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214755541699262988326) (lf 1080989262411497544) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473717) (lf 5682263782215928414216) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 7231844327605877866504) (lf 286739)) (node (lf 127005338443943) (lf 16107044954) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 1008905279020384308) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454243881) (lf 9371900864724097204300) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 112711552868493) (lf 3408249) (lf 7231871351402665394188) (lf 112711552868493)) (node (lf 95119232770189) (lf 9371810766343270563868) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487312) (lf 9150639001836842729524) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090831) (lf 1035951066443415642) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161240211) (lf 1080992560946429959) (lf 7969714100451206758426) (lf 14161240211)) (node (lf 12550824083) (lf 1008898681950617640) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348809) (lf 1053967664244621366) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 1130488178260787212) (lf 8523817079) (lf 8523817079))) (node (node (lf 53328528793629) (lf 15033172022) (lf 7674737344151785357360) (lf 53328528793629)) (node (lf 55530236715075) (lf 810742496966901804) (lf 55530236715075) (lf 55530236715075)) (node (lf 123710025179345) (lf 8634085138372831739968) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326223) (lf 1130514568553513002) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3342673) (lf 765686710423339016) (lf 872488965)) (node (lf 57727112241161) (lf 139653681234026) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 918833285130944564) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751456828358694338600) (lf 8486529206778466173004) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 647179) (lf 11275395112) (lf 8781587004781436207116) (lf 647179)) (node (lf 7449468971) (lf 9150503880653881835548) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1116998268757737526) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 1117024657037197402) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087519248530) (lf 139648446742556) (lf 8191246169420499304480) (lf 954862087519248530)) (node (lf 8120623157) (lf 918826688061177896) (lf 8120623157) (lf 8120623157)) (node (lf 136354476007638) (lf 8265096210403906191418) (lf 136354476007638) (lf 136354476007638)) (node (lf 1144050661371723990) (lf 1130494776001740822) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 2886000675) (lf 116561118134336) (lf 8191327254005001420868) (lf 2886000675)) (node (lf 954875284410613892) (lf 9371783753541599313964) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772475619) (lf 1080976068271767624) (lf 15772475619) (lf 15772475619)) (node (lf 3277089) (lf 1130534361507938372) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 7674755336560062316552) (lf 13221798021)) (node (lf 96768366002340) (lf 9371720694350722990108) (lf 96768366002340) (lf 96768366002340)) (node (lf 1062962225558880396) (lf 954862083089530932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 8855446078252865290324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473613) (lf 15436144742) (lf 7674593213570546450452) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 8855446047466539712540) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 1080976068271767606) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507124990160) (lf 9150621013826612281444) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 50031738740763) (lf 139649252048936) (lf 8191120071929467584550) (lf 50031738740763)) (node (lf 12550824091) (lf 8855355982071061905448) (lf 12550824091) (lf 12550824091)) (node (lf 696397) (lf 105559156654144) (lf 696397) (lf 696397)) (node (lf 210015244697694) (lf 1130512368456482842) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 55528894341157) (lf 15435874376) (lf 972891875701358672) (lf 55528894341157)) (node (lf 127008023109831) (lf 8634031084182186917932) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099004218327990436) (lf 126450683035720) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391789) (lf 1130534362850115672) (lf 3391789) (lf 3391789)))) (node (node (node (lf 756683911430455428) (lf 3244399) (lf 6493920523659648335884) (lf 756683911430455428)) (node (lf 129205167022243) (lf 1053928081825644572) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 1035926877187555380) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574827) (lf 1035945568885227606) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14027071633) (lf 9060433974) (lf 7969687076654419230742) (lf 14027071633)) (node (lf 132503030833297) (lf 8633850937998068514856) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415303) (lf 1117010363385823286) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 1130484879457419272) (lf 2056439) (lf 2056439))) (node (node (lf 2214830093) (lf 116560312827956) (lf 8191291208715307974694) (lf 2214830093)) (node (lf 12953452704) (lf 1144006672785293352) (lf 12953452704) (lf 12953452704)) (node (lf 105785658228184424395685918) (lf 8486457142587358347328) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3482023) (lf 1130500274499485732) (lf 3482023) (lf 3482023))) (node (node (lf 125905692565637) (lf 126458065109076) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 8855446056262632734764) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 1080990361923141704) (lf 135805726941383) (lf 135805726941383)) (node (lf 3277113) (lf 7969660047360073564168) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 738665112659066888) (lf 1106053)) (node (lf 1035923583082487942) (lf 126458870415456) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129206509478091) (lf 1144013269854765108) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642341) (lf 1026932871938129996) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552966797) (lf 3506553) (lf 7969759128750899150860) (lf 112711552966797)) (node (lf 130304007577741) (lf 85767947354140) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353743) (lf 102259413696566) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 1144037459110920282) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182836931262867980292) (lf 10469425180) (lf 882790196339834906) (lf 10182836931262867980292)) (node (lf 3557072917) (lf 1144006672784998440) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769429) (lf 1053968763756265526) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 1130496974353940492) (lf 8523800679) (lf 8523800679))) (node (node (lf 10625756967207516225552) (lf 16107044918) (lf 936845486496284720) (lf 10625756967207516225552)) (node (lf 55530236715013) (lf 837764092583657516) (lf 55530236715013) (lf 55530236715013)) (node (lf 123709958062288) (lf 8634103152771341254720) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211543) (lf 138000118644778) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 7969786148149640167432) (lf 1409392645)) (node (lf 2751766537) (lf 6641584557038233780252) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323595) (lf 1008905279020531764) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076604459) (lf 8634040113371674230868) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 1105974) (lf 5682272796012252938260) (lf 647215)) (node (lf 1450159) (lf 8634031075386093895708) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 6040387638) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 8634103170363527299168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256632915856606773254) (lf 105564391079976) (lf 7231871364596804927524) (lf 10256632915856606773254)) (node (lf 4362510377) (lf 1008898681950765096) (lf 4362510377) (lf 4362510377)) (node (lf 6376087579) (lf 1035930175722438714) (lf 6376087579) (lf 6376087579)) (node (lf 16712122612) (lf 1130512368188047382) (lf 16712122612) (lf 16712122612))) (node (node (lf 15235063971) (lf 125357211287616) (lf 909835983359918150) (lf 15235063971)) (node (lf 1026937276964839556) (lf 918828887084433452) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772442787) (lf 1008922871206674504) (lf 15772442787) (lf 15772442787)) (node (lf 3227941) (lf 1130525565549002822) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3408231) (lf 8781587002582412951560) (lf 581639)) (node (lf 96768365985928) (lf 7822230220953321111580) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436465223) (lf 8634031088580233429044) (lf 5436465223) (lf 5436465223)) (node (lf 15906726117) (lf 8855464092651374805076) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 16644104312) (lf 7969876226739257507860) (lf 5435957257)) (node (lf 91882494649641645356941328) (lf 8634112140179386712092) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1098997070629994644) (lf 1008922871206674486) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 132506990543024) (lf 9371999957110039068772) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 85232590957989897410068490) (lf 11543314476) (lf 7305793449980110340134) (lf 85232590957989897410068490)) (node (lf 17114341563) (lf 8265096200508301541416) (lf 17114341563) (lf 17114341563)) (node (lf 1826911) (lf 1116998268757803072) (lf 1826911) (lf 1826911)) (node (lf 17114783967) (lf 137999044902938) (lf 17114783967) (lf 17114783967))) (node (node (lf 99517145063587) (lf 17046683720) (lf 999917871512141912) (lf 99517145063587)) (node (lf 1035945575865442438) (lf 963864884297777196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029942616135) (lf 139646433181768) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211569) (lf 5534653800828964536328) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92368641532038) (lf 3375473) (lf 7674512144379207122956) (lf 92368641532038)) (node (lf 1053944578930204834) (lf 7084387479601361141788) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966972615) (lf 1144013269855060020) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 8412724221582542372950) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1543675923) (lf 116557292929096) (lf 7969759134248457289750) (lf 1543675923)) (node (lf 132504104607889) (lf 810740296735686696) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 126450683035702) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 1130496974085505032) (lf 2056419) (lf 2056419))) (node (node (lf 88521223348365) (lf 125356405981236) (lf 999890383721447462) (lf 88521223348365)) (node (lf 5033746499) (lf 8855464068462118993960) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 9371900858127027437632) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 1130496976098770982) (lf 3260681) (lf 3260681))) (node (node (lf 8412490009117514285188) (lf 139652204838996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 9371981911925203976236) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846534) (lf 1117021358502264904) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440955) (lf 5903633718300100444168) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 7969669054559328321544) (lf 155653)) (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 9372026947921477763116) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870067985174806694) (lf 954875277229064268) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 3359091) (lf 7453178237092054122508) (lf 1155085)) (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 9150593965840568942644) (lf 62127843434569) (lf 62127843434569)) (node (lf 110621361578709332567834670) (lf 9150611998930776129622) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10403094675) (lf 1080980467862077524) (lf 7969876227838769135638) (lf 10403094675)) (node (lf 1466419) (lf 9150395800859894513704) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 1026943867054456886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 1130522262853320712) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 139650057355316) (lf 882798992432857130) (lf 2214846491)) (node (lf 13624729795) (lf 9150638995239772962856) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621446862) (lf 1035933474257322048) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244301) (lf 1130522264866586662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3244363) (lf 7453232278088559411208) (lf 1335431)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576194228418) (lf 7822284277342989189172) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 57731139051561) (lf 1144026463994593356) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918828892453707908) (lf 3383707) (lf 7305793435686459179020) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 1116978477548503068) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898670284) (lf 954868679756480566) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 131407411994799) (lf 1053968763756265562) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117110136283283) (lf 117658213859356) (lf 972862188887408666) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 9371783751342576058408) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 1144046255204073526) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986667575) (lf 1130525561656688652) (lf 7986667575) (lf 7986667575))) (node (node (lf 123708011454609) (lf 116560715481146) (lf 7674737355146901635140) (lf 123708011454609)) (node (lf 125907840311491) (lf 94564040228908) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 9371999937318829768768) (lf 6913040483) (lf 6913040483)) (node (lf 3195163) (lf 1130517867491098672) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 7969876220142187741192) (lf 11074084997)) (node (lf 57727649128457) (lf 8486258964412544385052) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 1116991671688036404) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900137643) (lf 1053958868151517268) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433735) (lf 589835) (lf 8191029990041315360788) (lf 1433735)) (node (lf 1433767) (lf 1035913683048022044) (lf 1433767) (lf 1433767)) (node (lf 5973385285) (lf 131948912115766) (lf 5973385285) (lf 5973385285)) (node (lf 1657386792662138928) (lf 8855491120846208843872) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134634630) (lf 11275026472) (lf 792723701350400036) (lf 10134634630)) (node (lf 1405189058732654632) (lf 1116985074618269736) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 794715) (lf 8634112156672061128762) (lf 794715) (lf 794715)) (node (lf 2056379) (lf 1130534358420930582) (lf 2056379) (lf 2056379))) (node (node (lf 15235113123) (lf 139650862661696) (lf 972886378143219782) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1116987273641525292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339044) (lf 1144030862041055304) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309863) (lf 1130525565817438282) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1071931485487693832) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 918820090991263772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8265105214304626065460) (lf 7449731147) (lf 7449731147)) (node (lf 16175177901) (lf 9150639019429028773972) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 94564040146951) (lf 7969903248337021779988) (lf 10805715085)) (node (lf 132503030849705) (lf 9150666010240467468316) (lf 132503030849705) (lf 132503030849705)) (node (lf 65427317907479) (lf 1117009263874179126) (lf 65427317907479) (lf 65427317907479)) (node (lf 679987) (lf 9371999958209550696550) (lf 679987) (lf 679987))) (node (node (lf 12483518610) (lf 125355869110316) (lf 7674737338654227218470) (lf 12483518610)) (node (lf 139650863153326) (lf 963862685274521640) (lf 139650863153326) (lf 139650863153326)) (node (lf 69825498701855) (lf 8412634137495366893632) (lf 69825498701855) (lf 69825498701855)) (node (lf 3219847) (lf 1130512368859136032) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 125358016593996) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 1035922479141044268) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 1144037459110920264) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375413) (lf 7674476113383164837896) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 7674539163777948139528) (lf 155659)) (node (lf 88859811120685952419553286) (lf 15301640282) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 954862082686631988) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273498665) (lf 8634031101774372962380) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 720652913172807692) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 8412580074508629049372) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 9371972909123995729972) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361574202983892762670) (lf 9150666042126304673878) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013723795) (lf 139646433181703) (lf 7969930271034297679894) (lf 12013723795)) (node (lf 12148170915) (lf 918826688061030440) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 1117015860944044086) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007253) (lf 1103463281961631756) (lf 2007253) (lf 2007253))) (node (node (lf 6375596059) (lf 14227767350) (lf 972870984980430890) (lf 6375596059)) (node (lf 15235375299) (lf 6862999537914772619308) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 1144019866924826688) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 1130500274902138922) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3211601) (lf 747672311913824264) (lf 1597603)) (node (lf 57727649128487) (lf 139653278580836) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 8486367063997741006900) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 8855446073854818779212) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 3506559) (lf 891789699013197836) (lf 647185)) (node (lf 3288719399) (lf 8412634117704157593628) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 1026926274868150326) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140203773452463) (lf 1080992560946430042) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283269) (lf 128653330300956) (lf 8191237162221244547104) (lf 117110136283269)) (node (lf 3691307031) (lf 8412580081105698816040) (lf 3691307031) (lf 3691307031)) (node (lf 123159866687700) (lf 8265006138411358617658) (lf 123159866687700) (lf 123159866687700)) (node (lf 17114783975) (lf 1130534358286712852) (lf 17114783975) (lf 17114783975))) (node (node (lf 1335331) (lf 125356808634426) (lf 909834883848290372) (lf 1335331)) (node (lf 125907840311429) (lf 1144008871808253996) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 1008918473160097864) (lf 15772459235) (lf 15772459235)) (node (lf 3178785) (lf 1130534360165761072) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 8191246156226359771144) (lf 13221601413)) (node (lf 97318121824393) (lf 8486276978811053899804) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062963875027697860) (lf 8486421107193269551156) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 129207851638955) (lf 8412724220483030745172) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 15033491552) (lf 7969687075554907602964) (lf 1187857)) (node (lf 62125695672361) (lf 1144000075715526684) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530389) (lf 1008918473160097846) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192107185) (lf 9372026976508780085344) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437673631771) (lf 128654135607336) (lf 8191246171619522560036) (lf 32437673631771)) (node (lf 172627285393434) (lf 8265060171711282511912) (lf 172627285393434) (lf 172627285393434)) (node (lf 794709) (lf 9371999934020294885434) (lf 794709) (lf 794709)) (node (lf 2089087) (lf 1130496975293464602) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 737352) (lf 1071965570348154950) (lf 29140078370853)) (node (lf 118211393151171) (lf 7896161321232462676012) (lf 118211393151171) (lf 118211393151171)) (node (lf 130307497435301) (lf 1144031961552699464) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244331) (lf 138002668781648) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79791760605864921497911300) (lf 3441003) (lf 6051198665889813790732) (lf 79791760605864921497911300)) (node (lf 129205167038635) (lf 1008892084880850972) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 9371909858729212428340) (lf 14027448523) (lf 14027448523)) (node (lf 8855504637150434525356) (lf 9372062998708729348180) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879456905) (lf 1116991672695062580) (lf 8781623037976501747732) (lf 11879456905)) (node (lf 132503030833321) (lf 8264916056523206393896) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881991) (lf 1035945568885194806) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 9372063010803357253738) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 105565196386356) (lf 8191264187117543702566) (lf 15944730714125)) (node (lf 4362477601) (lf 1053934678895706152) (lf 4362477601) (lf 4362477601)) (node (lf 69825364418591) (lf 954868680159297600) (lf 69825364418591) (lf 69825364418591)) (node (lf 3318163) (lf 1130534359092019232) (lf 3318163) (lf 3318163))) (node (node (lf 125905424130181) (lf 14227816532) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745223) (lf 1144008871808548908) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526599) (lf 1117018059967332424) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178809) (lf 7305577260705321746440) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7305631303900850290696) (lf 548883)) (node (lf 783718705347707014) (lf 16643981402) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 99740291233317385855918090) (lf 1026919677798301748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66527500755017) (lf 963882476483821644) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 3424633) (lf 7674593209172499939340) (lf 95118293049477)) (node (lf 130303739125925) (lf 918820090991411228) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553901350691461298454544) (lf 9150666023434607001652) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192090799) (lf 1053965465221333082) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 92369446043676) (lf 8191075029336124031002) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 1026913080728535080) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769431) (lf 1080989262411497526) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 1130491476795719692) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625612834976808796176) (lf 15301640246) (lf 7969885249331675054128) (lf 10625612834976808796176)) (node (lf 46734412161093) (lf 8264952087519248678956) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 8855446067257749012544) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 1130517867088445482) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 7231916385199915925512) (lf 1409359877)) (node (lf 3288670245) (lf 136355548954736) (lf 3288670245) (lf 3288670245)) (node (lf 5167996941) (lf 954862082686779444) (lf 5167996941) (lf 5167996941)) (node (lf 108807751488355205487591464) (lf 8855464088253328293964) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 385031) (lf 11274616843) (lf 8191327223218675843084) (lf 385031)) (node (lf 7449468967) (lf 954848888949997596) (lf 7449468967) (lf 7449468967)) (node (lf 6107619411) (lf 112155286896694) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762097385646) (lf 1144046255204073562) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087049461892) (lf 94569274638376) (lf 891800694129475616) (lf 954862087049461892)) (node (lf 4362526761) (lf 954855485617012776) (lf 4362526761) (lf 4362526761)) (node (lf 136354476007636) (lf 8855392020763685584954) (lf 136354476007636) (lf 136354476007636)) (node (lf 2039929) (lf 1130496975025029142) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 117660629778496) (lf 972885278631592004) (lf 11208532131)) (node (lf 1026932878448541828) (lf 7822284272944942678060) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007363) (lf 1117004865827602504) (lf 15504007363) (lf 15504007363)) (node (lf 3293473) (lf 1130514570432561222) (lf 3293473) (lf 3293473)))) (node (node (node (lf 73735) (lf 3506533) (lf 909801898499457032) (lf 73735)) (node (lf 792726454291169416) (lf 810733698457960476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027648652) (lf 8265096207105371308084) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224435015574619766954) (lf 9150593983432754987092) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5435957261) (lf 15435874315) (lf 7305676346494193844244) (lf 5435957261)) (node (lf 91882494649641645491191848) (lf 9150593952646429409308) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098997070630109332) (lf 1144026463994478646) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507124990128) (lf 9371981942711529554020) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85231410240267290920763402) (lf 98967589650476) (lf 765703203097755686) (lf 85231410240267290920763402)) (node (lf 12550758555) (lf 9150503887250951602216) (lf 12550758555) (lf 12550758555)) (node (lf 696349) (lf 1008911876090298432) (lf 696349) (lf 696349)) (node (lf 210015244632158) (lf 1130514567479771162) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 88253503491431971867082756) (lf 15704342600) (lf 8781623070961850581072) (lf 88253503491431971867082756)) (node (lf 963883583311200390) (lf 8855392013067104190508) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9003074083391570215076) (lf 128649974726728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 1130534363252768862) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 7231790286609372577804) (lf 79174032212100)) (node (lf 837765199746654370) (lf 1080949679992520732) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13893198023) (lf 1053941275965472820) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929871) (lf 1053959967663145046) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027202705) (lf 131950455947318) (lf 8191075027137100775446) (lf 14027202705)) (node (lf 106114751733905) (lf 9371720700947792756776) (lf 106114751733905) (lf 106114751733905)) (node (lf 119311441649815) (lf 1144031961552699446) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 1130485978969063432) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 117659824472116) (lf 936839988938145830) (lf 88521223397525)) (node (lf 1597507) (lf 8486511172588747358248) (lf 1597507) (lf 1597507)) (node (lf 105785658223678075989245982) (lf 8634031095177303195712) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178761) (lf 1130514568150859812) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436549) (lf 128657088397396) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 8634112148975479734316) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 1117019159478976584) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309881) (lf 8191020976244990836744) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 6272640657369000624136) (lf 1204357)) (node (lf 1035923583015338118) (lf 128657893703776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 837768491569725492) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454227529) (lf 1035940071327088716) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774704907479523460) (lf 3187075) (lf 765688909446594572) (lf 774704907479523460)) (node (lf 130303739076749) (lf 1008892084880998428) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 1035930175722176566) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 1035953265466703962) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981046450943836164) (lf 102265050841116) (lf 7969885237237047148570) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 7822257249148155150376) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426865737) (lf 1080990361923141686) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800663) (lf 1130500272888872972) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625756967207516209168) (lf 16643981366) (lf 8191327243009885143088) (lf 10625756967207516209168)) (node (lf 55531042086981) (lf 864785690750533676) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062240) (lf 8855464081656258527296) (lf 123709958062240) (lf 123709958062240)) (node (lf 3227927) (lf 1130534359763107882) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 792708308187611144) (lf 4630618117)) (node (lf 7046766629) (lf 756690502929416220) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 1026919677798449204) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098570) (lf 8855401042256591503444) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81605370723245044590002182) (lf 442379) (lf 7305586274501646270484) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8855392004271011168284) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 123151745351734) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913457) (lf 9150612004428334268512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777031044682629126) (lf 11274879016) (lf 747687705076613156) (lf 10256777031044682629126)) (node (lf 8120705077) (lf 1026913080728682536) (lf 8120705077) (lf 8120705077)) (node (lf 6107586635) (lf 1053944574500356154) (lf 6107586635) (lf 6107586635)) (node (lf 136905708437720) (lf 1130514567211335702) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11476983971) (lf 126456722931776) (lf 7969930297422576746566) (lf 11476983971)) (node (lf 1630279) (lf 954857684640268332) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 1026937269984591944) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162407) (lf 138001997692998) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3424615) (lf 8191327221019652587528) (lf 1122439)) (node (lf 1400875) (lf 810733700873879580) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8855392017465150701620) (lf 6376005711) (lf 6376005711)) (node (lf 15906726093) (lf 9371972926716181774420) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288604689) (lf 17046757502) (lf 7453376399873705295892) (lf 3288604689)) (node (lf 97318524526761) (lf 8855473069064303984668) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 1026937269984591926) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 9150666049822886068324) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 116559775957036) (lf 7674728331454972461094) (lf 102814874558611)) (node (lf 17114341551) (lf 8412670153098246389800) (lf 17114341551) (lf 17114341551)) (node (lf 53332690034775) (lf 1144019866924679232) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114718431) (lf 1130534358689366042) (lf 17114718431) (lf 17114718431))) (node (node (lf 125905424130211) (lf 116561923440716) (lf 1071975465952804952) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 8265105209906579554348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029942616103) (lf 1026943867054456904) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244337) (lf 5682227753418909384712) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106507) (lf 3408241) (lf 7969660049559096819724) (lf 106507)) (node (lf 1053944579064422562) (lf 8633913981795782049820) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 8412724202890844700724) (lf 16040714439) (lf 16040714439)) (node (lf 61030076833871) (lf 8486511197877514797142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812111379) (lf 131950455947336) (lf 7969786155846221561878) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 7822230227550390878248) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 135804653068439) (lf 128649974726710) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056403) (lf 1130500272620437512) (lf 2056403) (lf 2056403))) (node (node (lf 87971467575444) (lf 126455917625396) (lf 8781650069469870669862) (lf 87971467575444)) (node (lf 13356277955) (lf 9150611973642008690728) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579599) (lf 963875879414054976) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293449) (lf 1130500274633703462) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 14362034262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 8855491092258906521644) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 1144042956669141064) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473723) (lf 6124994647185017716744) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 675614717875765256) (lf 286725)) (node (lf 88858040197222780681601030) (lf 136353804124246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485877828) (lf 9372062976718496792620) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243941) (lf 8265096220299510841420) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42334217805837) (lf 3391859) (lf 7969687071156861091852) (lf 42334217805837)) (node (lf 26941055082509) (lf 7896071240443822080028) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 9371954894725486215220) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 9371972927815693402198) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 1117009264881107028) (lf 882787997316579350) (lf 12013707411)) (node (lf 3691421747) (lf 9371756729744811786280) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 1035951066443415606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056518695862450) (lf 1130525561388253192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214846487) (lf 12885426230) (lf 7969885246033140170794) (lf 2214846487)) (node (lf 14161600707) (lf 9371999924124690235432) (lf 14161600707) (lf 14161600707)) (node (lf 139652943757518) (lf 1053947873035239488) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326221) (lf 1130525563401519142) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3260747) (lf 7674593206973476683784) (lf 1597575)) (node (lf 57727112241189) (lf 128658162139236) (lf 57727112241189) (lf 57727112241189)) (node (lf 128656686547147) (lf 864790090541957172) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642313) (lf 8412724216084984234060) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 139275) (lf 3408255) (lf 7674728317161321299980) (lf 139275)) (node (lf 1062946280693858444) (lf 7822338307344378200092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1008921229322190992) (lf 963875879145439286) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773485263) (lf 1080990361923141722) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626117) (lf 10469720092) (lf 747685506053357600) (lf 99516339626117)) (node (lf 134152566636692) (lf 864783492264230952) (lf 134152566636692) (lf 134152566636692)) (node (lf 136904298930391) (lf 1144050653250650166) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114800375) (lf 1130534357749841932) (lf 17114800375) (lf 17114800375))) (node (node (lf 105563922071696) (lf 117660227125306) (lf 7969885260326791331908) (lf 105563922071696)) (node (lf 125908377182403) (lf 1008900880973873196) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 9150666030031676768320) (lf 7181475939) (lf 7181475939)) (node (lf 3244315) (lf 1130522265537675312) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 882780300735184904) (lf 13221568645)) (node (lf 7046766601) (lf 9150341751067296202780) (lf 7046766601) (lf 7046766601)) (node (lf 114912724033677) (lf 7822338320538517733428) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411962059) (lf 1080980466318393428) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695879) (lf 14228185172) (lf 675621314945531924) (lf 1695879)) (node (lf 16040452263) (lf 1053928081825939484) (lf 16040452263) (lf 16040452263)) (node (lf 5704818709) (lf 136347495497782) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792661942320) (lf 9150639026026098540640) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 117657878806662) (lf 123156577386536) (lf 7969876235535350530084) (lf 117657878806662)) (node (lf 1531963) (lf 1144006672785145896) (lf 1531963) (lf 1531963)) (node (lf 745557) (lf 8855473085556978401338) (lf 745557) (lf 745557)) (node (lf 2056429) (lf 1130491477735243802) (lf 2056429) (lf 2056429))) (node (node (lf 8338730055520019054755) (lf 13690830920) (lf 8781623065464292442182) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 7822338316140471222316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1603336999258325028) (lf 117653784674376) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326247) (lf 138002266128458) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 5534689831825006821388) (lf 40134926016521)) (node (lf 90068884478223274941366282) (lf 954848888547098652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8412679166894570913844) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 9371999948313946046548) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 94567060422700) (lf 7969930269934786052116) (lf 11879456909)) (node (lf 132504104607919) (lf 7527046293573482151976) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038939215151174) (lf 1144030862041055286) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1666396739890462770) (lf 9150666050922397696102) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1286173) (lf 126455380754476) (lf 7969885243834116915238) (lf 1286173)) (node (lf 17047224494) (lf 8412679160297501147176) (lf 17047224494) (lf 17047224494)) (node (lf 69825364451415) (lf 8855355995265201438784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 1130514567882424352) (lf 3227907) (lf 3227907))) (node (node (lf 125905692598437) (lf 131955086458956) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 1053936877918961708) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798918) (lf 1035953265466703944) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391797) (lf 630578721601978376) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 693629116385280008) (lf 286731)) (node (lf 88859811120685952352403462) (lf 15435874394) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 963869282075590708) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642343) (lf 8855392030659290234956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 3252619) (lf 7969732107153134878732) (lf 95118293082253)) (node (lf 97318390292621) (lf 8633941003393546321948) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 8634112153373526245428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192090855) (lf 9372026971011221946454) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 1080989263955099748) (lf 936831192845123606) (lf 14161207443)) (node (lf 12148170899) (lf 954855485616865320) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1144037459110920246) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007221) (lf 1130484879725854732) (lf 2007221) (lf 2007221))) (node (node (lf 6375596055) (lf 14362001462) (lf 7674728336952530599984) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 810742495758942252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510223393) (lf 8412724209487914467392) (lf 6510223393) (lf 6510223393)) (node (lf 3260687) (lf 1130511270018580522) (lf 3260687) (lf 3260687)))) (node (node (node (lf 873787397950718084) (lf 3244369) (lf 8781397851398063046664) (lf 873787397950718084)) (node (lf 2751782921) (lf 131956831289446) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 8855301945472603127860) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487820840) (lf 9150593979034708475980) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 253963) (lf 3539327) (lf 7969903243938975268876) (lf 253963)) (node (lf 7449485359) (lf 8486421093999130017820) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1035933474257109046) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 1117021358502264922) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 810733704834072708) (lf 131951865233436) (lf 882793494874718240) (lf 810733704834072708)) (node (lf 4362526773) (lf 8855301938875533361192) (lf 4362526773) (lf 4362526773)) (node (lf 1117015867454570708) (lf 954865381221662778) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17114783959) (lf 1130488178931875862) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 12885491776) (lf 7969930296323065118788) (lf 2617548835)) (node (lf 125908377182341) (lf 837764094731173932) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1026932871938015304) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 1130512371275055172) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 891787499989942280) (lf 11074183301)) (node (lf 97318121808009) (lf 8855211860285916020764) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 9150503893848021368884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9224444023324234498250) (lf 8486511196778003169364) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1140957193) (lf 15301927012) (lf 8191048004439824875540) (lf 1140957193)) (node (lf 62126769446957) (lf 8412724189696705167388) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 1026932871938015286) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507191877809) (lf 9372063005305799114848) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50029859676187) (lf 131952670539816) (lf 936838889426518052) (lf 50029859676187)) (node (lf 1414162721943142426) (lf 8412634124301227360296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794701) (lf 9372026955618059157562) (lf 794701) (lf 794701)) (node (lf 1720444884563640414) (lf 1130500273828397082) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 55528357437477) (lf 15033172040) (lf 936859780147445834) (lf 55528357437477)) (node (lf 127007486173379) (lf 954857685043019820) (lf 127007486173379) (lf 127007486173379)) (node (lf 1099008066820260036) (lf 123151745499208) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309867) (lf 1130534362313244752) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205152082650513412) (lf 3457387) (lf 6124985642184786214924) (lf 9740205152082650513412)) (node (lf 102816082649251) (lf 1026906483658768412) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 1008905279020679220) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 1008923970718351446) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 9060286518) (lf 999880488116797460) (lf 14026940553)) (node (lf 106114751766673) (lf 8412490009113151242280) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653084887) (lf 1053959967663112246) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007251) (lf 9372063014101892137072) (lf 2007251) (lf 2007251))) (node (node (lf 1946378253) (lf 12080185396) (lf 909818391173873702) (lf 1946378253)) (node (lf 175926222913568) (lf 1080956277062582312) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 8265096213702441074752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326211) (lf 1130494776941264932) (lf 3326211) (lf 3326211))) (node (node (lf 99517413499013) (lf 123159530176596) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 8486511174787770613804) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526567) (lf 1144039658134208584) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211577) (lf 7453151213295266594824) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 720650714149552136) (lf 548899)) (node (lf 8486285992611741450374) (lf 17046683738) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 1035926877187260468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 8265105227498765598796) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112710479093893) (lf 3449251) (lf 7231889365801174908940) (lf 112710479093893)) (node (lf 97318390243469) (lf 954848888547246108) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 9372062981116543303732) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 1080987063388209242) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 94568469331996) (lf 7674593216869081333786) (lf 1220629)) (node (lf 1482805) (lf 1080956277062287400) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 1117018059967332406) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 1130493675819008012) (lf 8121147479) (lf 8121147479))) (node (node (lf 10625756950164884652048) (lf 15435874358) (lf 891809490222497840) (lf 10625756950164884652048)) (node (lf 55530505183301) (lf 8486313016404165951532) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 9371954901322555981888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 1130522265135022122) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 7305703361494888349704) (lf 2483101701)) (node (lf 26940786647049) (lf 139654083887216) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 963869282075738164) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205353373736) (lf 963886874530332756) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 385055) (lf 12080701492) (lf 972854492306014220) (lf 385055)) (node (lf 11879702699) (lf 8265096193911231774748) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 116553870278710) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 1144050653250650202) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519248516) (lf 98967321215016) (lf 8191327234213792120864) (lf 954862087519248516)) (node (lf 8120705079) (lf 963862685005971496) (lf 8120705079) (lf 8120705079)) (node (lf 6376087635) (lf 9371900854828492554298) (lf 6376087635) (lf 6376087635)) (node (lf 8121032793) (lf 1130500273559961622) (lf 8121032793) (lf 8121032793))) (node (node (lf 11476967587) (lf 12885639232) (lf 1071964470836527172) (lf 11476967587)) (node (lf 1026937276495052932) (lf 8265006130714777223212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007331) (lf 963886874261880904) (lf 15504007331) (lf 15504007331)) (node (lf 3326241) (lf 1130517868967493702) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3539301) (lf 7969930263337716285448) (lf 188423)) (node (lf 92919873962120) (lf 7084360458003596869660) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695823) (lf 8412670159695316156468) (lf 1695823) (lf 1695823)) (node (lf 9224444022773874507946) (lf 9371954912317672259668) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731785) (lf 16107233392) (lf 7969759133148945661972) (lf 2214731785)) (node (lf 91882494582086001678942224) (lf 9371954881531346681884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 963886874261880886) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 8855491123045232099428) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590831888008332066826) (lf 11543167020) (lf 7674638259462424887334) (lf 85232590831888008332066826)) (node (lf 1126002723126591642) (lf 7896161319033439420456) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 630813) (lf 1026926274868215872) (lf 630813) (lf 630813)) (node (lf 140204310388959) (lf 1130517866014703642) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88255274378863047984037892) (lf 16107044936) (lf 999913473465630800) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 9150539918246993887276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008066820014244) (lf 131948912263240) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522861) (lf 138004682096744) (lf 3522861) (lf 3522861)))) (node (node (node (lf 756683911430455428) (lf 3309935) (lf 7305577262904345001996) (lf 756683911430455428)) (node (lf 1053937981860438178) (lf 1116978477548355612) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972619) (lf 1080962874132348980) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 1080981565830021206) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7674638256168252833928) (lf 136348502523958) (lf 720658410730946582) (lf 7674638256168252833928)) (node (lf 132504104607913) (lf 810740295527727144) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 123151745499190) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 1130491476527284232) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 12080332852) (lf 8781587019075087368230) (lf 88521223397517)) (node (lf 4765294659) (lf 8855446054063609479208) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 8855392024062220468288) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211529) (lf 1130525563267301412) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 131955623329876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 8855473077860397006892) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 1144040757645852744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 666607518621007880) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 6494001586253917896712) (lf 1335429)) (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 129206509461699) (lf 837768492777685044) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454227497) (lf 1053954470105006156) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918820095555379332) (lf 3219847) (lf 7674638245168773726220) (lf 918820095555379332)) (node (lf 792728653582860428) (lf 1026906483658915868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 1144016568389681206) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735727) (lf 1053967664244621402) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981059645553156100) (lf 105563585773596) (lf 891797395594592282) (lf 10182981059645553156100)) (node (lf 99517816152213) (lf 837761895707918376) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 1144040757645852726) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523800631) (lf 1130512367516958732) (lf 8523800631) (lf 8523800631))) (node (node (lf 106113677893777) (lf 17046683702) (lf 972874283515314224) (lf 106113677893777)) (node (lf 97926090784102505085681668) (lf 94562832269356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709957996704) (lf 9150611986836148224064) (lf 123709957996704) (lf 123709957996704)) (node (lf 3277079) (lf 1130511270421233712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 1035926877187407924) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630363545429098538) (lf 1008922871206723668) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 12886007872) (lf 7453160227091591118868) (lf 1187975)) (node (lf 11745452199) (lf 9150539909450900865052) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 125351037042742) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 9371972933313251541088) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256777044238822162438) (lf 112161460944936) (lf 7969759141945038684196) (lf 10256777044238822162438)) (node (lf 8120606761) (lf 1035920280117641256) (lf 8120606761) (lf 8120606761)) (node (lf 6107521051) (lf 1080966172667232314) (lf 6107521051) (lf 6107521051)) (node (lf 16712106200) (lf 1130517865746268182) (lf 16712106200) (lf 16712106200))) (node (node (lf 12013854883) (lf 128655746220096) (lf 936857581124190278) (lf 12013854883)) (node (lf 47834058006599) (lf 94564040376364) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 1053958868151468104) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1130534361642156102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3457383) (lf 972852293282758664) (lf 1237127)) (node (lf 25841543503907) (lf 8264952078723155656732) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449747535) (lf 9150539922645040398388) (lf 7449747535) (lf 7449747535)) (node (lf 15906726061) (lf 8634112170965712289876) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 1035920280117379083) (lf 8191246162823429537812) (lf 5436088337)) (node (lf 106114751783085) (lf 8855491083462813499420) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 1035944469373550646) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 9372063007504822370404) (lf 974899) (lf 974899))) (node (node (lf 10470252690) (lf 117659287601196) (lf 7969876236634862157862) (lf 10470252690)) (node (lf 17114292399) (lf 8634031081983163662376) (lf 17114292399) (lf 17114292399)) (node (lf 69825498701915) (lf 7822338327135587500096) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555360443678942) (lf 1130494776672829472) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413499043) (lf 117661435084876) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 8486466138791496826924) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 1035951066443415624) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 6124949611188743929864) (lf 3260721) (lf 3260721)))) (node (node (node (lf 221195) (lf 3441009) (lf 8191020978444014092300) (lf 221195)) (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8486511179185817124916) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324303) (lf 8634085150467459645526) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812127763) (lf 139647037456456) (lf 792716004769005590) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 810740297943646248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 131948912263222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 1130512367248523272) (lf 2056371) (lf 2056371))) (node (node (lf 87971467575436) (lf 128654940913716) (lf 1071947978162110502) (lf 87971467575436)) (node (lf 13624713411) (lf 8855473075661373751336) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340878) (lf 8265105220901695832128) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326217) (lf 1130512369261789222) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855876) (lf 123159664394326) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57730333810761) (lf 9150638997438796218412) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071983720075411622) (lf 1117024657037197384) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3522875) (lf 7231799291609604079624) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 5903651732698609958920) (lf 548869)) (node (lf 88859811084653856798556166) (lf 139652339056726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 864790088797044788) (lf 1663051) (lf 1663051)) (node (lf 66527500755045) (lf 8412670172889455689804) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 7305631306099873546252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 864776896402423836) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843418185) (lf 8486529193584326639668) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567638062) (lf 8634112172065223917654) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161191059) (lf 1080981567373705302) (lf 7674737329858134196246) (lf 14161191059)) (node (lf 3959873587) (lf 864783491727278120) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 1053965465221333046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 137997836943368) (lf 2040053) (lf 2040053))) (node (node (lf 6375612447) (lf 589878) (lf 891806191687614506) (lf 6375612447)) (node (lf 15235342531) (lf 9150666016837537234984) (lf 15235342531) (lf 15235342531)) (node (lf 1843297) (lf 1080969471202115648) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 137999850209318) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3342667) (lf 7969741112153366380552) (lf 1335443)) (node (lf 3288670247) (lf 131956697071716) (lf 3288670247) (lf 3288670247)) (node (lf 128656552321218) (lf 8265006135112823734324) (lf 128656552321218) (lf 128656552321218)) (node (lf 66528037642281) (lf 8486511192379956658252) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 253969) (lf 3441023) (lf 7969876222341210996748) (lf 253969)) (node (lf 1433647) (lf 918820091930968092) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 105559156588598) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773485231) (lf 1117019159478976602) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 123155772080156) (lf 7305793446681575456800) (lf 117108525670533)) (node (lf 3691405351) (lf 7822284270745919422504) (lf 3691405351) (lf 3691405351)) (node (lf 136904298930389) (lf 7822284280641524072506) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712130791) (lf 1130496974890811412) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108116112) (lf 12482986042) (lf 891820485338775620) (lf 123156108116112)) (node (lf 125908377247941) (lf 1026915279751790636) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 954875276826345544) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 1130525564072607792) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 7674737322161552801800) (lf 10000375941)) (node (lf 97318121824421) (lf 774704901438930972) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 918833286070501428) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407411962027) (lf 1117009263874228308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 14362402902) (lf 7305604288900155785236) (lf 1695919)) (node (lf 1958063) (lf 1080949679992815644) (lf 1958063) (lf 1958063)) (node (lf 12544182333624451366932) (lf 954875276826345526) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1657386792259289136) (lf 9371999954911015813216) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14362534022) (lf 125355600674856) (lf 882795693897973796) (lf 14362534022)) (node (lf 32439015923739) (lf 7822338313941447966760) (lf 32439015923739) (lf 32439015923739)) (node (lf 745549) (lf 9371981919621785370682) (lf 745549) (lf 745549)) (node (lf 2007277) (lf 1130493676758532122) (lf 2007277) (lf 2007277))) (node (node (lf 1351717) (lf 14227767368) (lf 999907975907491910) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 918828888023990316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727093284) (lf 1008923970718318664) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3162411) (lf 1130534361910591562) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 5682263784414951669772) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 963856087936057372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 8855401024664405458996) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 9150666041026793046100) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 1144008871808172039) (lf 936830093333495828) (lf 14026940557)) (node (lf 106114751766697) (lf 7822194198753371848744) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610110882003) (lf 117653784674358) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023669) (lf 9372063008604333998182) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236565) (lf 136350985551916) (lf 8191246172719034187814) (lf 18143888236565)) (node (lf 17047175342) (lf 1008898681950912552) (lf 17047175342) (lf 17047175342)) (node (lf 69825364451359) (lf 9371864829330008408128) (lf 69825364451359) (lf 69825364451359)) (node (lf 3252619) (lf 1130517866417356832) (lf 3252619) (lf 3252619))) (node (node (lf 99517145063557) (lf 136353133035596) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 1080958476085837868) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 1053967664244621384) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424565) (lf 5534689829625983565832) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 6125039683181291503624) (lf 548875)) (node (lf 127004935774371) (lf 15704342618) (lf 127004935774371) (lf 127004935774371)) (node (lf 99739700883462732043010058) (lf 98962086740020) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243913) (lf 9150539935839179931724) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479126669) (lf 3375481) (lf 738667311682322444) (lf 112710479126669)) (node (lf 130304007577771) (lf 9150449837458353291292) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901283135817486237712) (lf 8855473082258443518004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735787) (lf 1026943867054456922) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 1080990363466727526) (lf 972859989864153110) (lf 12013756563)) (node (lf 12550824099) (lf 92365016973352) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 1035953265466703926) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 1130485979237498892) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 737334) (lf 882802290967740464) (lf 1318945)) (node (lf 1613893) (lf 7822230229749414133804) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 8486511185782886891584) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 1130512369530224682) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3293521) (lf 7674611221371986198536) (lf 1089541)) (node (lf 7046766631) (lf 136355146301546) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 9150449850652492824628) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807456308923179341512744) (lf 9371954907919625748556) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 385035) (lf 10470088732) (lf 936825695286984716) (lf 385035)) (node (lf 3154468903) (lf 8855355975473992138780) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1080969471201902646) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 1144042956669141082) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 7969885240535582031904) (lf 954848892909928580)) (node (lf 3691421737) (lf 9150449844055423057960) (lf 3691421737) (lf 3691421737)) (node (lf 136354006221012) (lf 954865381624414266) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577781975) (lf 1130493676490096662) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885984291) (lf 112163071557696) (lf 936856481612562500) (lf 2885984291)) (node (lf 1026937276964839618) (lf 8486340038001930223660) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789603) (lf 1035940071326974024) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 1130525565414785092) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 8781541966586139164680) (lf 13221666949)) (node (lf 792726454291169416) (lf 9150359765465805717532) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027697804) (lf 7896161325630509187124) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224444023324234498218) (lf 8634085149367948017748) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2214731789) (lf 15301640203) (lf 7969714097152671875092) (lf 2214731789)) (node (lf 62125695672337) (lf 8634085118581622439964) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 1035940071326974006) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 8855473108646722584676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738724379) (lf 136350717116456) (lf 972867686445547556) (lf 50031738724379)) (node (lf 12550824107) (lf 8486421100596199784488) (lf 12550824107) (lf 12550824107)) (node (lf 794653) (lf 954868679756546112) (lf 794653) (lf 794653)) (node (lf 210015244697710) (lf 1130511268944838682) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 55528894308389) (lf 15301640264) (lf 972888577166475338) (lf 55528894308389)) (node (lf 127008023044291) (lf 8265096202707324796972) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099008066820260004) (lf 125351037190216) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375405) (lf 1130525566756962392) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205152083120300038) (lf 3162479) (lf 6272559594774731063308) (lf 9740205152083120300038)) (node (lf 129205167055019) (lf 1035913683047727132) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 1026919677798596660) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929895) (lf 1026938369496268886) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 116557292929078) (lf 7305604289999667413014) (lf 11879587985)) (node (lf 132504104607917) (lf 8486276985408123666472) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881943) (lf 1080981565829988406) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 1130480481410842632) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 112162266251316) (lf 7969930279830390702118) (lf 18143888187405)) (node (lf 12953460897) (lf 1116985074618417192) (lf 12953460897) (lf 12953460897)) (node (lf 105785658228184424664121374) (lf 8412670166292385923136) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 1130496975964553252) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 8634085127377715462188) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 1053968763756265544) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227961) (lf 7674512142180183867400) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 6125057697579801018376) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 125359358771296) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 113813212455107) (lf 1116991671687888948) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273269289) (lf 1008918473160212556) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 112711552835717) (lf 3473785) (lf 7674611223571009454092) (lf 112711552835717)) (node (lf 130304007577765) (lf 963856087936204828) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595533) (lf 864793387331960886) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 1117015860944044122) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 98966515908636) (lf 7305793443383040573466) (lf 46732801187861)) (node (lf 3557187621) (lf 1116985074618122280) (lf 3557187621) (lf 3557187621)) (node (lf 53332287332425) (lf 1144039658134208566) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147447) (lf 1130494775330652172) (lf 8121147447) (lf 8121147447))) (node (node (lf 87046201075363972919820304) (lf 15704342582) (lf 7969930285327948841008) (lf 87046201075363972919820304)) (node (lf 55531042054213) (lf 9150395803058917769260) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709622460577) (lf 8486529200181396406336) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 1130525563669954602) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 7674638242969750470664) (lf 4630585349)) (node (lf 57727649128485) (lf 139654620758136) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082885) (lf 98962086887476) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 8265105231896812109908) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 12080021515) (lf 1071933684510949388) (lf 647199)) (node (lf 11879702695) (lf 8486457122796149047324) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 117653516124214) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 8486529217773582450784) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 11274731560) (lf 972865487422292000) (lf 1237015)) (node (lf 8120623145) (lf 92365017120808) (lf 8120623145) (lf 8120623145)) (node (lf 6376087627) (lf 1008908577555562554) (lf 6376087627) (lf 6376087627)) (node (lf 1693419988264484952) (lf 1130511268676403222) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013838499) (lf 123158187999296) (lf 7969903275824812474438) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 8412580083304722071596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 116554273030216) (lf 15772442819) (lf 15772442819)) (node (lf 3195173) (lf 1130522267014070342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3359079) (lf 936823496263729160) (lf 319495)) (node (lf 96768366002312) (lf 810733699665920028) (lf 96768366002312) (lf 96768366002312)) (node (lf 5436465227) (lf 8486457135990288580660) (lf 5436465227) (lf 5436465227)) (node (lf 16175177963) (lf 8634103163766457532500) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 16107044875) (lf 7969786154746709934100) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 8855464061865049227292) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098995421161226388) (lf 116554273030198) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507124760752) (lf 9150639028225121796196) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85232590957988797898440714) (lf 105564659515436) (lf 792724800862027814) (lf 85232590957988797898440714)) (node (lf 12953542831) (lf 954855486019764264) (lf 12953542831) (lf 12953542831)) (node (lf 12839366270349736509468) (lf 1035933474257174592) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 17114783983) (lf 1130525562596212762) (lf 17114783983) (lf 17114783983))) (node (node (lf 88255274414891845003001860) (lf 16643981384) (lf 1071971067906293840) (lf 88255274414891845003001860)) (node (lf 1035945575395639430) (lf 9371900847131911159852) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 136347495645256) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 5460866824533992112136) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92368171745412) (lf 3342703) (lf 7453151215494289850380) (lf 92368171745412)) (node (lf 1053944579064430763) (lf 1144000075715231772) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714443) (lf 1116991671688183860) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574799) (lf 1144031961552732246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 1116998269764829248) (lf 747680008495218710) (lf 1204243)) (node (lf 132503030800529) (lf 7084360464600666636328) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804653068487) (lf 125351037190198) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023603) (lf 1130494775062216712) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 123157382692916) (lf 972868785957175334) (lf 86322065875085)) (node (lf 5033730115) (lf 8486529186987256873000) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862871) (lf 9150539929242110165056) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227913) (lf 1130534359360454692) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113757855906) (lf 136353669906516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745221) (lf 9150620983040286703660) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805189808295) (lf 1080992560946430024) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 5682272789415183171592) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 7231871349203642138632) (lf 1597573)) (node (lf 26940786663461) (lf 136354475212896) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576194228418) (lf 8486340042399976734772) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500738633) (lf 1080976068271882316) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 918828891648401540) (lf 3416479) (lf 7969786150348663422988) (lf 918828891648401540)) (node (lf 1062946280693907620) (lf 1035913683047874588) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178579089) (lf 105557948629046) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485287) (lf 1117018059967332442) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516339626131) (lf 10469572636) (lf 936833391868379162) (lf 99516339626131)) (node (lf 134152566751396) (lf 8486340035802906968104) (lf 134152566751396) (lf 134152566751396)) (node (lf 12691900407449987498056) (lf 1080992560946430006) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986798679) (lf 1130514566540247052) (lf 7986798679) (lf 7986798679))) (node (node (lf 123705863938193) (lf 105565599039546) (lf 8781623053369664536624) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 954857684640120876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 9371972915721065496640) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293463) (lf 1130512369932877872) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 7453367386077380771848) (lf 9463472261)) (node (lf 3288670217) (lf 7527028272577902870556) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 1053941275965325364) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545428901930) (lf 1026937269984641108) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 12885426187) (lf 7674521155976508391444) (lf 1433745)) (node (lf 1433771) (lf 1008892084881145884) (lf 1433771) (lf 1433771)) (node (lf 963886882651390098) (lf 126450682888246) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129454063665) (lf 8634112177562782056544) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10256777044239291965446) (lf 116559507521576) (lf 765702103586127908) (lf 10256777044239291965446)) (node (lf 8120705065) (lf 1053934678895558696) (lf 8120705065) (lf 8120705065)) (node (lf 52232909840411) (lf 1144016568389943354) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089211) (lf 1130525562327777302) (lf 2089211) (lf 2089211))) (node (node (lf 15235080355) (lf 131954281152576) (lf 8781587036667273412678) (lf 15235080355)) (node (lf 56630687899719) (lf 1008900880974020652) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731139018789) (lf 1080980466318344264) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 1130517869235929162) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3178857) (lf 999873891047030792) (lf 1368199)) (node (lf 58827831877675) (lf 864776894657511452) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 9371900851529957670964) (lf 5302214727) (lf 5302214727)) (node (lf 16175177957) (lf 9371981933915436531796) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 1080956277062172679) (lf 891794097059708948) (lf 5436219409)) (node (lf 132503030849709) (lf 9150638988642703196188) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 1053958868151468086) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8855491124144743727206) (lf 811091) (lf 811091))) (node (node (lf 12483526811) (lf 11543461932) (lf 8191237165519779430438) (lf 12483526811)) (node (lf 12886425774) (lf 8855392010868080934952) (lf 12886425774) (lf 12886425774)) (node (lf 53332690034719) (lf 918839883140268096) (lf 53332690034719) (lf 53332690034719)) (node (lf 3187075) (lf 1130496975696117792) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 13690945612) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1008900880974168108) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 1053965465221333064) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309873) (lf 7231754255613330292744) (lf 3309873) (lf 3309873)))) (node (node (node (lf 352267) (lf 3457393) (lf 666609717644263436) (lf 352267)) (node (lf 26941055131685) (lf 9371783744745506291740) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 8634085131775761973300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 8855446079352376918102) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570256915) (lf 1008918475777507404) (lf 7305793441184017317910) (lf 5570256915)) (node (lf 8855301943827497320592) (lf 8264952085320225423400) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8191327264458147414166) (lf 136347495645238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 1130514566271811592) (lf 1859795) (lf 1859795))) (node (node (lf 86321998758028) (lf 131953475846196) (lf 7969786166841337839658) (lf 86321998758028)) (node (lf 14161584323) (lf 9150620980841263448104) (lf 14161584323) (lf 14161584323)) (node (lf 139653010940118) (lf 1008911876090445888) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178765) (lf 1130514568285077542) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 9371999926323713490988) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108012517094375590) (lf 1144046255204073544) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3350935) (lf 7305586267904576503816) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p39197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eb403a92cd1f361d0c3a0873f06c20d9c1b780c71f56109414080df259d4b263a1873f06560d9c1618f88a58b0ddc0aa840f0f4e21cc41252b18f5606525d8c74302bd2eb63a1873f257e0d82473c10102851e763ce88730f81239609c80670f2e238e44d87728fbb1eb444e879280eb1d0c39f836700ea0b0c15c8f89044e3eaa03ac7430e7e0d841b492cd1f361d0c4738bad0e822f9413088e511c601d403f873f256602fc06382b91f564ac43ee8fcd1ed648147e992ad25ae4ae2473c075259a3e6c03f87430e821cfc96288e717622ffc13092c906d24acc05f80c705860ae47c48fab17564ac43ee8fcd1ed648147e992d106563d0a96cc8a311054b363a1874101594b16964836900ea1cfc03f92c51fa64acc05f80c7054e0b0c15c8f891f56015c96652c580fe4b241b492c500ea1d0c39f92d106cd4b5e06880d71e4a3c2496ac03f00e54b469568741018e0a9c16182b902963e247d58f5b00ae4ae429f92b101a24b447e352d388761092968c425259f3f3421d8f24a58b4b249628fd31e86015403a873f06d24acc05f80c7054e0ae415f8fab1f3601fc966c7dd25623dac965d2051f994b167a180550e861cfc95692c5010214fc7ad92c906d20d9c3a1815f00ea02fc06382a705723eac3ee92b91ed603440ba8f24a5931d0c39f8360a58f1dac3e152c58aba15942ac87430e821cfc37d86f11f8e49542838bdb0a723d6c0af8163005210a4063846b06c64b0e0d0859ca5832294434c89f10d14afe5c58370a57b1d0c39f8b8b85720d9a0fec7c301761dac3c7414b8e864aea056c2bf04ed01d63a1873f00ea052c1b34075815a3d6c0c48f4300ba01d44b18b8b028507de0fb801d03f92e2e10e81891e861d0c37e86e90036009c08081f91eee0c8c0e78b9102a22e2a056d2991ed602b4053807512c61d0c0af816302e605940ba801b004e03dc7958f250072021c3c087830ec61d9c3ec8795257a08740fc8f77039e046295ed2991ed602d405387430e7e052c1b1836906de0b447d552998e86060c0c292bc949306c4102414b8e861cfc06382c305720afc95f8f891f563e6c7e981b10b020d8405a80ad014e0da496082d11eb61f5c0c1875f1ed61f1c0d0826302a2052c52440758e861cfc1b0836925524a9403a821d2566031c15382c305720afc7c48fab1f36015c0d8807f2532029c16887d70ebe1f1c13192bf1fa616049608f5b02a2060c0a58f6b03422922960c74302be058c0d081091ed606147a152bf8e8606340c592bd9e863d6c95dc10902c54a6610e83690e7e1f747b592b11f9a48147e992ad2572035c784929900e54ae616892b781761f5c95ac89b0f0d4ac63a080df05a21f5c3af87870176115c22c92aa8fbb1d0c39f80db05a21f5c3ee875f0ed21e1c3d880bb255a3f4c2c08587032e0594958815f1eb54ace3a1873f06cd4ac60b2816702d23cac79292af808e026a956c74108ca1184955cfbd24aa3f1a952c7430e7e030c1b34075a55201d478492a5126501d694c8074a5531d0c39f92a7817e0d9a952c239045a3ddc7c492a380be0b0c950c1b3042512ae255874e80ef016c03b529f8de21ba439c529d80be0b0c0d9821490ff22a436187718ee221fa94dc37106c54a663a286f90dd2010c02285d2a52f038403952958e221d3c8f58736a527007c01581f4a40f0114903529183d2494a947c74302c54a3623c8598a5171c2c291873aa51306f40df8704a50f1c2c3a45285811e114a941c7130c261cda940c7110ea11f9644f87e4a4ff1c7c1df84e4a4fb48ec016527b8e3a1d425dbc335176d46fe33a83bf237d49e6383873a910f221c3725277893e1b5293ac10f0e0949ce38387270e7149c60d085a09073228c41c47e7912a1f9a937c2f905ca03222ddc027005216ea936c1c3058209d2935c19d011e05f2934c6f90dd61d22933c2bf04e5499615e8274a4c719941d3844a91431d34255c6c11142228c43c44a38946030425552618e12134292fc01b00520ec20dbc1b7036a0d5292ec35524b706d492cc2bf04e9495e27c84f5022514161c18504a4ab11cc1c18428a4a71c3418f5251a4a241541f39048a4a3491c82b83eb208d493e16a924d8f76226c3eb43558e860d52925c73f0e91492606081a6a48f0ff41f2904ca48b01841ea872f07a5490e40a924190e61e7291fc309063d48f6062802ca47706dc0dc8704a473018423983d2a46f11d421452358e4a1ca42bf523380b603c4039523188fa0322917c107097d48b607481a6a45703a4914c05b00e5484e39f92052425489e080812e8e7b1c1c39e52258e0e1c9439d52238b2a488623784a8a43f1cfc3a087431a95487602d80eb049a01d290dc3c1091a48664079217913620a290ac2bb0d651416239842089ff141437a84fea4273bfc29f8f04a4231c340f485d4a41f140427f872f241947f61be91fca41b11b4905c06106f60f52904c46d0951481e02d80ed00e948162ca920388de1602900c05b08da0f528ffc05b01da01ca8fec43708d610828fdc46d07a547e625d84bd0e061bb418f91f783e6078401651f5858209da8f9c1bb04e547c6448884d913e21328f7c6690e9147b62fa91dea3d7223c8f4c8a31141479e088815ca3cb1bfc37a85ff0bf20b1410951e3896e12e401651e1860e0d228efc1bb057a086a8eec3bf0809) (ReplayFast.packedGroup 6 0x15c10e87430e821cfc77d80d501b23d847d19205049e3e9c02493010ec61ef410385d70bc60d9c7cf80c724aa48347d083d91f3a18e429f84f31ba60fe47d25301a60a1f24410930125a63e8431c853f04ca104c13e930b8856027a969c74125a54b9e5fd80a712ca28e40ab8f7b0566015c10e8f35262a3e2c0d8930b1df603547b08f2b06563d3410280fd25ce1f02985c96517f6032c02d92d4a613097c6a24c0386f213841e44bfb92ca055c7bd8a3926264c547c592b30186031c5fd8c0326212fee0d893050566015c10e874102963d345fd82070bae178c7cf925526123e8405d86390f121d8c4108fa91f4e14fc20a837307a93ea639f8fa897f7052c7a693050566015c39f87bf0f861d9c3b5878b102e02ec985818b1ec23e9c9028bfb1f454c563a18741057e09dc148827b003a008c7bb8073049d4c4e3a1874100fa01fc7a68f8b251e0afc013827aa6233cd498282b300ae087405d878b0ece1efc19580570e861d041028a4903563e2c987c2bf04f5300e98592e117933cac7b0496594724c140ab8f7b0566015c10e87430e7e3ec478d92cd00f63e2c1b08965179202ec1b380c726163d846018f3525c206345d88fa7261b06842c04c0383620acc02b873f02964c247a68f9f0316178c7d38207240a300c7d1530b830606147a6814b1e694c2639f814b1e9a062c7d38fa989f216125e4c1b10566015c10e878b0ece1efc10385db1f5125967d892cd1f163c6c0ab8f7b1472033c06980cd1ec23e8c77d930912ca010c91949659e363dc41418bc91f3e178c4b24bc99e361d143a09255241a3e847ce84510c7210c45e453098df21bc42fd5307808a01ca982c74108c6119c981cfa124aa3e7a980c46908d611b47d08f9f0c720de429f8414980701ec22e87c30ed6205c3de876310422fec23a84791f423e7c31c842f06f210425fdc45d00ae1cfc2c085850b26136c27c8fa51f3e0f942f183c697eb1d0439f8bf517f619e460152ff8062033494c52fd808248aa004c07f0502034400452fb8e7e11742348f93240a3e5a97cc05501ae08fc05d87870f161d7c3b387730f364bde033800302714bd644e87d8a5e711ac06452f1a5da02ea974d2e901754bbe446879aa5db1e6c975c88d0f154ba63c692e7a48204e23efc76b0fbd4b969728f57031a3cb2972c18903163cfa95cc00707850026156874105a24ae43eb800900aa01643af8f331e721f1c92a82650c723cea971c07d00fe3d2a780c0df01ae3c02970cf4d03123cd296fcf4b03123cca957c179255d4ad641084108f2f226c3cb529b80aa00d406a929980ce02ec95a87729f131d0c39f837106c11e9e43987a69eef1d0c39f80e325352bce3a1873f04be2c8c33c8b1e95e31d0439f8af115e619e45774a3980ea055e16192b280eb28e47bb8f89044228e403a87450e861cfc0ab92991ed64b5c14f92dd857e0d9a926d24d05a1055e3a1873f02ae2e2c7d5415794723e2403a827d0e8a1d0c3a082c9053e0afc13d801d004e4a3c7ad807d02ae4b3c06d80df01ae3dac7e692331e114b6e27e814482af1d0c15f874104f6008c0ab845501914b3e15580570e861cfc965d2b925930da41b052c5843a084a7eac2c306cd238e47187ba9e87062409c4f2b82ea2ec251cca3900ea0a547d58fd51e12035c02982911f360aa413e87430e7e0d84952836706d20b0c7c4823f03620b443eb87db0ebe1d9c3dd8777040a0cac7a1814302023cac90dc03300cd3f5651c804900b6055c0394f2591361eea038c05b00e128e603a874514720a8c03a8fb125ae3dac15c8f2504fa1d0c39f836306d23f540b2816917623d6a7eac0cf253201ec0c987ad0ec61e04043802f006248747844fd1913a1e8a51cc0751f620ae43a187410e7e0a2c13d801d004e06ec7c48363251e3ddc03a8fb125ae1bf437482e7063e08847928f6b1eb605f40b48a39063204b47954fb18e8a1d0c3a082a1054a0afc21f415780ea1d143a187410e7e02fc1b182ed02ae0a843ccc2a5087f06d413d415780ea1d0c39f80bf06c60bb4071837080eb4b347cd8075175a4b5c7d582811e4a038c9668f9b175a4b5c7d5807505023c9413f8f770092026c0ba8f5b02ca01d49668f9b175a4b5c7d582811e4a09fc7bb8049013605e4795809f055201fc39f80fb259e055c7a1805503124b2409c87990f361d8c3b387a30f16055405d843f255a3f1c7e984572595055e9678075259a3e6c5d692d71f560a04792827f1eee012404d809f08560aa403f873f02ae10fc7e3853f1fa648147e68fb109b613bc7e88fd509f23ef27eac45706f20f9402c83c1101e1d7c414848f0d7e3f527d8c7430e7e16142bf80c703420d8a21fc42b0e821cfc92a843f08763ef47d88fcd00b211641ba83dd258a3f4c23a85810b0a161c26d921aa5a3226c40752c588b201640c580bb0f0e1e2c3af87671052204c246855b0781055e7d582811e4a1d040ab8fc724aa10fc21d8fbd1f623f341ee89ca904b02ec3d18769913a1e220abcfab05023c940bc8f2b01f610ac03f8741258a3f3422b92d1104a1da43d3815704be283a968c07f0e86104c12f89a6a58b10ac39f9205088a3f4c7d892ad03164b12967cbad25ae3eac03a873f259e3f1c06f8fcd240a3f4c29f92d0a5af1d0c39f82b906de0d8a968c7451f560b3c3698a10a59f)) (q (ReplayFast.packedGroup 6 0x24461988cfa90e301fc39d874124aa052c02e8f531efe3f0c0c58469259e032c33bc0d701a23bfc96a8f1e859f01fc39d874124aa052c156821d04fa09fc14086770d6e1af416682cf10e23d4c7bf8fc30316015c4b2846903f9242697587be90e308743a084630c722444438805715862422438c21d08c618e4488807f0e822b6443887670f7e25947c08f491eda039c236853f009212a46c2809b175f06841b848718e821e2c43880bb0d16062c2b181870ace3d1c7aa8e931e8a361402480e70342026a488c07f1e463dd47c28fc90092015c073809f12ca10ac22287bd1f5e1d8c1bb92b48cef1cec0a582ad043a19dc23186390d0a21c43b387bf12223e1456dc05712c9244610e87450da61d044888eab12ca2b0e29f8f488cef0a0413f827d00fe1cec3a0925502960ab478f8f531efe3dcc7e1805712ca0124234818b0f7a1efc3b187670f461e2c43880bb0d0a037c12f86771f7d1cee23c8fa88cef1d0492a814b1ea60ab4073846d01363ea40b28fc308d2062c05d815301b603ec7b292af1e5106460a58a39014a055c3a286f90de2180c56181910e7619dc3698ada8cef09fc13e807f1f3a0ab410e87410e7e1af46a382cd059e097c6d08ee31d462ebc33b80e725a62f0405d81510ace3d5c5eed20506e12f0603f8f9d0f121e2c3b1876710421efc4b28f7d1efe3db41bc841100924c2a5d7c07f1f3a3e047da8f5512ca119c98c87be95b71d0c3a093091dbd1cee0c88ac300fe055c7ce86f10df2180c0a58a39014a0ab410e87450e763d240d889650f761ef43af87630fae1f2413286391ea64b4c36a8f5501be1af4973473b8e8a2b0c39d819102ae1bc437c86031472029410e8bc10daa2ebc5ee8adb0d7a1aec7e54bf38ce23aa256dc74115b602642128bed818e4aca5eec07f0e863efc98d8f7f01be1af49678ea502a235125e0cac30322055c7ce86f10df2180c0a58a39014a0ab410e80e725a62f045d78bdd15b64c7c5254bdd8d763f125d7c741175d2f063a286d2975f18e429e8ea294973dfc77f896501ae493a39dc191158601fc0ab86f10df2180c0a580a5043a28e43a287430e821cfc5f18baf17e62fe45e086390cfa1b5407392d31efe3d4c0a8814f259e292c06d80d7263e484c7b24191958601fc0ab8f9d0de21be4301814b14720294156821d0e8a1d0c7d8873b02fa2f745fb828101a22f8c5d792b31782292c06386d5029e2fd47a48f4517da06449674bf780fe3c5c7888f1312ca036c0c181fc97eb1d0c3a08be3175e2fcc5e08a4b0c72126c0a784251ea52f763a0873f08aa1174234846726363c747da8fb9084a0a042c0849b17811cee0528a390e7e2f7439d845d08d2119c7da92051f712f760a5805d0e7e1bec37880cb01be035c0688f211dde481498f8073245a006c2cb92da8e774aa47d88ac302ae1bc437c86030296029410e8a390e8a1cec36a8bfb17820a0478e8f111e421af41f48adb263e3bba5e0c7410e7e2fcc5fc867117e91cee7ce814b055a1cfc37d86f10dd2481456c828117c62fe45e093290e7613f45fb8bdd0aca14547e74ad980fe3c5c7888f23262e2592561c1571f3a1bc437c8603029628e405282ad043a4c1c1488f791f1e3be423380d71e023c64018931d07d20fb41f18f931f2a3e348fe8f91158603c49944ac39e323d2c971874102fa3d7c0b4932115b210345615329829601742cb81a711ce05fa990c18302d202ec044878711361dfa780d321260e055c1488ef91f1e3c041f483e31f263e34993c0e7088a4c96025809ea6434c1c0ab82911df23e3c0a587451f620a7c0f28f0100920fa41f683e31f263e547c680e7088a4acc1dc809d018e133c252859702f50a463a18741057e09dc1488fb0a60f01743a18741260e0afc13b827b1f62007494b530782ae1bc437c8603029628e405287451e964c1c076931f26421b4c56d5323807e026a990c6bb1f31351e3a187410e7e351c3388d4295b71d0c7528d45029e2b6a98fc05d00e600fc020817ea60f28e47c781570de21be4301805d014a1d1436a8f930d7a37c495983dd017e4c1c7c6531d80624ae403582070ee600543af880f07854b4e23592d2a637118c2338fb2a6331d9c0a893148edf02ec3b78790a5731eec3e1875f0ed61dcc40b92b89e03055c1488f9d0de21be4301814b14720294156821d1ef23e3c77c846701ae3c0495980c725a63e441bc83c3101e205c3af876b0ee61f0c0358005040d4c5e3df818b0ece4c563c580ba9e031d1436a8f0085231d0c3a082bf04ee0a441274f019e020ab43a192e31e963e3c7c98ef908ce1af47528d4502a24c4e05d87870f161d7c3b3877310264ae695c806aa62302ec1e1878b260322344094fa58f86211440b4bfb80fe3e7437886f90c060ab43a286d517f63e944b287bb0f7e1d7c3b387d70f164b9c35e8fb51eaa3f24233818b01754b9e3a187411dbe351412f82d49f4b01fc15687430e823e047a48f8508ba1af40c58edf1a8a02ec12f878f0fbe0b527cec05700b23df25fdc07f055a1d0c3a08bfb08ba1af476f8ea51a8a097c16a87d70ebe1e1c3dd80bb12ca05447a44bfb8e7e3e047da896508ce1f0c3b5881707860f1c1bc84db1f7e11d42c249658362081a052c157147225945fd80cb25ce017496a8f7b262a3e2c0d8814b1e9a017406580a50566) (q (ReplayFast.packedGroup 6 0x1e7c97b490988d24ab23b4c90904151d8600b80bb0ed21d823e6c8450f9910fe3a087431ee210fc7c54f3f85761ad279dc05d09de0512405c88d101520663ff8818851b1d043a1828d04ed3ce63c480ba9e6f02ec24992170f0d3cce15d86d08cef19dc08c4f2f868e064a796c2d30f051ba602f86e884c701fc1314f29a51e040c0c04f1d856a09ea3fbc89f0fed0b3e0728295059d3c4696b8f4c8edf1dbc4184ed9856e084a374c2b725410c7e3a08997063e3c4410e873f0e862eb496b836705861ba476c8f4c8dd34b5c37486fd170a4a3c7958321004e006c7d881f4863f1ba437e831f1e221d04197897c9e33150c63f4893912a224a3c7c78f01753c5e96b8fb09e231d04788894a915720f442488aa9067227c4194f158e3615843a84f118e7e1d0c787cef306cd3c063c983709dff00fc07092289de70b1c15c80089a3f0b1c1b3434b860e0d2a3c9c0e3255d19de3c9889d0ee908ce68f8c9b1472055c11986769dc73d2c31c8f528467055c68f8227046608fc7b68ef71dbf010c03b4ed9844e3d22754c2271f093a1e37c86f10e7e1d046d0c5ff0d69348623880c89a3f0b240048c9b858e4aca5fbc04100ed2fd60709322970b040c9474af19eca061479d47c79ebe060c0c28f4b02963cca3dfc89b0f8d159e2b38da11e311d9e3a08f9124aa3e3a3afc057055a02ec3c587670f7e1e1c3af87d70e861d0439f8965259e175c5798361170a0da433a82d695870afc3a1874104ee09f4967477786d20b5a3b5c88d0f7d19de37c86f10bf62bc22b3c28505023dba1a3c7af05a722343bb419180ae08a490d40a58e82118c2338f7f24aa3df2039c05501764bb40a0400982ae28e410e80a503220d1c0398f7f0e8249547be84671e6201545fb82ad0e861cfc7c4836125660da406382bf17ea3de4004807f1e2e02ec96987871f021d7c35e87d705ad01ce2b3819114720294156821d02ae1d0c3a0873f0df21bc402b92a51f120d8495492b3018e0afc33b92550852180c00f802906e60df494782d31e723cdc79984670bc625943e1876b102e0f0c1f180731de50b4e9718369055a087419582d325be4bec97c80731df10b4e02b82ad0e861cfc52487bb0ebe1f5c68f80df01a210ec2f18d1d193619c412f82d28cef06443a1873f06c20da495492a500ae159c1a38a39014a0ab410e8f3b15860cac0d882050f761d7c3eb86771a3f0ab43a1873f05a20b5c12f867119391fd645187f497ff03c42cb81a897f30df42294ad989c23a1a561c2911f21159e1a3819102ae1d042b38f3b1efe0cac4cb456782ae06443788347147202943a086f924aa180c3a286d31a3e2b0c195856688771d0492a84251e3a10ec7da4ac38e823dfc7c392550d763df42ec8ede8f931f2497a82d48acf1d143a086f90de21b4c2fd8f410d76176c76f434797f228e42318191014a08743a1873f1f120d8495492b306d2031c15f8d211e6618e42b380091e1e3cac796834704fa09fc7978049013606842c08f3f0a7e2b0a1a3c63901020ab410e834715b12b0e3a08a0e8acf28e40c88f8925660afc6908f330c72031c3a1873f06c202943a08ac317623cac0d08fb11e1e16041408f3f17fe159c5f24ac3814e28e40c88f8925660afc6908f330c722fe42318081014a0ab410e87450e7e3cb497292050daa3cf435e8ac29a43055c95982bf17f228e4052832b1a41368613f8f149a431d1437c86f10da617ec68f86391f321aec2ed8d1a9a3f1d0439f8d211a3e19d468c4bf99472118c0c880a5043a055c3a287430e821cfc79882911ef218e47c4836125660da40638bf500123c5c79586d31f0e3d2435d853d1d552fd639f8189031a3d247c2930d17610a4615f92b28323055c3a18741052206422f0cf7f0bc63eca0c8c19102ae17845fa8bf91efd1e0644e878097f74adc16a4bf982ae28e43a092551efa17647c34bf781be03447c092d31e2d2fd651c81910bc21d042ed8bf524aa3f125faca390bc6176c7dd4ac38362015c3a187410e7e3aac561875f0fae4b2416b48718e823d247a985e324aa3d422f0c14b0322055c51c85e11e92176c7ac45e1947221c431c81910a7a1782561c7870f8e02ec0a882668bc31d143a0873f1585177e8f4884a8a833ed439d8fc8868f176c2ef85e1036218e4156821d0e8a1d0c3a0873f04ca1f1c3af87d706c20da4169867517fe3abc90f829f03ca15041a381c71db2170c5e0c6e525b2212a561ceaf0cea1b4c755487182964b8c0c88a39014a0ab410e81570e861d0439f8f791e96015c2f18f8f24aa1cec5618f911f2e118c0c5853f01761e1c3af87d706c20da416b86750cde3aba167c049013506460a58a39014a0ab410e81570e82064492a873b059e21c47bc8f971e963e4423487a381022b0c02b873b1f2e1d0c39f818b0f464b2a561c05d0196035c0688ef925aa3c623d1c73b1f2e14fc0c5808100ae052c13e87630176032c06b80d11df23c6498f93228ec709f404080570f121e2c3b187670f4620843df8207002200549548155081e0594215808501423c62438c7430e820a4615f827705223ec402e803f252d0b3e0c8873b029628e405282ad043a055c16788710c722b647a48ac31f092b6603f80570362259413287bd113a1f22561ca3902ae08740528191059e21c431c87410df21bc429f85fb1d45) (ReplayFast.packedGroup 6 0x117422b8c9b1f391cee3a0930280eb120495e814d0e8a326c36a815700ea00245c08b89257a326c0ab80750012203c59084810e8a1b5403e814900a61e2405d818b25c21cec7d347898e7e1d0c3c4889d10422fcc96e8f8a97e71d0492a8fa1029a01f431c84131d56121c6e94b8989024af40a686f90de21cfc3a287410776351c36a815700ea180c6a48b891ef6178c5f98ea29a931af45c44d4797da0eec24092bd1a8a0b1c7434d458e7e1d143a08f3c9a87124c5eec54d091d2e2639f87411d663aac33c8ea497031af411f8b6c96433d7c03a4b1f86f23e623b4c7690175204e1578a488877115439f8581029a05247c38fb525a647f4902859102fa3eb421d8fb707f22a623cdc0f30a811d7e44e88208a830ad406442f180a602ec3c3889b0ee601ac0028f6e82a30bc4064414d9a9a053406580d501ae036478982b925ae3d9c2378ea8829b055c0a8814d1a9a1cfc2ac879b257a15049028f888a8319b4004807d0e823e047d18fb50a8208a492a81891f7e118c3af8ac31f251e6e64d8a388f1728e439f82c70e862f741b1415182ae12040a68d4d0e7e2fb42c085870b0a136c3a28743193628e422e92bd0daa3d7c004880f0e7613ac95982bf10261af43c5818902a23cc41148b208f171af422e807d00a602ec3c3878b11362234414879b09263c8c1ff82290ebe3e52409c07d02923dec9708f3501fa0cac039480f89021d1436a86f90de21cfc3a08f7d1f3e180c11486bd1701178605d92ed027505360ab814c883f02ec3c3878b113622343b9881300d2001c1e0414d883e05341dd8bed1a9a01f402986f90de21cfc3a1880f1472180c23385e11ebe204c446878b0176060c0a88f1300122e249028f5d0bc608a458f4b898de20eec37c86030e8a3e0436a85e31a89203e1dd873f17da1be43788741058e368220fc15707d211640a68d4d0e7e2fb42c085870b0a136c03e8053101e28e47af8b8902a202ec7b0841e97131bc41dd86f90c0635246a3480f87d2014c163880e829b053415b92b2901f116439f87410d621ad435b85d71ed505361dd8bed1a9a01f40298f691472119c5c48f1d0bc2204c446878b0176060c0a692d71eca0a3615c9216829b0eec5f68f691472119c03e8b891e3a014c6a685e1102622343c580bb029a05440c1880f11361dfc0a4873f0e821d0c2038d43051a020c0188089081a3e5c53d920502f9178623383bb0e7e161426d858100a6352c1b983791f7217847c283c69f731d042144f1d854e0acc7c080f31d534a940644d4b88ce1cfc2c284db0b02014c1e083c907da178c7544b8987762fb47b48a3908ce353439f85810b0e161426d807d00a60fa45c4841f1a96178c78e82b125ae02ec0c18f5c9a97014c5f68d4d0e7e161426d85810b0e0eec7b48a3907d22e2420f84670de21be4301807d078e351c4078151029e226c05d87ab1a953c761dd87410e8617842f184291ef200ac78e4d4788ce351c7b5c3c72432124a20fc46707761d043c3878b113622344148813091a0f041e3842b06e6107c2f04b8987d20eec5f68f691472119c37886f90c06353439f85810b0e161426d807d00a60de41e0880f1026226c44687ab10521e2c249848d081a2e240a8814f0176352e15382b324352e2635b873f0e821d0c6a586751a892e065be8b810cf22e227b0c78b111a204c3c3889b10520fa4029873f06f23f2c1e085e309b63dec2bf86bd1f0535262f18d491ef535163a18d471a893d7e15682b31ef53c8602f82b70191350e1dd86f90de21cfc3a087431ed2180c79092051eca3dac7ae86391a853c867df8fcd0c723e5a789c73f1ec248147d1428d8e7e3c849028f5f051a3c4a790cf21051a3e4a7b4c6f90de21cfc3a08f689f2f0eec37c86f10e821d0c9168f809e7b0b1436c86b08a83150479e4f8587da0fa47e085911f7d3e0e2c384929ed30aec6d04f2380a61cfc7be873b08f23cc42c280fd09b604ea754cf830b223e026a6c6f90de21d043a18c9b0a723f4c7e192551f723e5c6a68f23030605447b492d71f4e055c0048ea91f0a180c2f18b1e9e473f4c39f87431e463f547c24f238562119c03e805303624af42f192971edd353606680d91e45352639f87450e821d0c24086bd0daa353433c8d489f2f14e41488f96a52f08a47d3522d8c06350e2f18d42851b0ad4146521f8cde37ea90bd21725ae3d9a90dc73f0e860d8c96b836903263d7290bc74108d603cc7decfbd08513f1606a80d71f8a3d92909c2290ebd3e3e06b845f1f1d3f0e29c853d1f853f2e22b805306f23f2a7e7c0531f970fa41e14f1b81ae033478d4f639ec602ea7e3c829091d3f1696b8fa09f771d043a1827b00461d143a0874304ee09ec06481b51f753ef601280c89f77039c1524fb38e861d04160827b00563ebe23b84289ec71e2c169806a9e473c8c9698fc888773ef47b18f8708ba05a421d47918f2202ea7d4c88d0ec93e6e3b384631f353e763a092aa9eb7014c09d4ee3863e3b8c7ad4f998c72105279bc58b1e6d3e3e12183ef1f1b014c9894f87a6363ef422f8fc69eeb1e1c05d4f7381761e1c44d87d706d60b5a7b8d2e31e9606c47b7c1fd040d221644f88850dc93db60298223006a019a7a3c2d30fb53d0606a822905561f0a472c58b09251f0e0298f41108a1f0c1028011000a23927a0c0530ef6)))) (q (q (ReplayFast.packedGroup 6 0x1a2037c05300dd054e03e8152840b015c102408b80f6022a132c07f04c9055603e815482b301f40ac43c580b20f121e1c0590785021e03d80868823020420843c180b20f021e4c05907910f1e02c83c68413015c104420d80ae0832103c057040d082e02b820a828301540a0413b80aa04ea09ec055027904fe02a813e8273015409c440f8102103a209c0810825022603d808884cf01fc133441581021052437c895110d216e44a885a9077225441d484f912a213a3e8c89f0fa11d96446876490c3223443047ef911a1fba3dcc88d0f711e5644687949093226c7ba481f913621ba403c89b103d201640388048ffb201c3fe47d5900e1f5241ec849107920de4248836903b212440e486d910221b242ec88110b9206e440881a90a32204428476d91461db2433c8a310cd215e45188568fff1ffc43b48658ffe2192423c7ff108d20c63ff8830901b1ffc4064845908a21d2431c84510c51fce42287f2908721cc421483f90e620fa3f8c8730fe11ec643987b09013227440447b7913a1eda372c88b0dc9210644486e48edb220c37245579082155a00bc76d002d1d963b28016949703540298a4a9ddf0afc347835904f5204e02b88129dc703f402a8f429db3038401f80709d53017c76c4e878e524a2a6d0c06123f5353607692089a9703c491145cf8e12173a191c70d0645352602f91ec8427017c109464f8e82193a10dc05f0435085e02f8216842b017c10a421980be08623aec73f0eb9134e38584d28ca71d0432943d580c20f520a3c05d028d01e602d8078828b01740a245cd8e1217322eac7090ba9174638485d08ba71c242e944d98e16136226ac70b09a9134638584d089af1c2c26b46518e82194232ac7410ca919363a0864c86431c3419043258e1a0c9239cc7070e710f5e03083d687b301841ec43d380c20f4a6a3c72724f1326e386923e97e70e0c91c4bed808a48aa5e4c05f23bd01960328f08976301947824b8980ca3c0a5c0c0651df92dc60328efa96d3019477c4b2380ca3bda590c0651de92c760328ef095e701947774af180ca3c1a561c2c71a41292e797806691cf01744734a498b6e00b24b2c65b0e91050e02e814291bb010c9154871804200a41ea43db80c20f6a3e1c22901ae1f0a413c1890f8f0cac3e147a38ffe209a3ccca4904be49323c6c0eb00e11e2e021921c8f1306cc0fc478787ce4c423b3c04523fd19f616086b48cef33e467e860519ed159e3a287410e861e6413b443f8c1e228218fc04323fd02ee3c680ba851b03cc0c8c46d0191055e079814d88de03220a5c4e11c25029600b8fa90f05019639f87431faa1cfc3a08743029601940b18029104210a2032c0650e7e1d0c05292dd1e95029695e80651e9a3d241148741029649547a88407014a02dc05380b5063e014c37c86f1193628e4004860310e22bcc57789651f624ae496983e91ea9052e3a08743029a058c013930f0e8605340b1801b004e052c95e8065063e326c51c80090f12055c7958fb10466159c0fa8315032218e41408f1e83231d0c0b180f7176205945c292bd014a029c7938191006619da0abc0a500ca0c7c3e3863915e1053639f874325ba1cfc3a1814c814b029414681570ecd0a3606a80d90cfa0a3421f4767814a1d043a1876702c600a45f684288ecf029495e874124aa019402986f90de23d247a88f4d04520aac3d18a390012180c23385e31ee2237456140a58e7e1d0c7ea80a50cfa4af421f467d81ae03540328f111e89029639f8743014a19ee1538366814b1d043a1878b02c6009c9878787257a019418f805300c61cfc3a18c9b147200243c4846708c6029433d86730cfa1d9c1148b2304be292a3c3d2b3057e1e1c03f80811f211e1e032831f257a1e2c95982bf058e1e2451c8ef300a602ec3c3889b0ee6064431c92131efd1e2e95e80651e9a3d4c7a48b1d08c2118c22b8f570f163d5258ec22900ca3d4c040873f0e862b0c0a6cd1f0299242602980bb00a61e1c44d8773258a019a3ddc6bd091d1e8e3a0925500ca014c23b8fb31f7200a41be928f1e9e3d347a88f491e9600dc1f180d7045201ac3b9889b0f7625942ee8f588f133e847c586391f551d8e07381808e77164c281443f81aa035c5e48f1a83231d0c0b181031f163c9c0c88f78829b01947714075a5a21dca032c741029a01d406580d701b24af478d8fa325a63f1421d8a39001210fc7cf846d0f123e2c31c806516d510ee16384711d5101960328dd285233f444084075829a4af414884550172326c51c815700121cec03a8467014a1e247cd82290ec501d6148890900ea1d047e68fc908ce118c21d92551f7d1cee9828faa85234af40a6873b193628e40ab800916420a4411f876380a6018c37c86f10e7e1d043a18b1d16e22dac33c825f0c7219c45b48a4b24aa180a148d2bd1936055c590800914721cec03a814d00fa052402986f90de21cfc3a0829117da1e247bc822916e22dac33c867116d2180c1dd87670f464b7c05d876317f52086063836685230a447c9480f89b6161239dc075257a05343a08fa319363eac0ab80091ef610fc7cf873b08da1e247c58639045a2daa3c4c2bf1f7510fe0ab8f7b00123eac37c86f10e8a1d043a183bb0bc6180c7518d3916d2088c21f825b0c72097c7d08be325a60a8221fcf8b057e10fa03ac07508b2) (q (ReplayFast.packedGroup 6 0x15dc3968500a76319b43a753af83d24eb638092528fd321443f453ab8a424bda9d4c5a50b854e9e2d2825f081a19029d2c03100cd1fee43687faa47f117c91f53a386821fcc3bd53a18f160dc29cfc86f114d42260b59088a73b0af40dd8214a737197c3a45399856e06cc1238214a72f2d6c5a38395166507060e081c30e094e5638281c306a94e4e2c98582a723118c1bc85e307914e3e2f183c6a71b03f42f0538b8102118442453898b1215c2895d3890b12163c8955389a362162c894538786a605829c2c7190e9d4e0e07780c8a70311ec1ec537f8cae19328abc2b5051606d4139503ba6fe40ec1169156a6ff0904113823f20554df630f86191be14dee30686130c0e37a29b6c05d26d94de629092a1896a4a829bbc5a50b894dd6217842d20e54dce36193718ee2225a904d20907814dbe32a865b0841005e3d18016a6db018427f536b88f61d729b4c0f101c641e2918c45907d248c41e345eb89d60e1c3ae85eb07a91f2631c87c8a6cf0ffc1fa9102a6cb013409953638bea086a0a9c18901fa054a9b0c2bf01914d7e92a850526bb196c327535b821e058a2f0c0550bc14d6614081b104c54d5e028802ca6ab030405f875b0d614d4e176866901220a82132c2a9035e09fc132535188ce17641e1534f818e030410a934d803a01c29a5c6bd05ad4d260848144a68f13ac9a2c47907b14ca62399328a5e30614978813ea6870d4c15f835ea6830d4c933533f85324cf6072809ea3d747ac3a8533b8132060299bd33706e14ce623e9214a66f3e642d053358b46170a42bc85710954cce3108736a6631bdc190413582060582098c135003604c2997c6710e9d4cb615f8364a657195c3a4532987060f52991c4d126431bd493c531f8b82213c435531d838e494a1dcc65f0db10ebe1d7801f07714c6e073809ea6330df41d853178e02174a989c72924f14c460f78322a61b1d043a4530b86120c8a984c30906414c1e17a86d2a60b12d426a530383d20c9297dc5cf0e124be637c8748a5ef12d426952f5874e174a976c70d0e914bae13583548c7f19c431f52e78b561932972c5af00594b8e386929aa5c30bd41b852df901220aa96ec12709ad0b7e2d785ad0059054616f8150a5b74b542ce469d8d3a1a6c06492d50942167296cc69d01914b560cf80c8a5a704a419152cf858e1aba965c73f12c94b261778370a58b09ac32752b98e121d2295ac2ef0da94ace040807f25514ac60948324a55f224c43552ad88de4aae25080c8a553169432052a18252134a94dc65d0e914a5e15f835306cd493e02b881726024b1c98a800d040d493604084631091491e07180c8a487012c04e4bf9884a2fe4214509d81b2033406b909ca47f0de41f79239878648c603a806aa45b11e427a91e7033e15f2911c0f10299487602a84e1110e490c0a0521b806e035c12183fb00d5485e2d8864ca42700dc1f183c3241301d403451fb85761b3423886aea3db04240a151df8cd211427eac0c1017e3d0c2d886b09fa71ae42ec86849f9f040c0b981609f9b07dc0fc830b0641022e069803b086a022a7e4c3fd0e6a18ca7b3c6591ecd1f2613f81af0f913f1e17e80c7094d3be60258ef894931b9c3a445b98b7229227e2c5eb0be21c127e1c79302f2011c14c8295250e3e5a7e0c4f902893efe2bb85989f770e1c1c287049f7303ac44e4fb7845a204a7dac4b509a13c7e14c8f1e9f671a6c3ae4fad88f60f527d5c4f91ef93cb601883f5086a01a479680889f53196c3294fa78d4a1d723e6c5ab0b99099e15781b100fe015c3c787cd04cd3e8e10e80709f4301740644f9f8d9e1d227cec2970e913e6e14c87489f330ae40ab4f97825e04d408292529f2b1acc35885b10ca53e4e07592289f231a440644f8f89b605127c5c6610e913e2608081449f0f01441d84f858066019a7c0c05d15853dfe2eb83d49efb051401483d29ef71e043d64f7986fe0ed27bbc03102d2292a7bac207002a0f0a7aec47d1eb93dc61bd83d29edf0aac2ed86bb0d093dae16392309ecf16ac3294119810e04643ca87829ecb16c42ff4f618f3a082a0cac34703293d7e23c83d29e3b3c744094f5d8eb63d0a771c32b1dc53d6e27c83d29eb311b42524f5786f613ac1e94f5586f60ec27a9c02b07653d461ff806e9e9f1c1c3a44f4d8556176c35d924f040d3d2e27081409e9321249584f4590923f1a7a1c2c70d653d0608f81d900593c9e793835e9e7b0dec1ed426784ce0d141af4f358bae0f6a798c75b0b093cbe91d81fa9e570b4c035490988f6482a3e5c9090f953c9e163875c9e470dd41e14f1f888e027a78ec7c10fe20d0278dc2c71e2711ec06447c985521f241324f118eb60b1c1b24841858e032241ec83d10813c261a2836906bd3c1e169806e9e0b11644244f03808601c277ec0870f060b4c033437f87020dfc3824efb80920a6c77cc449013d3bde14d87489deb0d7c1b082c71de71cb42bb875c9de3151c0aa4c0381e2129258fc043245124263b5881291cb087403b48a380be24223ccc0570f31227e02b8f6e8ed3015c3b4489d808248a244dc0811f1d225602c92b8911b061494d488b88b62392444c081163d221e2308c02851b01841464883830a3d6a440c1851e8121de22c8fce90eb02fc7bb487387fe491a035c05300d5019e029806680db014c036406980a6) (ReplayFast.packedGroup 6 0x37c7a254f789362fe2a78c26905de53bc214802506fa53c4a7ac45329e7127c06454f185de53bc04880c8a9df125ca76c4770da94f8615f93e126c153ae17682a4a9d30cb447a54e7877e1792320c86f10d619026f7cdef1bed53962849278a9c719c494a4d07865a341a436c86d11521d3aa70c3351825537e3098eb6a9bb0cc468154db9d8a53661988d06a5e3015497854d78ffa0d32a6ac9b3077e26eaa69d2af27a553464488736a99f186c9e854cd866232aaa65c1bb057a09eaa64c33119bd142e28b85190a163722a63c5170a162722477c905066223baa62c981298725ac19a8968a9831c5c60c54bf8a2e1464621419581aa06529fec0d927f917ae27885ea9e83079c7a04827845a209aa29c71928a5502e06c940a8f8f08b43e3534b81be4d2a9c4c45b271148c606c9230a43b063490e4fd388ce3f4a7a6c22b1e991f0e15587c2a8c303b444e521f8902487aa26c0fb28c1503615b940ca86b0fbca1a544ba89651329fac18b27e94e3e233938ea6fb181c9be54bd85724e0a796c0d31e59222e06e888a9113117c444443b81e210ea443c059110d520622b9480a8c700e4a3154bb8c0a4cd29b1c2c526c53c7e0738f1e90eb039443a52e78cb24b9a936c64724d947ce15e91f2a97301240fd54b786fa135aa5ac5e311293d5e23c8f56a9670b241b854b18a4e49e2a57c60b039a4cd2a56c2b70431107e20f8001001e4822a55c7010bfd4fa62d586590b9d4dbe9b7864ea473035c44a48e3865608b407c8033247204e405a80a70416238c0335239806608b43cf9241258e1de410580a900cd23b619588ec8dd3091c3744895a4722252888c47d0eb61602844c1b127d12a9e2a285530aa22a9a0b3c16721124442a54c71f0e2a1c6c77354a7a94252962a294a38aa2277aa50c9eb0a922482a4fca2713ca0e6c4fa54958c365252a4ec61b0c1e1894768521f87d2469a6facdef243e37d26f7c6750ce237ba308c6110c1a189c59e4611968618446f9549b93ae18344e85251a8724942a4cc35505164972a24c9ad067625b2439d43920ae21cc82e5439a89250e2a4bd4951bd6189c59d54958c5218945bd549387360e5c59854918c0a186c30c8df2a6f737ac9bd8de49dfb00c477e548f8b8e52369de86c2a91706d40fc54898e0a0dfca43c5b5005952161bd8da0a90726744c18331146d52061bb842d081d51fe1aa8366a4cb06ec9324efd819a3bf2a3ec11102c551ee0748078a8f300f41f985bf073d51de23a8580a8eb196c2db841b0c9951ce17d8663060151c60d9821aa8df012c04d476180fa03f40c48760a8db011491453ff8bc64ffaa35c6ed0dce141aa1fc1ad287d51a62c8857ca8cf061406d85e0a10b12fc382416782de059c84240a586f20292a32c18d09c204ea8d3d1a707ea0fec8de51a7a34610048d3546382de033c0445461807205ac08d545f8b9a517637f84d6a8b7177411582ab01b6493c1e4800f002a501aa2cc5330a62515e25a84d6a0030f74800543587ce50d20cac19500cd1dbe2d485cc89231dbc248545584be4782a29c6750bc9207633a9384880b207420254518dee141aa27c0d704520aac42485e10ee6000c03343eb87d60fdc81e544da89a469420191a6a89b0fe41fd91c2a8970f8c1f783ed236551261f683e907de4742a23c1b1113d2b6e1578adaa88b1edc3ec5443a09a0f7c82254418cc61d22a1fc21f280d50f601080190e1a1c2c0995051a0a210c47f1543b804a00641da8665076150e6a1c83ff0802470aa1cd1bb080646f2a1bc76d111d50d61f09040913316a42e7481d903a2262300c5a30b8117f630086f30bf950ce0c290648dbb1b8c36e84e4a8631c443a6541d8cd20264229538d8e565072487c189271924360e885c6920f009400c83b500c2017c02e8903121a243c4838397077e43fc1959158a47300540029238a85f197c2e6542d8e0e492aa15c3e907ce417aa14c7290e71509e465848b11a9484e1ba9212a84b08343ce8140a847198425254219196150c464541f8032008c332866903f55076030805f0d2a1802a0dc8d111820efc46354198cce07bc98bd31724a5505e33292eca82b04bc1925413917222c419788b4a823018402f940f8b5217fa41ec71f107a49fa0ebc1ad1022205c3db92c710c6075c10483310c6150361258071003a084aa05c779102a0fa41e0800700d15026324864b0bf1501e155889e912b225410354058dfe1c0c0e2540389e60512a00c1ad27ff0acc10353fd891a3cae795882ca7f7011403b53f9a47a0f529fbd28904254fd629f8158a7e701540c6878ea7e3038c0ba809aa7df12ec9f6c38b0e094fae082801d061604b29f4c2af04194f9e38691eea7bf068c9ef53e582fa06040818162a76714849d588e727654f8e38a871719dd4f8624e92daa7bf12742ce53dd880e18ea08bc8af118a045c45a53db92aa021448c53d98e861d229ebc69527ab1cac3ae53d38e261cda9e8c397279f16942e053cd8c764b043a646ad858e1ab29e5c7110e6d4f260be817b008e027a98cc5cf0b9a014498c531f8ce2169498f863aa78f0c340918322a78b19bc2d3863aa78719a404c82a0a783045419253bf8cce1d229dec84f10f94eee0f1829ca7731d741b353b78e4a1ce27bbc1831eed4ed639c872506cd4c4e17e83708a4b149498953b3896a))) (q (ReplayFast.packedGroup 6 0x216c2f24e5786622622712c331199538462d781db0b9d382e32f876e98ab1cbc3824acd818211ac0d2859c958b0e3c08a84d695632b14558854d15a52b162aa854f1c592aae562854d0a9e2aaa540ca811ac215545444a818a9a153c5404ac59c4a155456648e991d2109c5628aa98cbe2aa2562cac518aa382c7088bd118b2109c1be838b003e00ac2128477018e495472b81fb03a25324731950319be397410d832d1ae6397c6de8b5d072a44e2a64cc55158a4ad6a648c589c232b1462a842508ee11ac62c8663256a560a62acc5511d31984aba88e898ab23a45629255080e1094213846b08ee4944015801f0716540caae955b156a07ec7088c549cbf0bd41284e11a4aa1094213837d08ee0e2ca8180c70056086c2358ab52aba494420386d705ea38449c28e410a8e3822708ce5b1c222f5c6728dc31cbe2d841ca81d12273080489c53858cf255dc960938498ab315462b94f10c1230caaaec65f0da1556e21280c711d254b69288364a9e3317c62a8c4518ae30ccabb83952a7d4fc632f8aa9084d23a6a968ac52aba198447494f127e2570c33094f127e22b14198950799ae150c66c54f3979a150c5e754f18cc253cca78955aa9e70bbc33094f291d35574330952d158a314447493f12a0d23a65628c510cc20da417794ed11d2541aaaed52d158a1094ae3846b2aba0cc4ae4ccc70a8e335aac0c4b317955576628958114b24b0ca834ab58cc64ad2559cab30a86152455a4ab39c7a153c559552d958a54b4aae95351aed57162a38d5caabb2b14a9695c52ab9571e7238e0f8a8e383aae2c33b2a59570e72385431ca554b65628c5d18462b14a9654d3aaee181ca6955bf98a2151c62255bdaaee4b04ade55b9865a33eaa8fc5451d5953de3308f4ea94b198c9ec52b98cbe4ae255fc553157d2b165628661294938662a285511c314f861988cc8958b55d42a993e129ee557c2a28c731d5a2b14961951eab5b150c56254f7a7c253be2a2854b1d252afe2a2854b157d4f86aba93e0a7e3557c96194eea7c34ae4ad6955f29ee4f849f8555f88d6557a9f0d5b90b3a56fc9f055b98a8a1544553859d1c420684adc55c18a8a154471153f1ab5a154cad9849b0b3a1514ae08c76a7c300942148bf9003e038c9ec93f101361bbc9f08354ab83296c0d0952b184956ce2a295b2a9ef56b42a9840729ee570424d86d10cda11dc5fc80990a8a2b0456485a50c7621ac427958715315706212846b08ee4ad42a285512b7256baa7bd5ad0aa615142a88a5b188e026424d94f72b7f11dc3685567aace4f3aadec6790e321d32adcc33b1abd56b6ad695b10a8a56e2addc331174956e62a595b7866233d2adac331174556ce2a88c46a9e74f0c13494f2ab63152c2a28e96ab5f154471055ad8a8a152c63655ab8a8a15442a58e16ab5315142a58e98aabf126c21254ef8936557c2ce836f29dd557e214801f29ee4f7c04d4f339e66557aad3c4b1186d569619a8bb2a81b03aca0655a390c6205aad0c5610e99567e2a58a6aab2f0cec53a52e58baa173c1d592e491d323a4acb8c22ab3b14746194f339e661b6279fcf3f0db1566e2a58ad2ab330bdc0645597a7be564aacac2f50da9564e1ab80c8ab23126c2ce558fa4de0dc2ac6c49b0b31562e24d86d0ab130bdc17180c8ab0f187c9e855858e4a1d72ac1ccdf065a35caac0c555188955fe2a88a8098530cd4614557d86623392abdc049014555e637b8738a7db0e249f655778b4e19e431d53b1a7621b42abac70727b12aa61c5837d0b992a965549575154a153455a55758a9e15547024aa98aa2152c2a98aa8aae7012404e55719aba1554541556faa6e3174ab6d55d1aed54dea9b952e8fd31fa418d556b85d6079414f55698b82559e8f893ca95ef0cdc57b54ed88d653b2ab2c72f0bf1558e1c184730845558633c9384aabf11dc35a555d865a338a60bc32d19fd2c0e5818333182d556e3a182ef053e0a84a778ef708521bbc014815d06a9556621b846b09a212dc21455578e7e1cb438255558e4e180aa90c0bf01825482aa9c62b0c262ddaaa8c72f0c05553e385924aaa9b1c2c9ec554ba3c61344269837d024200b2aa4c6792a01551e39b93cb0e2a1c5c67955458c32187c62054b7885211ac229412d805a04b4a5b4e6f8ac239baaa1c6190c3637e296ec3a925b955061988d12aa7f21ac42793ceaa7b06849f2553b8052007c0995539804e058aa9bc33b2a6b0cc465154cd867653326cdcd9b066a344aa99c331194d031630d8d50804b009406254f5897600b2a79d4f305de53d4a778025085154c638e874eaa5f308ca96c33518155386a708c2898233044613552b866a303aa79c477085200941be94f3283903160628428aa530e2c21452b98e864ae2a7ac09905de4ad4a77843729e9549e24086c089fb1ca427e55258de21d22a91c72b0c05548613d802b0851547e19d8d84aa3b18349e9551b8c4a1cdaa8cc5a90bf1545e33a860d2529545607884a898230cd460855138c321b0aa88c4770d614fbe9f78428aa1f16a4a81550d90f61b02a85c48b0d8154062b29500aa131c6433a874caa0f150c6295505a9761b0c10f85e6aa071c9c2fc5501877e47226f8c6710cf237c2a7fc55d0ac238d2a7ec02d062253ee25e8704a4a31c947d94873a4a221caa7cca491f6539ee2b28e7a9e8b) (q (ReplayFast.packedGroup 6 0x146c65d5449a892275a597c5451afd2c5e58b832d065e2cba583c33b067a0cc45835503943e275c28b89f6a98b39e4a6254d9891625b2a5bc5431c8950c6312894c9d03474489b858b23b1142e740850b1d8a27da740d431278a3a02a18ce371ca64f8628a8db8a78b143c28d8dc6a70b0f4c2fe4e819bc21434740526386622552928c7110e2e1c4c68e52038b4e19bc31e4c0d8e2e1c5460651bf8bfe17e410886b0a29719c438e88a0804b009489cc3091e3304a41904c6b9e3231e42ad8c6a804b2aa401295d69e3315842ae8c6096072c0c6174ed5a67e0dc2766c62518793b2629884d0988f15342a18c469d8b144c28e89c89d8312d4aab4ebf82b6496275cc9cd0a2a27f275bc30f062200b2753c985065e24e274dc7170e2a329273cce7906d2572c196899a9cf3572c4e04025804a39e41ac8aa92ab60cb46584e9782f605fc07181a8996315342a18cc8962f2c5c19c8cb09d0b52dc2284e2d9c5a264273ccaa9004a0d647378e2d865a26da712c0c70af9386e70d8a089c471c249cd4c658662265a2c0c37d084513f63389430804b009427e8e251c46009427e8e252b8e009427e8e2518ca160470b8e2c8b030eb41d2857f096a48d429184d30242389c91e85809c4f1c243a1830f0b5e1c12632c02509fa3894ae38c6509fa00947128a092572385c7134c6589fa15fc70980251c4a3194a6d4e25a406498a27ec4fd1552571a70ac2cd1af523fe2b08d7a89fb13f447f4d078cbe3d3a47fcaa91c4513f65048e791a0e385c95c8e250ce20e9c2a38e2d11fe38541d683a50e121d0c25a84fd0a464bdc0908e7d0e5200b418787049cfb16bc2d493f89c4b0e9c7124e799a0e385c95c8aa91c4f389433885471c5a384c70ace150aca1c6c259874d114e332c182886f0b4e49cc7134e5d88e212a2712c5471c55386e2a389e08c7f19c4448888f10d247a431f85372861385e19889909a0f3a4c5548d069c2712d429184d09bbf17fc2fd88e988f60f4a012d477062a0092212c32d19ad04b613f86c2804b04b492a8ddf080e009427e88e9084a11dca878e230a86153470995cd1c350096012812c8edf0cc468040258a9a150c01293e11c5904b66ef812d24aa1d0c2038e5d0ede3d3c27e8665084a388c235847724e639bc182871d1c4a39b470b8e911b9a121c8df4e258a8e38947134e6f99ea151c665476f8ede3b341988d0c804b19941d380250b991dbe3b795b71d2d1dbe6ef84070edd38969e285a72b7a21ac29a886e8edf151c3b78e251c591dbe33283a70ede4e1475383311a0939763a18e950a8e38ac3328f4f1d920cc468440258dfe0092714c6710e361d3a400c6710c761b6c3a747d3859a1f4c4008289010606040c7836c9bef38746fb4aa98e122aa270ec54b0a86390a6fbd4ef1c9d37b639594889bcf1d0c016830f2911377e50d8543141d364623b875c89fb12d427e4d078a8e38a2645cc8b0c3218946f34c8b9daa187c6fb4ab5ab723612554c66527b100961d384d70cca009438085af07164964214810308d6574c0ae48e98cca5532096c8e90e160094554955f1cbe52942ce8425084e031c0158029003e0e241be812d2b9e135c0b98ec0955320f45548f1918e52aa689c842508ee11ac41e8aa9156a322c63280c72a5a3b125f7c1430a0d2aa689c842707160e2400f802b084a11dc92a883d11d22aa40fd8c8b1a0e0d646328e931d8a2fbc75c8ec709fa540c0e88e7d1d7e377c2b283bf2295341e6328d071b21322e89c883d29b231962a685431c392b362a795ac907b23a4566883d0a4e557c2cc483d91d22b3472f8425084e0e241be84d108d611dcaae850907164954a8184fd24a2101c41e8e232bb2322c2a38e911cda39746e6483d98ca20f46f68e6f2b7a3a6c2a38e309bdb376c73c8eb72a923a3a41ecea11d0a3b4c6f68d171d7a156c25985a7060a20f2aecc54d0a86384c6d48e5d1c3539be2ae8e6e991738547138e5d1b5531966458c7b190e573463244fd8a4613f2ae6c5612b792b36474870b0e860094566955f0b3a397c2128427018e00ac014801f07120df4ae7812d09ae05cc3a486631d8349641b286f71f652b3656691391c5b3b042a385431c593b0674b854d1c411b86370831a9d4f3a9c2a18ecd270a3b02753cea7270a3ad2a7cce9f0a863aea9f8c0e50135305e60b8d8895a74fc474b854915a54fc62a1854f15912b3647487432b9a44e4212842708d600ac1c4837d27e23ecc37b83592bae167456684d702e6496433194f8abaf3124ae3c54329a715344ef4c499892151c63653f1a272109c1c58389003e00a4015842508ee11acae6802524aa23a420395c727e2573c52e954b0a1225e44c194d318e217e4397853098e331f42a18c70abab187ca244c8598f2150c64255d3a5ba00b41be84532ba305dc26b5259a4b20d52637cc6f0a8631ea52ed5d114ba152463655d18a86153c52d55cd804a23a4ae58e5f084a109c235802b0052007c1c495cd2b9f4b0c09655cd866238be4c785431321388e71785430a9a388aae5c33b06622612ae3d139084a55de06383649c5f38bc2a38e98aaeb556c6b085471afd556e2a1854d1abd53c630f851d0b8653268f88736950f2a1c2a18a88a27323a472fc70b0fcf19849ec45c58fce213c18d8ac50b89397638d85a50cf255dc1df860910d6) (ReplayFast.packedGroup 6 0x5cc190555d990a328a593cb27066a2c3258ccb0506622c62a9fcb2f2bbd54ce98e8bdaa91f0c1438e886e98933124a47550b8b1a1d3aa7fc54517d153ce25d85b318a94b0633895cd258218f2a47c0c52b854e7e612833b2a553096a998c24a5171a548d0d3d70da63e643684ebf982e31da753ccfd0fce3322747c57b0eb939d613f96289c433ac43f38e209cdb2e7c1988b8e9cab0cc4b184e29866a35ca6cad53f2c5135f630c89f49a0b037c35e82ad17f533d64c58c85866a26c2631c54519e9309e3108bda965f0d64597431b860a0c6a5edc73723e24ea2597cbdb184e318c5978545066a33d2631cc2718930314ad84c2797b627b25efc33519ad2f6e2a5895f818a55744c584c5866a27da062c025018a131450b47e38a8a3a3a262c0c5143613140628e870d891f4674a85451ca11b165ed8a08898b031470d895f06b21694062874329ee1f445108a09098a1b145c944c5818a27f4062895f0e8653dc2d283591442282438d84b30aca13140e887e30e9a2294453884d190a4ea4684860524e634123f1c6711439131606287d112ed0c6e2d284af0eda212c3f19377098a0c6a3e8c74329ee257c1ac80c5061257cc9298321038e04a40b9837105922e943e88bdb8a8a27b23e8cbdf1c521f4474a4ba5ab5239524afc0c51892257c0628c49276e16943a194f7184e2e945108c631afa2f6c5f8871b096615943a888a5109a221418b93a90c362efa6beca1d03a20b34338858d0ea6354e2b289fc98c72e4c6318c810aca0b3433888790d86186c61c4c6d804e3afa613cbb51b2a35fc6be8c271b26074438d85650ce21d34452884d2752186c6a94ba598da2f7c74a8e991c52074416687d18ce21632362cbdb17e239045d2458d8b4a2294454884d0fa221a43b89377051218ec2c686c49c831c6c2598565273d38a67368e951c523a62624c3091e32380c1848f19018a31245e7cbdf0a8a2f3a624c0c5276e31243a194f70afe0d9416382b91412151471b8e551ca215948d04c499afe15146b6495faaea31241968e6e900b1db442593a88cef19c443640c5818a3a1ca4740c5804a39d42a18a0f004a031475385431c8227ec3a1867729ee571a33bc5610a86257c5d18cfd03a22014452884d24e619dc9d4495f8a864a2c0e8895ea51715842d285432516229c4028a10a5170c146428f15895a1712720c0c51d4e150c2a587431c0653cca7f94f703a252dc40288a5109a49cca5d8e40990b0c14391886e988f152c73240c5a76e1d0c64280c518d63c54a7b8c469e2b150c6398c75100a19c445487711e2a30da062c0c5061257cc929832102ee05cc0e3812906e20b242a1950b2516380aa85c54b1c8532169db8c85276e58d29cfc305273d4fbe9f7844ca73f4e7cae654d38ce218743a685df27514a2e3a194f71422169433894d30ea621e445286c5109a21a4240928aa9a7152ca7f528ba6ee18ec1c78407089903162a194d30a8603142a58729251627aaa47c5430a9627aa78ac61b2a15031606280251ceb150c5054d7b8c36523a402cf151ce619c43a9458d81060e3c2039618818b03142a1895e818b3a9c3a194f7018a150c508854313f658b416685430e3635ecadc86710e9a22a44568771100a1b142c6836c9af70c246bd8f191c3935ee166867110f21d3436288ad0b1a2014b1948ff8aba158473a40c58e8653dc47f962b0a96150c6b58d851af622944269139184a074406293a89af735ec6c2871b0ce21d32753d3b71d4d58d6184854b0a863c647245633859a0db2b18c54b2a0d58be2a1854b179958b62ae856113f558ae2a18d8691ff157447f51a18ce20b348d04ea78a862852436c86d2c510ce6753832d067224dab14c5a50c794e563a1939524b152de2a594b6ac3b152cb0e56278a96150c6db5625839a24d2b11d2dd07423adab10c54312e9587e9de86c6ac27152cb09561d8a8638fab0dc5431c815866240844cac2f08048b9561581d20602b09c54318a15846196898eac1f0cb44c54e9d9d3a2f9475585c7109e1f4ab06c2010bcd3c4e0308f12ab7356e4639560b86fe0ecab04c42518a1581e1968cd4ac0b19ac3a4560382f605f4b00c047026557fe16293f6abdf57bc4e355f1abe22732401c771100557f619a8d08abf70cdc4c255f983d2326aafbc4bb2aad4dc69b886c6abeb07a42e855f38612497464d55f18a1a27f2af7c51113d157b609281f3064557ae08a832098a7314c2a28c6cabd31ce439e87290a552d8e673832f16c5579e66b832f16ad579672282cd1799578e71e95e1809605fa212c4251ad5577e2a1854b1c915776672832d1af1576e0998e3ca65b4cb41aa55d9859a1b0a715c5511c55574e3328f4e804b00945548e02ab9f06cc2ff487990f247a43a9480190f621e443491e910015736338871d0e9956f623a8422ab6f16a42e855ad8cbe2262ad5c65f0ba9380ead58e02ab3b4b845874e3d82f605fc071809e9c0b007401583b09c0738142a685431c05381670285471c7955762a18d6aaab7369c2a68db8aa9b07ac2ea4c078a322bde28d89cc95eb2bd419a8af695eb2bd419f8c06a86f1c4c2d394372a39342e1988cb48a2f342c28b8cc4a9831cdc9e594c096230cc4588554991ce483aa96c615187952fea5f8c431906145c62e54bfaa5a52fcace552d9872146c629550f99b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1632400c61b059a19c440086c296931494012480390021b021b6c0250aee3bcc396835d0cda0d64292836d2a3e00942bb872d06ba3bcc33683590a4a0db440185451d7d23de47b88ea9007009429283591de619b4215870d0a8a38846c48be91bae0b34a67861b29190db65ea89051aee1a740628e670b3a24041669491031e1b0c401836c86370c6c72a485190a215145a48b5d18b20cbc66f4b4996922d54627832f19a92d262598b490e36151c5e28c45168e331c6868da696932f5c6e18c5f19ca2d8431188058e462012428cbd910a22dac67d832f18e521464288b6318c12146428871b095e1544ad98bc7169236a46648d0d8c4620125ecd5e718a12cbe6b49607189d21ee2b2871b0966151c3a88bc5188a369c0e88c6c90a758242a895b319920cb46af4851ab82392218dcd0d063620f6509854513ed1d3ea8f8e628b1b19c4166874f263a163241bc71b0e3a33c2258c6610936113c41e847517f10c6e01284b106361f4e507854513e5155e75785451cc90c6e3a194f70aae0c6c2a289f50a8a06843388801138e186c3a6d4b30d850c6e3a194f713d60c6c6ea86dd27a2212c8f487392ac21c9c75246dd8c1249cc752431b834219c418d94cf0c36212c42691e910f61b0424087530ab24b0a18dccb91b8a2ef438e86dd186e074418d46dd8ce20dc492982c9038e542a2abc5570a8a27e22abcd011bb239dc5f58e491d661c8c1cb94cf0c3612bc4298805106e31e4af584c689631d0ca7b85570a8a12c46b98e6517a2398471c856509661b743a681c703a2494c62c474d8c3638e438d8bd1059a1d4445288a71152213441d87710b8e13941ee86c68dbb15146de44b18a8a1d0ca7b89f909622f4c71d871b0aca12cc6df86dd18da071c0e8925318b51b7671d871b0ea112c62d285450ce21f4c30d88010d861b0442884b117961c6c2b2874d114a229c426888510764f3c1ee86dc90a3213c1668d68900319c443c85371001213e30d86710e361594259874d10f2229463686c3106b21a473a47d38a8a353c6da8bbb0e36159459781c703a2494c61945578e8653dc2ab8e7317ca36147218eab095e374c1cb861b0fa60454263883510a2171c48681c724a631ca3e9cbe51d3a071c0e8832318e5155e3e980250aae213c3a194f71421213e33889cb299e186c425884d23d221ec361874f0e3638545ec45578e8653dc215858702ca155c71a8d6b1c8a201caf286711b6e186c361887b10f220044268569279e0e4420747d38e8653dc73b8eaf17d639246c58eb3095e37641cb94cf10a6213c41b84c7022a1f4c0e8832118f14f162c284950b41498e01281a12be6580a75dc559018a4b0a402c5a503a20c144024e6f81821612707ce6f0a8a383a737d5af1c8d395672a85450a8e276a72ad4a313d534369db835918f7284c2a28d77098a338a637c3971b651a7634e875c91ef53a447b44b189625602480c75d0b3a1aa496a40c5893a125406440258fd2009448080c51d7631ec6374c7f8e06588a637c7e9004a24040628ebb18de3c643f48901004a1f8c7254c7b861231bea6e8c7a920331bc18489010fd200946584c6f8fd200942a18cf712021fa40128c7f066231ba63fcf1918fd32c64c9833112f131fe3f480252c3931262a58d6e98235334a7049018fd2031401294f88fd30314480830919621fa4a6d8c7e8fd332c448083030e063124608850909a6134408a838f24c61fa44b04c11a4c6304472a8c49196256ec0e883311a1a39bc3888e5f17b6186468452639962240418489769823304472a8cb11c2d30464808309196239541ac8c109cab03146588a1e989331246588e550662318c66c4e55996224041848c52996332c4a438c652c3132c648083030e0658649e294871caa32c4284851d09a6134408a838f12b21fa60e887e926ed32c61ac92630a8658c43888cb09cab521c72a9618a9e72bec9708c5aa90f24041849620a78b586448083090a864e7a488c543142524069e289011222385a9e2c911018a287a71bc72f0e0a320e2d9948698db2294453884d10764ea4adc9376965f19c4166858d0e992bde2da820f0bfd240648889771e32244450d89011222314a480cc83165e244463687432c6e38dc92981c727c225149e293a9109647a4ab08af712014f8619b8990a78b38dc38686070c3e23049e28a1892031c344808e4d278b53ccad44e37a78a4f8471b563799062cbc388891124a6071c5ed861f139958d630c87172a652cbe4888b2f1e3225daa78c3a109ad2cbe4888b2f1749320e48880c529e2320ab19c4b509ae58ae02883b32a7f00ac0fc54f19e323122488c543122125564ab833512a9309e57392e117a51ed641887b4839b0734613495f8c3e2be2488d619122214744e5491192be5864488895f2c5653c41ac96192a7e58c65f58d010e2e32c24afc95f12e954fe38895b5196307441988bdb0c3233f472f8cb0a9e358644af953f2c262444ada87110b4a0744a789626ac5758644af939e9cf339e44c056198a8603145094f15914a229c78a8884ab730f84272495f9e32152c4af4ce78e2a1c5c67355a983b2079c0164b2996520cd4587495f93e6257c624953f2b5227ac4c5855d066e24fc92981c724ba0c849d4817310964b848f495cd13e956a630c8621127e494c92e832102e64b844fa5575a4ba) (ReplayFast.packedGroup 6 0x2d54012812d106a213c2938c16909f213c1cdc743004a1c2c3a481a10b42110c22384d102fa12d41ac839a909f1c2c3f380250a42149c6218c6919262e5c6488c7706b2213c64a4c458286140a613c7110e2e348a5eccc750aca319a5ead5cb29852d565aa8733106a53125aac83516aa2f6437b8bd497b320d43a1812d0e16311401287e717b24eac0938b55096a134473c87292c152f66096870b188a1f9c6128bd916aa31140968c27189e00942cd85a10932161262ec6f509a10e6e9e2839a98b3008c9b04c4f82e64cb2622c8351cf22d545e380250e863d3c3358b5517b204b49968c452756384c0b98c4d88861682622c025025a1d0c7a78b550cd62f6461fd32d0736161424a85a102e6309e99084d2984b284c2a389e6982f31dc2a38c4c97bf02fc1b24bd9906a2d549128e7897ab49e473c439b873605cc2cd4bc78dee49e25e2c35d0e8600943858749178a008c92c8bc702e6134c37a927911ed2f1e2d08443264623da5e2c0c50b3216842bc92d496ab009409688350a4e39e2597c37b07ad240e24c92aa8c77169431d485184ae2c7c1284835a27204b23b7c6091dc914d630f86210c322d02262d4910ce24ea42ef8752873713642218598839b33041988c3e825b1f4c01284c5025a07343778309073614d43f385452b660cc45aa4535861206841ac86b710a22e3c19e8c26873713140e68309025a0d6429a41cd898a04b41cd8835039a39b42a28b2e839b0d6401288510a8a06843b78711039a5674429c33112e91dbe3b78c7890a306844288711039a214c9708b0c90a71adc0d0833129e52146abe8c5e906b0e6c09688350a6b14d42a28903066231d44298c788a6b39b45e2853519c2302c4288ce48a6b1c5c1988c5b18be186429a94c0978b31447228e4910a3074430c871117b520d61ac84c48737169401284c5034204b438688350fce4b844288359178a15145f58bc715d20e6c3109568978b15140d092e117aa2c3c5e28d0097ab06849708717039a250a428c02503424b844288b9f066e2b9a428c02503424b841ac885119ca2c345e2c711039921460d092e10e2e073449f4835898a1d0c976812d0cd6214441a83590a8a2f9c4298bea906b214441a83590a8a240e67e88531a0120d642883590a8a1c5c50886190e6e2f6c50a869d112219c441a485192b6240c4288ce10c320d646728711279614d634e853517b521460128717178a223c8f4835910a1240e722963519ad21464288e6912060d5c75d8750978b1c5c6be873696c715145aac551199113165b184c506122d540964b63825a13141849536956b1c4445293b090070ae41b244c5900604b455a84c516ab15149cf4b2fab6a2e4255ac12d100654dc262cab5098a151438686b70aa20cd475344c58e1a1f9c3998bdf0a8e13146634901a7ae24041ae92ac92034f5c34a8900956b557438685450fce15446af49018af21b5c1ae959891e3151463a4803900604b4478890106761514a954901867654ba478c12d100623c42a28c2491e354d46114803825a1d0c386960519ea200c2a288f1120221ea482d5a924a524062a28a0f0c32151448094e317d5240630c8545059a1a7450a48f19b1636146c388538ce2186494a480399ea200c2a28a0e9007009467a85451006214c43dc33519f9214e2a2833511e22144387871319ce33e42bb835d018a2402428c6192a65200e2a28d872c6a329a34ec67126e64f2a31fc6710d8514d613f863e863735d419a8ce0825b04b418d869d0a691c761cd8c6e8d3b1bbc3f38e0e8a7715dc9eb4535825a0c6c184869d06b214d4a8f802506b2200a29ace6318ba338c7338e471cd6169438e867110a214ec29a93cc90a319c4a47886b114e18ec29b95cc8d3b0c24212c4252ada151460b442598ee151462e431b804a149418d80250e863d3c33583090d3a10940d092e110a1109618d89050d3a1094184854510a510964f9842506122cbc43d95dc8d3b0c6c01287431e9e19ac18483110d3a0d44b01469d8dee49e418883090dee1a7400c83512bb5241618d83092b6656fa34ec5930d390c6e01285250635201662d8c0b2296317a258c671299e177ca98431b862212c418d83090faa24141848804920b151455a48058a8a31ca3ead58318b10c6e188831b09630d44931431b8dde1f9c184830306361514258898f065a26d2258c5a518c231d46078c37095e1c8c5e094ce86371bbc3f3830906362ecc5c7832d173d0db633794e6863758244b88289ac1e35a46a78d75194612cc30d8804825b0c6c0968b491c1d04b618d8b490e9e2d54144836d025a1514509412d804a39ac723812d0902126c7338dc10ce21f52096c905004a4b0c2ba812d0cc249bc25886d5011e3daa5aac74f05121c343f3836d004a21e609688038a8a3ad47588cff0ce2200c2408dd7299e186c42ac84d2a19200e96185592b9a375c452884d299d04b65ea8e6b1c8e338c7338671025a12046e087d58c36200a096c6710b4a4b0c2ac92c12b9a21e46e088a50c36213409693a8851327dca8f89f7004a1d0c5aa849b0cc24bb4258854501062fa463b81d11bae0e5c9bb88550faa0a2416486d896ab27dca7f836d13ee2d8c5aa854513ee3ad463b8eb103a20b343388dd716d70e5c6bd4b63a9fe2d865aa85451d6a33fc2c68eb096ab15146c4458d8e3a)) (q (ReplayFast.packedGroup 6 0x5f408193649c43013c0994e1589e23eea67fc4bb07191636a54858c98ef453c82e822322ed130e67f84c285f733fc63b82fb09852fe60f98bf885f7197c38493d90e921bf4af6807705f62bca6acd5fb12710bee17d8d58850f097c1434b718a8a57123eec7dd023508ce5b8823315e5384e1d284b709ad383e39794fa9bab54e41394dc382c605f26dfcd8922fe427c14191409b13362413f8285213136268468281227935f62fe883517e535ee41a93849aa7031c6a94d77856a09ca6b4cbc317510bee5fe82b905f5354e06082fa99ff31dc32f87090e9233fc384865f0e92354c0ce807915e64b5c6accb7104674b34119828116d1354e3848d0d99e21d2267fc2ef1f6133d60da827899e33ca40be4ce786fa00b266fc0c704e5330609d800b109131de63b87090cbe1d2466f8c770e12197c66087490df621d466b836f02f2135c1d38ba899c711ec2834cc198ee197c38487491982337e0d08cd7a57a0dc2660c7090cbe1d2476c8533194f2e24a81873515e12c1e1778b06992b0e242104c91825231fe26b8c798e060c82611d50f0a3a308a63bd2b906c131ce24d931a98df0b1c35a4c6d88f20f52634c4e1121d142e28484ff0a1531865c492ec98bf40dc8c683e3232131661f09048989b197c3848c438dfa1d2261fc6f728223ada59cc54b1671308e65a8cbb0a32331260cc4e11b8d2ea636c8ba90da52fe68fb8bcd17f1305e433863c981b0dec5e64c059d8a3ae25d2d5df17493006086870497fb02fc1b14bf9823e0c825f2d1c7285647525ecd3ad0b9d2f4608f802c979b0c2c186802c960b0e945824bcb8e2247ac9e54bc581860d8a5e1c0bf01821ad25d4c47109492e5e23784a496c34014270904c96ab0b1410a4b49938e14644e64b1780ae513a582c12916092c1e987829e960b4f1c191830b00592c0e32f863e95eb4be42e749f38966159493f499b8132113a28bc51719c5257e928873692ab25d42b2897291fb121c8ee48fbac5a354c50448f9a98e57ba47bca150ab6281a20fc059083d23be39887049143270443cc99b0666253a427c335067e24da41bd03b048a0904117901c900b0ce449a4105820a041c38248018e2220da3eac6291ab11d4660c833716091d3e081817c8c7f1c24986458d8e263a22262c6291885130e1cd8b1716050e6e5838af4839b55d4929419f804a04b4284819f0342166c1cd863f0b1a15dc26284c3039a146c95a44c3804a14240d0859b0aee131439985590b42126c240839b0986187c28d880511de0d5c06244c3804a14240d0859b0aee15642d0839b09360d5c062873511fa23ec26188f8898b009428481a10b3615642d0849b09020e6c25884c50c3e146c4c589f913ea1c5c33888a0898b0c243998559004a125424e849b03420dc49298f21038e0d5c7cc86b1051a23f447d85fd098916362c680248c7f04b4284819f073618fc3a88b490e9d1d46012812d0a12067c0d0859b0c7e15dc2d0849b073650a443c463f804a14242c6c1a10b36168424a83590b0913f69d4884b051347a4997419f825a142401282890cc2126c3f385a10b321bbc0cf932d02ea0c462278bf9082e48da0cfc0250fce1bbc0cf849b0cc20d742bc8fbd11ee05d4227428985120c4489c8bd486230c445ea8288898713f4261850d914a21349e7442592b6146c4ac4311862225541444311851204b41888425096327cc28d89d2884b0c24212851b0b1910961848b5513f226c44fa880113d50c465ea83091e320094284830f0aee3efc1ae936d01890c3e1878545138e14544f4430f861e146c2878dc4861f38d428a8db6851312c473c8425025a142401287431e9e0a24a7286f50dee134c2688c4f18990a262128289096204b41878bd10a8a2f92187c0250a4a16945cb8b8f17ae2f4c5e58b9f1c822f32144c0250e863d3c212812d0a120a24292830f004a1d0c7a78525187d0c3e381830f06224b7426883a1088648f431f4289804a149421284b1025a0a242a289cb0a1a27ea144c7d52c120a2462d8c5f186620046114425896204b442785090ea2109247bd25918b20d523a8cbc50e06134447b8c7e896304b489c895f0ea22d244fb8b6117fa30146008ba909622f0a5b0c95f025a1d445a48a2f12be0c2409691390ea22d245b089f6906b1cbc2fd47518a1220d40128751092a16142cd4b9792ba14344ac458d93aa27644c3858d13592d566a78dbf196a16346e1495fa27220f4427c12d0a12489241ac309189e0c823a8c02506ca031c31fc5850b3104b63a1812d0e1620d45aa87490c7e213c3358751004a0684198833d25c224da3a8c359004a0684385874318c21484606898306e24b847cf92c30ab21d44453889327964ccc4af484f804a04b45aa870b073614843f3863f106a213c1ac833118ca261c4cc899d0c3e538a427c7e7004a0684aa28c0d06b21cdc44791e912fa0dc416489830d3a2f64940463f96aa1d0c012812d0e161d24427863f0cd6068460b80250342149c5cb4c67a2023ff41f490fe972f4b84371c99b065e253a31fc0250736149c1ac8a2f0a4e2364290870b0fce06841b882c9057203149618559146e20dc4eb875111521dc43718c010c3618fa371c5a503a23c54371830518da33c2427c743025a1c2c5aa8749106a213c3358b9718c300940d08743182f16847cf8370972f) (q (ReplayFast.packedGroup 6 0x33c0b794631ef6066a0cbc03521e10656121806e831f00d403441719dee4c9a08ec2c70d61046e1148f3e810f063c0438cd7099e16842cd846f0e16531a07cc1c104e5021e067946d02e2020c7228087007213042c3836901f204749d5819b0f5e1e5408d944d01ee05140ae8ff6823b13042c38369019e021c07c8039031e51b40418e45275605c40cd87af05a61e54a548067289a047419e892f0a4e1684a619485028e43ba043c18f28da4eac0b880870b42149c0cb825d031e16742d08f570106391401881950306061455f9349294642fa0cac18f0b3a16847ab8587032a24bc31590e707d2437a12ed46d02e2063c04385a1032e16747ab8feb1fde0f9c7fa41978106391448f408782e2020c7228087123d054e0c28346810f51b40418e45275605c42c380872692530c28485270b22054c87690c51fce53047f94153a6925214240838f1fd642ec86e8031030a0654491892f0c56138c2024087a7565214067946d010639140b8807b06d2161c7f48183032e1ebc3d687ab1fa21e041de8feb00620224043815321ba47f485c90da82a709f421580530306164423790c709a642ec64a815301fa436c4928345081610243b2884903560974153827321a50ef61b480cf02e2161ca3693ab1fd2060c0cb87ad0ebe020c72283bd086616448638ff088673fcc8fe84651fda0de429f8433081d0ef61b480cf02e2161ca3693ab1fd2060c0cb87ad0f023f440418e45006202241de91fd0d02051c86190b921791a060c180fd1de10ef6067817106d2161c0cb87ad0f0200c4044842b010e0fb43d9884528da2c740418e4527561c2c2c8846f09a652ec2c28c95032a248c49290d70e961d6c87182cb077a0efc206868121d53fc67f88fe709be248a866c3ed07de43a2863d3ab0b22134c25c8144a17314fc4924fe9a90a020c7228fe9218e0fb48658591219a051c85c94c189c2248a876c187030a430a862d349006252140678369299e43140cc87af05a643b41f794c0a1db43b427090dea99f4d24a428369299e431685d83ef2189533e01880cf033228143d782d325de019c19b813ea99b07049334f479e8e0b42a63d4bb06e1530e8f384d2a9833fac86f824500cd43c611a8066a1df3fdc87883ed21dd52ee3a484431f3e52ce07984a6a95300c40344cb78e2e1c5465b458188d61602a51c3e921754ade00d948ea19300a400d865b0cb20eca55fd0c721920fa47f447dd855a4adc55f40f981f21f72a47c0290765521e0158029290d51b60c7946d01d60dc23eec18502de00e43ee8198a90f0c4c1bf547985520b5a406c80d0f09513e33385cca85719747a74c6b98d625da15ec1bb057a084a931d263008602fc038541181d60adc180540b808204ca9e8c47307060f6a9e6c5db28021f14432862e83af17740eb83c2a78b493c1e193bd801e005444f53b18cbe4c1a9d7c663053d4e161628218a6ef115c247536d80a207ea9b2c657260d4d2e0f49333aaf2494a991c1e90cbe4ebc2e753218422032298ec5b3079e17fa97cc7410cb63d3a97ac67110aa4ea2974c487072a1b049de85c0a5b31bdc92952c5914a4cba8f8c619072e146c2e391f12a354b068f184d0a56b53b4348864ca55721744544405880a1cda2efc81d0bbe52ea940cbc904a11d363388711265e22a43b8874ca4730144673426f855648e2134c26f04d200923ddc0df0f753d8e0298f62a4f74a2410b5263849206cc1095209885a51e27dbc32b1f6d0536076805b029947ae15e80c8a3bb117c1bc83c09e9706347a551d581da16445cb51918cc6492a8c6c0d700d545fe31b86ae868f03540c9834700d1452e1f191aea2834a947a748b591b222d419888b8a27b15645e5510190ae17a287fc66305de1b4a84cc70b0e0a132c191508d8b46229445388a9109a216c3b89504a0771974962501d8bea2d5255fc2ad26951f0e19587c295672afc5594fbf8cca4bd20efc66703bd075e11d81d68f330154974426184c21e627d2c5e327223e941054fbd87ea00dc0344f3f8f821de40338005040d3ca6a0583e92482220c00980032411243e03e890e9e33010c93e4f1585da0b740644ed9809e497c0974ebb83c6494a75cc0f306e13ad602783b09d5f0c341904ea781e2348274ec1a31ce93a2632f85ce8d371a6c96c4e7983c6326a67dca710a9233ea73bc2bb270539d61ad80c89ce73cfc3684e6d8aba49ea734c08d29d5398e23f95510afd2bd605f80c10d610bee32f82fb15ea39060f48bd898b3512c8218c5920b92c0e91482588a0331b42804af585f62bd458194c49c2347648e083ef20b535ae1e886972ac933c617186990dad2ff637a86f702252f1632f83ab2a992c0e32f870905ea4c1c93487490db21734222843b19e12bd632f82fb0e122c0c0f28af496070bec5818d5f29892c0e384865f05f635ac7208b031c2239a47358025178a00b40908bfd1cc50386070809e9c830bd47204e6b8b5a0e942e64d6b8cbe0bec3848e0327b20d846afc1a125c12dc65b88d5f0aa235aa734c65f075a5532733c5a72799398e04f81a9030139567e887749c8f17cc3824e4583420602720cba90db206740738d0c9847556c2a585511b55145e0ce83708987308c28b42fb8cbe0bec26181ef17b12c161d68b049c7712e40b141df8b5e077c2e74e398d1a1a6413d4e358302) (ReplayFast.packedGroup 6 0x6c483782bf04ea09ec13e835305aa419c3ed930105a64d4403590751fae341483e846903165572682c061057e11e40a6936120f203a422e8d05030641a23bbc6bb0bb608ac1558f6f0d061154233845d08d2118c3a5907520f241f483b9201000a06c483782bf029a3f5c035877b0fbe1ddc1b252018706176c336822b055607fc10395651fae368490088350b6254a2ab2cf250ee60652ab1c6bb0bb608ac155955d00fe01f4006906f20ce3d341038353057e09f43e282770ffe18dc342555d8556015c44f878f17f606ac0d8884504fa41bc342934124ce18dc1a79258a43711cc03086bb0bb608ac155936120de06c456d8f4d0f8a3c9413f87ff0ee641ac34286372ac610dc839921b163e3f5aaadc08108ae0bc23e1c7c320c9554606f8d4b20f155367868f0b0e9155160a19064aa7308d48354861848217641f386bd01be116443083c3260254e2430c6bd01be0f9c22c88612a7320b4a9c486186ea41cc00a80070d7a0ab406f954505aa09f42ec83e708b20b4c3b5886100d6081c3178fd720da16f4022954d20d609fc83792650c6e3f4c40f88292a7155361248788aa8b17641f382ad0d7a037c22c87db0fae1f84980881f10624d441e38fd30d121eec249837306f2158431b842b20ee56f483e4363a0e20ab435e8459043a037c1f4907f2a8a55343ef82d504fa0d8c16b554d902e1dec9a8800700d50d8e219906d05860da40d985d910c6211431786890b7a1d2c909836320e64c249b6554580c60962a9cc7bb0a9a124aa9bc2d72a6b0dac8345533828e050c277801b20f60f941f6907923ff47fc7eb55318f1654be110906aaa571ae435d907920e2547e15c828caa1b178c1ba846707911cee39d8506811b02340c0550381921a6c7d9846f0da9301e603904307d246b2603c3dd07c641525a4d5031692301c28e89ec9fcf14747f3550b809a04baa36c66305d651b2a82c4f109d21c12a7fc4f509ee4a22a79d4f3043153ee19a8d16a9f303540c954f3a8e20962a75c5f527014386a7590e1086241e2a75c435085a41da795c0d91e564dda80ec47b203a17d401583daa9d311642c783e50925539e00f83d4a9cb15e47d9482b885a4ddc31c882b0ebe10429bbc42d26ed53860228070a02f538489d8245202d538611c823b20555376380864728fd536e0878160a99f0fa41ee9044a98f0fcc8dd5319a6320ebaa61c74125d938262a985551c11305e25a8c5484bb0bd412c416782ce09723e7c6611c0518d637b87010bf10a1e143825f182e1f3a205c0310c6a102c432877ca34f0fbc8d354c1a76e0d92827c5dd209d52ae37b94aaa97741ac2df9072a96b406c31c902c8f0f01640698786a9534c041e14291910e0a449fa50bb8e5616c485d52e58cca4b92189c02b00520c4aa51c6650b9951761d3945d1f7d3a6630f87151d252a0e6b6854f15053a4ea6493ce963b187c58e4abdab362af2565cacb0a9e3a626bfc453089e0e3c203931e950f2a1c567c54f0a9235fa566cacd159e1524749546d83c60a7a138cc9b2612013413854638a962bfaa26ceff0301394e2a78e528c77101c31d54458a8a25d28d0c4190c9943ce198898c99c7338c3ae4afb98160cdc57d50f1867a25da586c33d161943be19e8946a1db1b1450c50eb8a3625b286ec1a10b352f065e085c080eb01d403650db888a490a869c57b1f65433e2a28dd6a18f050c862c0270435430e34c8ea691f71a6436948f791f623dc51047dd81be1f7285ec65d0b62193a138c26b04e207e27f8c7212c193fae9c294ad0da5386e3f4860293530b0c9518213037a494a493c4eb17e51fa616193f68d8b1fa450f87070d890e261c484288feb1cfc97647e99fe61c34362d24b0d8a285c70d865b0cd21fd44d487e9124e152450447f59c3619a44b0865b1436097c7f590bd071e3fc450e86c5142e489450f8619279e212c3fa8349060e26427f5ce1b0cd2258432d8a1b1fe228743628a170a12430c4bb93b7143e18647f581c71936494c4c889a906061c5c12f873711221fdc1a450c38a12386c33489610d8a285c0e88feb276e287a85fc1c104e942f63628a171fe2287485e8a1f0c32386c33489610cb6286c4e68fe71fd6071c0e8897724a62644381871709a22c744f64feb8d8a285c7f88a1d0c32386c32d8a1b17b61c5c4c84fe79fce146c7f550bd8e5649e285dc69f0bf13d4e00e8f529fe33fc44a293b7143e4f5c34a899121760cd44db50bb91960d6c17a86d724464b827f8d3b71fe11b1670d85a90cca17341d386c4a1730c2c9294ff58cce07bc44c4ff39c2e25da7f8d3e1143d3fb61d384d09fd713444f64fe98d2a197c8d04e7788fa39da7f3c51b180a12d44f64f7bac3e171a7b2c72b0d3e17ea1b6c60f06d932360c48183031643ca60fc0531ec92e565ca8c1f04be32327b2c05500b23ffa168c18903063fe20e9c0d7055206bc01a827f046a0b44a2281d29de3035c12186bf28f103860cb82351e8d00fe01f80e099af012498d4b1dab0e146ca644abfa7561484491c04f09a1047623e811c8f5b126c22547ab85823a9a3cac91d125e0cd448c47818bba4f12340c72f15ee4c7401641fba4ce09d498492e703f5138e16182128867119ca5a440b819a01aa204c2c104f5101623683d8877b1ac47b286b284bb41ec8658169219d066e3118eda82df)))) (q (q (ReplayFast.packedGroup 6 0x41e441f95828a3f147c9199078a8e70b0c02d8043008a41ac8399473043a092c838907f284a41d41ba883f20f23a9c84086bb2b0151ce83f82c3003a08540229073008641aca1294bb047656dc83a83e11675509602d80e905860324236907908f6420435c847320ee509436b8bed20e611349ba83f31b61509602d80e90586032423d846d06de092ca3986d128213d867b0813e97ff2fb43c5907320fe56dca5d836f17fe41e41f98cbca7a34ca483b523187f63e0e1ea837b20e53d1623d8f1b81d2016c9b04f098bba176c83a8f1b2101300611380df20f202a410381ad063e41aa3bac58520f918be42286850c724d7c83b400b80160034a1245958d7a3d1221bd081018e119c231907520ee0f3c92a85b126dd108e832818d20fa02dc83d82b920e20b1c840872f0a0641fc2ca952908063f5a132d2291fad098e03f85f520ea016483f80cb018202fc1318fd701da03a4ae5907920d241c422c86bf055209fc11b8bfb05aa061c3f0907d106256f4a74907a84c706bc0e385f520ea41fc2eb80cb018200d41f7823d00d648fc3b987750ef641dc3df82630f6e1f7c83882a904fe09940ea82d50c6e52ec35f837d20f210dc211426381e641e4131845908ba41d42fa908084c703bc83480f320f2032c06080350bae01fc7868f0b04c641d41f492311f46136c3bc87b10c5e02d415890810bda17cc446906509c241f43ad8f110b060da42c38198911b05140858c008c5f014c44695af1091098e077906901e641e406580c1006a014c03f85f5210241fc1588401111a21247d19065030e57942eb81c70ee61dec792886304c641b42fa908120fe08f420086b90c5e3dc4a5d4263835e0abc1118206831f03ac7eb80ef20d203cc83c80cb017e098c836818f1e12086a0c7c0cb01d63f5c077906904c641b405f818f20ea4f4410d418f81de41a40758fd7030a01fc02980f320f2032c06083e91e5213840c784db20fa1dcc3be884910620ac48408f5d0eb61adc7c18582a7a300ac06083d49e133c34785845708b2116c83b907520fa53fc9e84263830a0abc3e340e1855209fc0708f0904c557ce26d84e115d557be0c6818b20ca47b483355ed85863c347858027021e57b4382872f043557b601382c30bda086aaf5d2d11a922f2483a85d7078e579e1f7907eabcb13e483e4f3788b63cdaa90c45d20f149d60309274a6871f1c836527586a651f423c93611e1a3c2c9a1907717e6548427b81630c9649d29a1c35308f24d8406582bf00aa020422b87910f464d0c83d8f5709d641cc9ba83d306ee104401595dd8c6e09ea9a1c0cb00aa115c04080bb0f62163c0cc836926851f0626d87c12bba577e2ed907e8f831f04920832b027d5776159832b04151e76009801502761e7410355db902a205c92092c7027654be0088206a5df08740768f032a5d3306416882925de3302ae5c05b01d60322ae2c3e907da41e42c8907a8f370aac15790710f3641ba9abc37f26ad4d361e193510bae1774840906d04964d345aa51d597da41cc2c995c520ea3c3407491d520f201e458f821d20d620fc83f51d5a3aa4884a7b9458ab8b4d1c27595c1a4e614c2adec1850306419483384ef269156be0c195aeab770f9c83f55b9878656d62ee907eab5f41949a49066aafb08f4576c035247d2bae0a290648b3f06cc83581bd269906fe837906b20e20a7413f8aea837b3c2c786801d005606fc0de957d0376071c06080e901da03ac838829d0b3d2bae11b8aec8b3f06ec837827f20f641e4834858f00563c3478583d329fe167c83f823715d555f6a8283d3018201c2a06c1b3049208520a6c465029a41f296fc34506cd20fe1ba959908b2147c0eb85bf20e2037c35f883f0bba41b4162940d08ee41dc9bb92df24115036074805b01913e8e06c806a907f55f41e141d797da41cc1ba959908b21e2c83594bb007a075ca06906c8a3f2fb483983752102218435c90710f16147c83544dd89ba41cc1ba883e8a3f08ecac044dd81d2016c41f837920ee3e8c28f847709ba177483682c501911376074959900b611641e384dd2b473dac83e4fa3808a566422c90810bb23e8c1e38fc989b6137c0a390649f471ae42ec80e9102e218c7d18fc8907f566441f908110c217649a886b920e2205c4318fc9045e08ec836959b8dd241aa41fc0e92b32116428f83c30782177426f84dd20da419483e82c508fa3e8228fc0e900b6205c963851f107e566c838483f80b652f228fc815107e566423e907d09ba162439a851eab3b037c35f8492ab37032415382c1058a41bc83681b10bba08ac103559987d20f747eb958397da41ca10fc27f043e0b52ac0c5d920e652ec1f093512afb568c3174889848a01b2411c3791112208c980935107c20fbc83987671fad0e2623a8388a88f01fca235579a0de4d0c8335575845641faab6c86120fd55a606f82b304520fa42194581a0e610dc2c0556581b6061cab1555180b603b47b5414d88b2053483c4fab886e41ca2cac66d059211e47d5956301be036c83c90690b2a554460186610da53eae23c86bb0bb608ac155920120ce06247d59064a40355948378adb0f8a1ffc9008684aacb11e402d936101d241a40c2906509f24d22a94c0a70bb608ac56d87c50ffe1ddc900c6370c72495483b4d058d76176c11582ab00ae06ac0068015000a) (q (ReplayFast.packedGroup 6 0x3c2c75b80b30523086c0a8c5ed1c8d02ce0148345015e0a9c07b8027021a044425e90650852419c83b821b0bae17d483a82911e6241f2057c0a9054e03dc014801b0042009c83682b305560abc840907120de02bc06495cb1fae02cc1a28eb706a6419c2b7827529320544835935520fa10a483b8f6d1caa4fd22b7d06d055e41bc05983530052008400d8eb7015e0acc84080271e1a3c2c323856f20fa3cc425e94fd09f6044a2b7d06d055e41bc15990810c9241dc31b80b306a6419c1a282ab20e202bc01094bd20d21e6c83c80b9016a03dc014858b0a7e4fd43d487a3108e10542b6837909b623a483a40b3a0da0aac83882a7015e008406482af20de009c93382ed06bd02be83682a7015e0d9c159908108ee41dc23d907506f211f483e80210f3641e4157906f017203dc1a2835320ce4fd43d293012b7656e2057c2b3210211dc83b847b20ea0de423e907d00421e6c83c82af20de0aac83880b9016a02cc05782a701ee009c3a586a504ea09ec145834506a641ac83381ad0a7e4fd43d287a90eca211c01a856f1fae162ca39479b85664204238879aab03191421445638bb60acc11882070f8a20c43ff8562aafb18e4837462f804e551422e80dd0b6a175c33680552afa560483681bb20de41fc03f82b10d7218bc3c75581aafa03740d582b32b0201fc040906f20ee0ad40da847320d6572c7eb8223040e3c943b98f6cab030acc02a845d01ba06ac98a876b06560832abec023031a061483e906908f252f2aa8c45d08ce41e41469074a7e70b1410e907f27e63c84a94c2f306be53a65ef9309276e53129f9c47b0eee41d2990c54f03314636114918ca41311ec404c2bb2b951ef615580db030a06b410387bd258e2024904907d08b64fcca23808120de41dc3249254a41311ec27589271eae0f4c83b907306e6482483f462d81ba41b483a81ad27fe1f14418801120d218b4a744d218576348293ac7c51e4a20643b983c3000e01b2870c24b0bf93d8683f877720d520fe26d81468f833d7484041bfa0fe06fc1c1837b20e61f0483c844d21c20fcc4e247c1837e03b441f41bf88f20044834805b18da0f4c26d84eb09f241ec83287c120da17d4840907f23d63d8483c80ed264206fa7b0c45d1ec147ae15382ad2a5106fe83f805b01da481c78191eb1e4256dca5d81be9ec3061402a80dd0b1e1ae41fe8cc109251f0683f8f610f8241e423c801120d24bbc93a82a7055654a6ae59070a4eb31b42eb847907a6136c27c9065030a0374a23890f20de49d48334f61802241a423c83d309f241940c284db18da175c05c907f25de0cac7b052ef844a08ac835878b20e11f0623c83d309f21f04aa890808f8300448349065030a4bbc3e0547b880241fa919c4db07a5037606c80dd246551ce0089068a84b06d41458274a80f08b444a46cd8d9a12a29e6c1c104f54d3606d80d7246741a40088fd69e8b0ab47a2521b87b241d28eec53120f509061209070a3ab119c234846320ea3dbe83e892720ed3d2e27083c69e8b1aec16b4ea79ee241ca6a6c06101924d8415382c3057241bc836907100fe06c4784820701ae501c3e295290ffe10047b790790c72486c83b4563856608c422a847908da11cc344907d20f241dc20080d92ab6158c24940758bb20fbc03a83c69a8701c47eb4d05837641bc0d9906b09b600ac01182b121022ffc7b5907d09c241d42fa8c0188f60f6a5ffc2b121020aa48388263031d21961f780b901520a9c02f837910ca175c9c28bc9043651c410e906f004e41ac154803520e201ac3b992d10782136c0a2906509c2063cad148658152219483886e92afa41aa432c3ef06f202e41e188190efa02a40ca485f90be41bc05482a701e63c84146847108d641d484090770bb221947eb82bd0dd20874576906a90cb092c15e485f85520ac4838908101e611c47904239847241aa3dbc0ef1f411dde22c803508023e8c3be883101b21ddc84086b91a851dde01a84011f461dcc968847708fa41dc83e8fcb23ba138483285d7056e431a0aac1550aaa103a316c6b920fd147e162847b0d5d137683983752b010826125956d20e1004628f801083af3c0c8354011a0fe03a4836947b043a18b426e907b17da004483a8f4524562c7c837801f005e41aca5d81b11f5a23a42eb84f315b641943de87b703aa09fc838832b17fd004626e907b23aa41f45f690730c5a51ec10e906d20fe03a402d85dd07c20dd423283c3102e4c04963882d15b641bc160801120ca3e84753847720f241dc0eb907101be1afc9bb4011a0da51ec10e907f0bba137483d8bed20e60f841ba91d520fa11941e18817258e2054920832b041200447a544dd8c5a137483c805b0c630b1c75344dd8c5a41fc074805b09ba41d423d80c9058e18b65f6907f20da42042ed82b328f6087483986310c5a41ec1fb9233049a41c439a863310be3c9440f82071802341431b87768c5b4204318907320fe41b42ed947b043a237483594bb246650041f987c520f221942cb862d0e665162318d07320fe41b42ed947b043a03a435b86b90d7641e4838824d20d652eca0087c510322194318907b23aa165c83e8d4d08d241d41f08375269918c61fb87350c6148ce83594bb279920fe00f92288a3f03a4a39807128e60b0c074805b043a0924835907f284a032483a851f08e2) (ReplayFast.packedGroup 6 0x1e8ca2387a7108a41f483793f50f421a2a2b9c0cb00224da427dd59908663f5a20ac15500520f4c132874b021a4204231802102aa032406580b320da015c084906700fa042c05784db24ae41f40c5853f0176210c2b94265821a4204231802102aa032406580b320da015c084906700fa042c05780f704ca41d420a925706ce41f41a2818b104a4fd220ac10d2102118c01081550192032c059906d0212419c05780f70eae1dd2132c10d210202cc83685e310bd0436084810d02163c347858415141a0994a6e870484cb10540aa8aed0d661adc7858f0d0212042c0868a0d04ca41dc20980210192032c83380af01ee0d9c1b2834506d249bc83882d70fb23f449fa907d09f63cc2576cf0b1e1a0424085810d141a099483b84150bae3f1442f907484cb191432482650e09283620a8155021a042c0148f0d1e1631bc2eb8fc520ea217c214907690bf104c01081550192032c059906d0212419c05780f708be1d5c83e87a3030641a400893692b3222547eb47a3aa664f123abc05700fa062c05d87a706ce0d149fa4415882600840aa80c9019602cc83680570212419c03e810d021602bc07b8029004e3c34785874b0eae1d6c382907d0316560483b8461271614fc05d87910fae1e9c42187a327ea15cc1a284db082a09ec83794470bae1abc1af86b706d249bc16b9070882b18dc2d8841518020de483a441382aa02cc836882320fd09963ab947e82ab02cc83687a9016641b442f841320de06c422a810920ce01f4057815520ea11e423d907d2102062caef889e82ab283483c80b320da217c209906f08aa015c084906700fa02bc07b8265210211f423b907d20ee062c29f837901761e443d387a302a909960d884550212419c057801b27fe178c3e294471032062c132907d06f211d483b4a0d90be104c8378455018202cc836810920ce02bc2368f8108de41d4840907d0bc6062ca23485f81660424408906701ba41e4235907708de41f429f846d210217f483680dd20f211b483a85e314191ea6aba9071045a54c47eb441388aa02cc836810920ce02bc209818b030641f4834847d08f211bc008908120ea41e47eb85e32b32501a209c455016641b402b810920ce01f40578f0d1e1602ec3c787910f4e21143d187a92102104c239846b20ea41e442f86371fa641fa42fc029004e09d48f7842684cb030443b826488270424833807d015e1154059906d00ae02ec3d387910f461ea484093152602030407b801b004e41dc209827b068a4fd483e847908de41d483c85e31f960992209d0772102115403e80af00ae1e443d1931526021e3c422863725ce104c29f907d08f211bc83a90790bc60de434283c3090e1042209c4550052006c20a841306ee10ac1d990728f53115407b802708f611f423b907520fa41dc29f93f506f21ea2411c22b046241c4ae58fd69023008406580dd019211c483c480f8f163f5a323c10b021200a4234845d08ce41f483c907524ae36821ddc467043a08247eb83e91f1a176483f40b3821a042c0138f0d1e16086c059907505ef17bc2fb870481673c2c786810d0216009c10d81512102175c109810920ce02bc1dd80b30c8e3f5c40782f7031641f423a846f20ee41e433d8362901f119c07b802701ba41e4235846f20ee41f483f83790a7e0fbc1e18823102241bc7e8875f27ea1ea620a87a1868a577217bcf0b1e1a05443238fd72102119c10e85d700fa0bda323d08108ce01641dd821d00fa0044870906920e241fc0c1836b01b61e3c3ef8f4481673c2c786810d0216009c10d81512102084c01080c901663f5c10480ed20f102ce01080c901963c2c786810d0216009c10d81512102119c109821d0bae0424833807d015e02cc17bd5e71f1902ce01080c9030641a49b4938306c502be0138f0d1e160a9c05786472102086c0599065021604340a840b3854e008405986472102009c057821b0d42032483f868d0d3e084c17b9075016a03dc3d087a50b07519409d907d09b6137c2c1907b0b261644a9480f48f4b092c076907120f21afc1f389d48f430a9c01080b30c8e420401380af04361a84064907f0d3e175c17b9075017202a43d0924110321de43b283e71e960f1c407907c8ecb41e407980ed20e23f5c1f781948c8f0bdc05780a9054e009c33682ad20e2191c83b867ba0ea086c10986e90bae0874870906b1fae2bb483f4647855a41c4158906f0cda0bdc83a80b3015e0a9c013821b04261ba410e90e120d63f5c83f90bb2812217c1b2929717fa41e417987771f410bde057856f05ee42022b7c02726c50bde153802105ee41dc23980c9015e009c15882ad20de41c410982e905e653a413943b786a6419a17bc407016602bc1538029003600840138f0d1e16086c10993630b62485c2fb821d21024b9c32a865b0cba41fc156827320e23adca95828d0dd2092c382907920d63f5c8f18401006a3cac1db907284c741f49fa9076816702bc0599081056241bc156907124ca0a3caa640b3815e0a9c013821b016611ec83a847720ee0de423e907d08e241e405780b901ee00a400d80211e1a3c2c2eb907f07ce0f0c4088fd104c60d1475b93f502a20444833426381661aa433d40b3815e0a9c0108027019202cc13d906f055241c417b82632b350bde35782f7042902ce1538021015e00a400d80271e1a))) (q (ReplayFast.packedGroup 6 0x3c2c7868111021e0544039906f00fe0d12039d3d5252d002e09e82f120e202ec83a83b72102178c15c80b320ca063427080af01ee05640058072876f098c1789071057620441a2c0b320ca063405d907509c202bc07b85e085e302cc832818d017641d427080af01ee4d3417890810bc2098e013807f010241bc83b82630c921022178d34d016641940c680bb20ea138405785e32aea0532131c139076d053692793bd079104e60a682f1210204e483680b320ca062405782bb1022098cae587c71fad098e1789081016641940c4807d017641d402a80af08aa11dc23e84710f2241dc83e907910320de427095bb078105360599065027241b41959071068a04e483680bb20ea02cc832802104c6115422c814d01924da47eb888120d1098e838934d04c50d1627782f1827241b40599065031201f405d9075015e178c23382f1068a41c420987571fad0d1615c82f1817641d409c906d0bc602cc83282f106560562178c0b320ca04e4836832b017641d42338263816641940c480af00fa03dc3cc4159817641d4059906501ee008406580dd019241e4237846b20fa487483b4141856e086a09cc2c3218a009c1618213029202cc05d813902b241e40a482c3028202cc832818900fa02ec83a8055015e03dc010847120fe03243b280ed0ee61e5c42484650b061d6c83e4159843a05648388149058605042eb80b320ca062403e80bb20ea0154057845907761e3c3c890810fbe206483f83e70d7e3d2c16b907d06d23c420acc149058605040599065031201f405d9075015e009c0ac90791d521ba41dd824b20d642049f98fd682b30524161814100fa02ec83a80b320ca02bc01080f31f32032483e845518d1050605d80b3102204e65fe86350bf21bfc08940bb8166419402a82f11e163c340a0864720da1a2c8338189015e01f43d1878f108a3ce47e8907f0bea420409c82110bee17bc2eb80f70052006c01080272a561dd41a294fd02b21a2434280bb0c6e49543a5858504c51e8e09c81410c8e41b410880210196037406487a188da41e23bac3670e961d7434484790ffe032406587908d17043c08882f6827b02cc1959064827304e405990650d1604f23abc2b9057e41c4837934d0452511a345c02709c5191e0599065065604e2178c2f11fae11540a080290042191c0649361058e10dc8408da12a41191e07681bf20f2116c83e42f185e211540138647017e41fc121823120e23c848364647843a084c836823120fd0bc632380ab016e11540a085d70166419405780f7005201bc1e984db0276490479f906d0bea420483f91d505e1191e014845501ee02dc05990650ee61e5c919813a828300a40a083d48ae71adc35e87c08adf00dc06e8f2b091e41dc2158504828304e40599065004e031c10d813d865641b209cc13908f241f4059906508aa0634236907901ba03dc057847320ee02043cc4139803615bc83c91ff027241c401483d3097a136c1ea80b320ca03dc09e84eb20fa06340a09241269a175c0599065015e3c34785811b20da0bdc2fa810f2102419c234890e827b04e4838934d00520f4c83d813d24821de483f8403032904e62b7907900520f541e98021027203cc1468d210a8210da2b7c02907aa175c1e980af01ba191c83e84eb20f606fc7eb8573027a0ffc838879f248215bc963877920da01a4002820c8ae700a41e9864720fa13ac83d813d24820ffc3bc85728c8f037401483d50bae0f4c25e84db0166419405780f71e1a3c2c0c6845b00e601f4005906720da043c17b4573a69a065483f456f82720adcaa8856e827b02cc83280f709b604f209cc2b90166419405780f70042032414695cb019603bc83c8fd720d2061409c8799248200043bc947b00d115be2b79080817711e4239907d0a7e41da059c0b3017613be1639080817702cc05d8265857241c205dc0b301760436161906c817702cc05f801b0176042610e82291a8502ee9a680bb0166031c084906700fa02bc014810d20fa11a41328fd7082641d47bf934d288e105615f906e88274d342f1943f20d655b418fc31f20f1099605d80570212419c03e80af262a4c043c792c704ca41d42f193ff002a20fc1e4426581760424833807d015e02cc06382651efa41fc27982f1880641ea132c2f11ec6175c0aac0371f050436014810d08ba119c83c857320e9043605d934d2ac641fa05dc0b3018e02fc0849067015e008405380b70316060c83e90691ed60044a5e82c321023f5c838906d045202ec83a843307da41ec27781468177353483f40b38212419c0148155017641d4059818b1eb641f2059c02102aa0324132906926d2043484087b720e21af422e8413019602cc836810920ce01f420a955c84cb0434840864704c915ce27c8da0882b02ec83a815500523dfa132c10920ce060c0aa80bb20ea00a47bf80b320da015c084906700fa02bc01081550192032c3c78845017641d41329077021a420401484290c6e1a14a95907e8177099483b810d2102104c01081550192032c059906d00ae0424833807d015e03dc01485e308ce15cc834818301761e3c3d1924f113e1e9c422907d0852005431b83c90d1615943a592df02b109960869081082600840aa80c9019602cc83680570212419c03e80af01ee009c23182650e96105483a85e30ae641a40c180bb0f1e) (q (ReplayFast.packedGroup 6 0x9be005814482730044834800b0b16163c09c426388b20f747914223802241a422c847d20fa56ec2c5810e841741d483682ab00b2037422a800b2ada420423b847d20ee41f404083792b76082a106d08108ee41dc23e907d2b760de4040805901ba115400581bb20de0aa4105d5ef262a4c04af983c0841341c435f934d08f611cc8409077043606cc0dd906b20de08dc3e441fd8802014c04082ad08aa16547b19375005e0dec91e418f817641f422d80dd1e1a3c2c9cc906b006a04f423d8473210241dc83f8401047a1ae40358f2b0efa41cc418837b0926162483d83d709d213c4944821a817711e409e84791e1a3c2c83880bb07b653fc0acc2c3043502ee9a3907b07fe0374015837306f60e0c839907708ae02ec10e939d16aa41bc84086bd105502ee1bd9073006e0e0c83b934720f60ffc23c80dd00d63cac35e9081058a02ea09ec13d1e41055e122907e827b4e64835800b179241bc0c79544827341ec79d907c822308a49a68f06821f567483f4109a0e600dc1ff82290ae63cac9e840bb8efa20c43b9880708ae482c8399375006e3cac1bb87bb08221adc8bf9080816716ac2e940aba0de4e1c83340a98016050a053c7c31fad01de9a6907101ba41e4057828d20ea0fbc05580a920ca01dc270907d02ae017c122906d0bba0cac93a820a80ef41949a6907101ba41e4057828d20ea0fbc05580a7015201dc83e815708de017c83688230bba1e74aed83c280ef41949a6907101ba41e4057828d20ea0fbc05580b300ee3d2c02f85dd20d902ce1f78815103249043be946500062222057d34d04c901de06580dd20f24d348388d2121020a34064907508d601d41bc907680eb0fbc9a8406981e6348200acfd7015602dc05c801500be4d0a00acfd7002a41b416391111fae04dc22a8591018a4ab483d8f5d0bea17cc83a90cd08be137c4e49077192a140a00ac0ab016e02e43e3400b9e1a3c2c0108029017641d409c9067021e0444005845508ce119422f8459210241f483b90790852108432287050eaa51dc16380c4801702cc83280af01ee0084005907d002a042409e908104c611f4064806920f24da40ab906928ce41c2034c109001641f409e908104c601d400a80b320ca02bc07b806920d206142f04069817641d4034906d2b32008409e9081001641f473b907100ee00447eb95b504dd01de09e908100d241b4005907d0042087403b9069002239dc7eb822920e101de084800b20fa01d400a80bb20ea02cc832801b1e5201da09ec00b20fa042403a8015017641d405990650036008409e907102ae41e40ac821d03fa41a4794878d1fad07f60ac821d0212002c83e8021027a41c40ab9079002a01a483680af017641d42f1801127060dbc07795991fae11d46a98301271e088c83b86b7102e41ac422828b2afa1a120acc109001641f4010813d20e2055c83c80bb20ea01a483685e300ea00540599065015e05340c29069002213ea09ec0bb20ea01a483685e3001641f40848075002a02cc83280af004255d40a6818520d200449118fd72ad241e2084c01500d241b405d9075058e42042f182b9057e41c483795752ada2b6c83c87c510324e44a86813c802b002c83e80bb20ea02cc83284db09be41ec00a80dd00ea41e40639468802b02ec83a80b320ca137c83d84db00d241b4005907d015e008400a818520d200441db8fd72102042491190792b3208b421941098b26389200ac0b320ca01a4836832b0166419426d80af01ee005484082630f310056084806920da002c83e80bb20ea02cc8328055015e00842f18159262a1da4980876b2aea08348388015035a055c1e1906b20f20fa44074159817641d4034906d0bc619b4005907d0052008403f808111a641bc83b847508520324737864b2a450426034906d001641f405d90750052031c084807f010241bc83b82c1085242042c2864b0bc6548c469410982b241c405f806920da02cc8328055015e006c98a876b03fa4204160906f0212204a0fec0bb20ea02bc2f1957504150566034906d017641d4059906500aa02bc15d82b5210241bc2f1807f03fa422203bc0771fad01a6161800b20fa04e48338111004201a4840847d01921d6caf68e6e80d301a40ac800b20fa01d405d90750166419401382091fae3ca41f490690522175c1e388190efa084c05d907507d20874037429184123f5c05d90750042009c10a821d06c64e647b0938280d3056409c90670222043c0138f0d1e1601a47eb820905224202104c0bb20ea009c104821280d302ec83a80b320ca137c83d84db02b2002c83e8075015e009c03482f1030a41a42c9834520ee0edc84080bb20ea0564005907d00ea009c83f88610cf641c21dbc47d0eb64e4a1a2c4750af901a605d907507d2002c83e80290102000483b806908ea10843be857d085620c42c3848c85e301543c888a31032001c10d85d710ed0566005907d00ea02ec83a80b320ca008483c922308de41a4064818501da3f5c0ac84db09be51a483d4159817641d40599065015e03dc2f0841f01020f8c09ed07723fa41ca03ac02101960374064846f20f1002e09c90670222043c05d9075016641940138f0d1e161384005906d0586086c1098151043a420409e934d20e21ba4125906b20fe3f5c01a8074827b04e48338559004e002c83682c30436) (ReplayFast.packedGroup 6 0x88c83b882d06f252a2007c07300ae4204058906d0be617b483f80eb20e203b483c807120ea0f9c22c85d71e1a3c2c0079065027256744169301078e136c446400f816241b483f80eb20e203b483c807120ea0f9c22c80cb00e6175c02c801120d2016c0058185037a5674416882926020f0c13183c7001e0de4839884920ee01146828ce6837b015c84080ed20f2004483485870b16444483e40b180e241d483f80ed20f20f9c22c80eb20e2032c06080bf00e6175c008906910460aac0eb80b080e701c483a907f002241a4039906d0bba06f405f80c1019603ac076882320e241e405882ab08b20f9c0ebc13928664f120dec07120ea41fc039906d0bba015c840801120d2016c0de81bf20e201a415d829120f2032483b845907ce11f41bc907d0786486444541bf80e2015c840805b037e0324238820b20f106fe02b84ee837b01c483a907f00e641b42ee80572102016c05a90710d7e2b0c83c40b580e241d402b9081001a41fc008906900b601a415d829120f2032483b80dd08b20f9c23e837920fa0f0c2c59301105a02d4246407380ae4204006938480e3015c840800d00e201cc0df906b03ae41b40de8b5483af41fc02b9081241241c403880ed20f21afc0df906b046e075c41787df00e602fc9a6847b1e160aac10f82d705aa41bc1b4827d24da2f7c1af83d907aa0d3cafb41bf80e641fc02b9081241241c403880ed20f21afc05f940d20da0aac11581d7105e1f7c0df41d780e641fc02b9081241241c403880ed20f21afc9a6847b03ae0f52039d07f00ae4204904907100e203b483c86bf269a016c00585d70bea41b4155822b00e61f6c3f0876b1062081c0d581ad20d6010c01681d786f60e0c839907707e64dda039c05721024824838907f0bea41b411582ab00e203b483c86bf037d01c602b908108f6016c4204057801a41fc02b85d70bb61764836907500e641aca0680bf00e101ce83f80570bb241d42ed906d0bae003403980bf037a0852039d07f001a015c2eb85d920ea176c836807180e24d3ca73405780e641e483f805720ea0034086d20720e60f84006920701da41fc781906b297608ec59d95b7167901ce02b907520fe218483880eb0d7200343c594e120d608ec26e4057801a41fc02b80c108da11cc83c907700e641c4086878b29c241cc22693752b6e52ec1f98dac821b015c83f807320e2043400692ef269e41b2086c01120d211e483e846d20f2162c006810d0b3a2dca086c47320ee11b483c80c1001a41fc3c594e1297611349ba95b7169901ce02b847320ee0204008906908f241f40c3846d20f2162c83f86b901ba1154060866d001a0b2415686d700e6237c24880b5a9c24dd2039c0c1001a41fc11b81d680af41fc02b824100ae41fc0758f2125de41b202bc00d00ae41b42cf800d09c5015e02b907d08d241fc00890692aca04348384057a0fe47ac008906900ae02dc0c190672a56480202bd07f23d60434838934d0d7606fc02b805b00161f6c3eb876b249a081ca009077035641ac1c1804300590036006907100e6037483c951f001a41c405a810d8572572a05ad075043a0034838824d20d6092c836907f00b601cc06e907900d242042ed94010f8a2064005846b08de41dc83e9391110e136c5754073801a41c4125906d01d641fc008906900b6002c03995cb08aa043405a879b05660abc83c908120de4824148847d1e1241d483b907d07ce0de42c583c3102a210caf985710ada1d2c29f929720cd043683f800d20e201ccae58455049641b410e801120d2016c086908100d2482423e907920ea41f41f385dd030e4f12086d07f001a41c403995cb08aa092c8368057049a41ac10e801120d2176ca00876b021a4c540c3907d08de56f423c90790c5a41ea086d07f20da176c336808111a641dc23985fc80e70994006c00d20f203b458f80732102016c006907901da0ad423680c920d6043483f934d035a3d3413f841480e7016c006907901da0ad423680c905920b140398250856b003483c80ed00b60ad45619080856b41d40069079043a41fc35d80730ece1372039c31f001b08740089069001a41b41b580a920ca061403982b520e901ce83f86bf269a0044834807303321ecc3ef94791e8a41bc6a4908080e70044834858b00e50ad6006906d002241a40549065030a0dac9a6907f00b60f9c4309081056a162c83e8f6b0f4a4b844d642b587ce11640cc87b52b39003683f86bf043a0044834800b055600348328139016241d40df87e11062500c83d83fd11163f0483e41bfa69a0044a9b40b1855611641f385dd2b3a20b4980876b1ee90036155934d043a41fc0089069030a003483a845907ce1e02006c2b5002241a40c282ab00ae41fc35f934d043a0034058907b1ee6115c22d8f6e816300340089069030a0aac02b907f0d7e4d341fe8f3700e706fc83e400d802241a40c282ab00ae4d3483f80810162003483b838308e601cc83d83fd2b3a20b4660876b09b63cd41034073810241dc239838300fa419c03f906f002241a402d800b1e1a3c2c4938bf32652491427485d71e3241ac3de8072856b0044834818520fe161c2c5858f20fa41ec15a8081016241dc23a857d09b613aca2d9074856b0044834858b20fa0614155805720fe1afc9a6821d06d606fc16b90751e0a1f5a148c4771011)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4832818520d24da40c6907d0312419c3d480c1017a00347eb800b1e1a3c2c9168075014e41cc2b786bf20fd029e028837b005a06ac91d820709ee175c79e4075800e02a4832818520d24da40c6907d001a3f5c1fa83ff00ea41ca03bc007015241940c2906926d2063483e80cb001a3f5c7de806f20e656641ff907500eb3d5c83d400580d241c43d480a920ca001c06580c1001a3f5c0298849262a4a6458b87730ed6001426d806f040e0efc2eb921a80e701fc03e957880d302a48328007019600347eb80ef20d206143e3405d8152419400380ef20d206140799079019603040068fd700a6212494c8773000600dc03785e120e60fa426d8f7120e901660d98007017e02f40068fd70016086c2eb802d19ce0dec83b9075113641fa007c00d1fae00dc00380cb001a019c7eb40078016001c83a8073001e11e483e818d20ca0514039800720ea003c23c907d031a0174832400f800e41d40068fd700b241b4034906500c24d84837800f0ee63c947db406980ea09ba007c07500d241e40039075001a3f5c007805920da08a40388ea680eb01a483c800720ea01840068fd7001e01648368229269a4d8483780750bae2b6c792877300ee13cc7a8907a80ef0164836800720ea01849b0906f00ea01cc832818d20fa13d42758423019101d6039806920f2001c83a800d1fae003c02c906d00ba41940c6907d09d641ec905810880bb01a483c805d000e41d402c906d001e00347eb84f309f241ec83e83ff0b120444416810e80e701a483c805d000e41d4030800f00b241b4155800d1fae08a49a6807320de01d4839803707ea01dc7b14075800e41d41bd807480ef020483b847326c101d6039906f000e41d4030936100d241e402e800720ea00347eb800f00b241b4114934d08f611cc84090770d7a020403a83d70bae557203ac00d1fae014c007934d00b241b4155800720ea11cc83b822908f241f49c587d700d241e423d90810d7a0b5c1b480c700ea1d2c1b2407589b6003c02c906d05564d340068fd700a60174003907508e641dc04087910ffe211c114806920f211ec84086bd17f609f423c907d018e01cc8378f0d1e164e24343907b0c6e13a427890be80e701a483c805d000e41d4007805920da0aac0068fd704524d34029807f288e4c542eb82d300e241cc1bd93291f5a0f5483b9081018e18e43ee836904cd01c601b83f51f4501a6034800720ea0184236884080d301a483f406b830a41a2034d081000e41d4236805d001e0164836800d1fae08a46a6405d800e41d402e907900d201ac840846327a1017602e907d000e41d4030845d1ed64202035c00720ea0184034908108c641dc979845526c210dc5f9406980ba41f4003907500c23daa02ec00720ea018422d846908c241e48409077058e4bca003c00b00ba02dc003405d80b241b4ada800d1fae003c11482ab269a01c483f400780d63e3c035805d00d2117c2329077000e41f2034c00f00b241b4155800d1fae08a49a695b50299001e034907908de00347eb92f3000e0f8cae28fab0949001e007805920da0aac0068fd704524d34219908120fe0b042ee906f15b61f1479288190ee60f14003918c80d7003c02c906d001a029a034c00f00b241b4155800d1fae08a49a683e908b256d444a40598586017c02c907925e641dc035806920e901ae02c907900be0642034c00d1fae579c02c907900be41fc1bc800f269a00347eb80c908e2420403a88190efa065202cc05f001e0b2483f80c900b2082483a8861041a086a02cc00d1fae41fc200800f0d7e090c240934d0592002c03490750bea11e423983d121021b5c83e90771682083c0a2805903f901a62eb8455001a3f5c200800f0d7e090c9a68861210211f423b86a120fa41dc7e5881726021f7c416959d1116161c83481a906d23bc416c906f04fa4992007d071001e41fa02cc18d20c9015e8f784a680230ae417e400f801a3f5c00785d70022015c836805f027a4e64835805920ea1764840806900e5016615b800d1fae063c3d04057801e176c2ee908120ea0aec789400f801e018402f800d1fae41d41f7906d00ba23b4832400f801a3f5c122800f2102015c83680590572032202bc06b001e42040068fd700163c8403b90750dd241ac02b80ae80ef115415b800b051a11e41e683d120f241f403b802f0c5e48f203bc00d1fae0adc146907908021ae406e8fa30ef61df443188310c66124c39985870b124772035c00d1fae01ac836813d056e4e648358077015e41d4146818f20f101de0068fd7218e01da057c00d1fae00d491f907708d601ce3bb907880d7003c840800d1fae0acc02c8541019241bc0578adb1e4a1dcc035907508ce01c2035c00d1fae48c40068fd702aa01aa02cc2b3001a3f5c063845500b201c483a828d08f211cc83c907d20ee1ae4200955b0ac6062c0d8906720de0d4c8ab81ad20d501c61f7889480b300347eb800b00af050c03b400f8576003c0644011801a3f5c118823d20da4e64835400f80d241e40068fd708ee41dc23d90751f9620643be840101ba003c836801102ae01aa008c00d1fae00d4acd400f801a3f5c118806e801b01cc2eb800f001a02d4838400d80e6175c0389075001a41fc008810d20f1004600780730bae01c483a8057210241fc02d845907ce06fc16280c908ee) (ReplayFast.packedGroup 6 0x13421bcc70b1f1502d605a91ba85970cc468d420384063b9433c8ee8840719c433a8ee0827f3b9c776866f1dd5014e03d805325fd019e23886cc8027033401880670ee61e5c968807b00a60634232946509c24a64009813f04060f22124c24924c5055e165815686d71a7c90b86550cba47ca1b1c67110aa4f3a1a2c6530c9a0b04359431f91f257c44f6423d899e08f2178d5490b310406281810118890b665df854317790b5e0ac824e85ab2f1c92942b58a4e1cf2141c67505050ab632d93d8816719640594291860e2212143c03b073a203404441bb83a221343f286e10b8506a60dd81a8850b0ccc4b5427f8c420cdc4c940f588fa3c4413f958f01ea1d1c13f8f6b058e1d6c7888181050a0a1ca3b8eb9089d0a1e384870b0e8e1c34062823d08a50a1607a818102fa1c2c3a3870d02061d6c163847d02c60d4c7ca953b084103d613f8f6b058e1d6c0be8f110302040c5c2847d06ce0d442c2911104de4f6439780f50e0a139c75c85a0850721fc3a9427f9e2205f40c0806100be2e143ad82c708fa50f4137837104ca0ef4397858484df1d6c23e8f5d029631ba07acc831faa010436486cb01e909ae22c8f2884cf061452542658d961d22131c72b0af2090e354875c848301846064223a08210bc81f4215842a088c5a6423d809e54ec1da423b930e0ccc4d642399f760f4a11bc01d004e04ba115c2c306bd088e9cb821507262cea110c125023e320a10fc04f1ef10856a499396841b1434ae6420b80a608a415592988413097c9014207a16a47448d98f2d20b9041e08394f4840b11b427f41fd8c7a1fec1a441d7820605720dfc0e3008f011c04e41bd9f760f5a0d8c1b10c0a183c59d41bb845e405a0d8cb3d0c362dda0cac6090c2e2de2003c007293a065430f86131d9d0656a4e81951db506a680b822d044240620cbc6e70de247ba0cac5bd293a1dba0c8c0730c3e53220c7c02b04e609e416094748313009c00d81f882af187433a948d295d055616f85d0829b197413582a282971d04995413d8cc60bbc36c41398d263e4208dc5d10e020c8a088c3a909ad043e2d983cf0bf1043633482a482131c5c4c740eb8aa236da070c5531531037623a80c88017002c850908f04fe426a065c55b1d1902ee73885611d2102e674a88ff1d6502de38493be816b301c1fa904881631d0408e8a38815f0abca2340ab81e64882054c38f1d25029e25a8fec80ff0c3408f931080ef097c8c540758a62134a039c61f0b8d01be32e826b0ca501ae0f6812b064501a655e85531ca5017632d866900490166ad895c2805f19a44cd40158cde169c143400f8cce079444c400d8a7e052a005c00b23020a0c8a1400b850a0a0489f4007a6f64df4a488dfc800b1064001c65b242d0006005906d015241940008007017e000c374906b17fe41bca9482bc8007002c836800d1fae001400080b9000e032c83880f5055a0aa4001908120de41d483f8bc910ca175c2f99077242650242c0400b800a000400582af20de003c8338181270d003e05490650002001c05e879b20f2003c0068fd701963b8c920877928f601ba007c00d02ae3f5a002c001000e03bc83882ab20da00bc000800701de41c4154906f055a4204155906d017202a4832800d1fae000c83a80050ee657ac26d8fc909c241ec1db907c800b001c9b4800d1fae03bc838800320ea0fa4065806e80070004154906f055a42041558d4920d900060549065000e032c0068fd7000202dc002800300d64da2002c07320e200347eb8229000a41b2001c001001a01cc00380f5001e41dc834805d20ea02a48328fd700b241b400187730f2e3c945f9932909b6175ca978882801f02a4832800d08c6118400a4003a0d2016483680a920ca00347eb8073000e03d4838800100ba41d40658067001e000c839920d290a175c26d811b2482220a02cc00d1fae01cc838800100ba41d400380cb00b241ac0d9936320fe42048ea806920f61f6c2018f0680b300347eb807320e2001c06580bf032e1dcc3df807500b241ba03ac77b0fbe1dcc40f807320e2000402e9075000e032c5e48d490bae420483f86bb1e8a0b541b4827d17be49943a586370d0500160399071000200347eb80052a7101ce00080b70152419400380cb001a3f5c079907900d74d0c02e9075001a3f5c22d845d20fa42042fa80ba80d3001c065845d1e8a4da4a9a405d81524194006845908ce119483c8015a102005483e40058366001c05f800d1fae087410a800520e2090c83f4005800e02fc079955120f2420422c85f520e90006000906d000a00be10e800d1fae4a8c11c400581524194017806b000e4da401780770efa20c4000906d000a017483880cb001a3f5c83f86bf08022f74ace4059835e0382017c00120da001402e9071000e032c0068fd700a64a640178037006a41cc02c906a800b3c34785807f00fa41bc83381bb06a64d0494d94ca800302a483287a9000a41ac0d680010ee63c941958204800b02a48328007019600347eb806906d200043b9877900e61ec48348185264253e2000c7a9000e032c0068fd700ce01dc000800480e73c943cb80a920ca001c0068fd7001606747db8ee3015501a603490710f5202a48328007001a3f5c0398005031a061483e906926d201dc3b9877d1e4a20c403a90752ad23c448404075800e)) (q (ReplayFast.packedGroup 6 0xfcc246848f0b161ae435f912f238a464c07782bb019201c423b9165089a46dc08b8bb906ee52048a4839f0abe0a2c302861d015e4612038c45b071e470c1f9848d091e162c35c86bf225e47148c981ad043a092c0389048835b03bc35b82fd0e7a18440cd85ed289d045e0d685bf044a0752030c019024a2f4202fc9ad13ae016e19a89868047088c7ef40198032008c02d942105aa149c41f405b8032017c02d82552825006600c88c700461494a104021a6b605fa00cc01900461f741334019a8422304409802300c2136c0e387db0042006437b86f30e4a1c9c190812f22820684a1d8823102257d410e87fb1051018626d80210032508409988c1105e045c4099413101e008c393806111a2506c46a860f21bd20be01187db254a00647a781a1175e38d4a0f933e90271ce4011477387c6456a1b6c5a706d9099e39e8022817b00d413340338066099a011c7db105e4a9405e883f0e16008c0d08749116a04a4648877306491b1e99f81808047232c46c88130fb6008c17a82c911aa2304a1386250a3a1b1c43e88930e6e1c5c45c483f918a1514464482f915e1524464439d86ea0e72416c1ef0cce2f62414c8f311c207a44834023804622c240fc65b25d91fee46687fb11a1204e011805f00b6095c45840c3845a40da011c05f00b620dc10e92a5018602f402f805b0032008c40f92ed102606a240fc81f11d60cbc47a47ff8ffe0c8a412c1290ffe4b4a3dec1290f7a4b4a411c7db254a030c05e801900464bb41b88813852e204c17e481f866e22e20a9c03502a5206633092ec902f1c6c27e4815825e0c8a409ce2303f1204697087da901f1f6c05e805f05ea2142406c12909ad202633c886c900319bcaec47ff8e06135a3fdc5df11b51f9609484d88fc3026408647db917a1f6c46c833511711f7e2d183bf0b82215ca2947dd8a4e50823edc0c329811f6633192ec8faf168c30285c08f9b013caf047c984ae17fc17a80068f8b1f143e48ed10c4637ca3e4c6170c1637aa3e2cb4316f618245bf45898b12415c8a591bc8f87454c11690308f830a5c94347bf8e021bdc37e87030bfe57fc31a47bd8e06134a3ddc64d0ca60b0407c47b7857e17ca3dac13d0335162690f8589209919ce33283a728bd120e33984830d811ece060809e8f631c243a18e2729f91a4e3858105099a0f92281c72d0d26140a3d6c5af0366173a3d4c6b90d7e467a3d3d4cb053d1e961988cbc8f47322c76b95431dd114d607483708337066c29a94971bd218ac5bc419b8f4637f40cd8b868f475254a4b861d16851e861da83b10f3b199444c479b8f36152cb0d479b9d22151472647999bba150c6e8479187c2531a3c7d1b323860f748e8408180f60204841478d88ea3252006c42d0019167e38a859e8c8f478c26b40fb81f63454589833f195503ee07d8b7b0666367207dc337066a2caa068c0d101f6297c19b8a8e81f70ccc19f8a7481a328ec5228335147900e6068803901f5063637f8646826f04dc0c28c8d031a444a3c0c0ef06de0bfa037c06f08ee40ea3bec51514051dee5b0905e85a30b4480381851fed1dde2c884a28eeb078c19247739df60602287c50f13e91dbe1a894da8ab715742ad8dca8ed7547495792028ed346d48c186392355061e0c3818d21e91d962aa855115291d866d6855515391d5e19889708d774c241b04281a31242bc140919882d7474c35d9196823300e4068828101f703ec0b581188eab03cc2544203980a275a09fc203027d1d4e74e83708d9b126c36c844f01ca1b32370c703096e12e4ad492d28dbb1bdc38085fa8d9b113ca37844a8d973fb437f8fbe8c7721a431d46938e5a0dec20483d48d17079417595ab077213bc15246898c4218ac6aa46879656187c592468594f2152469446838d46485a33dd59714a5192e06693a48c93481425a920f09a1191e0898c828c8b2a0c2a9854b151118ce24d86d88c5f4adc26b462d81d202d22f9c6f70dde1bf438193cc8bc3550464444098af64daa0e0c7010dee1bf438181c1299610242fd44e58966159427245dd8dee1d722cfc7170e2233ca2cac8010e4634921b5c5b106d50f2615683c8832b183c0ca458f85564d622c6c71b2b4116261f394ce8b071c2c60b45818cae4ad20cfc5bd033d04b62de812c837b1bac0de406781e6019a058c73f0161043e397810e8a3f17d428f42339f6208ca08ec75b023915ce12594108ae319843d6456f8b623d922b6c7412855158e17793ae8a831cbc98e44738e6611ca0dfc179037d14fe0b981d68a1b19643e644fb8e5a434a27cc4b5157d13be07390da89d31cfc6f644df8cc62c1a26ec61b0db9015602a876089270acc7d241cd86120732248d38d251511ce388858c861f0c3c41e4469909e21e2233c5ad1cf91196333956a88c7187caa9446186f60e1426b445f9b8a37642b08dcc81c7038c9214437a73e3afa1f2c04d24f902361a980bf02c63754081808c816b02d460383ed07ca0f7c82040b5816a10dc1fc83f1208d10de8d183ff207902d605a91a48847149c2cc41bd8de61c0437c81bc883f049c0908c82882b0b0c10c441389021b1a1edc663250d0f261c98024878f0bcc28b43c5836a10221e1c5a9281e17e416283b6878319d48469508877b149c26943bb8cd24a1a1dbc47d0d610e4e33493d88707168c7f842f185e2) (q (ReplayFast.packedGroup 6 0xd6070805b004201c439f870b0e9219ac21782030a62049c09484a306d23b247a9887726da23cc395800723a2473c8a7831302ca05dc0df8eff224644dc82e8183006a0d1a217c1530a621cfc3858749096a135c86483bd82c6578a0a9c4d309b212e425b81630f9901c607084a30e7e008402d870b0e920da40b283bd024e01c437a872d0e563e2429882031d92001c8e8910f1ea621dc8e78153062742d421789c482a706fc77f829b226e41740a9914e80e3016c1de812104fa0384251802106261bfc25a84b70996133410185171b8605940ce92fd113601c423c875b0bf2081e003820680e31d7447486a9000e46cc8e890b500e2476228bc76300b50c4e02d83bd0626038447a890100b604846e18021033a239c483857b0a2d241e28384091135240639f853111e523d602d83bd0ec71cfc010870b0e9206fc47a43bd81c2016c3b183bc91eb0a641b843bd81c2016c1de88d989ae241c26c43bd877a05fc95b8162877b0c4c39f805b0e16024c1de431380b6038409483130ec71bd439680748627016c094873f062605fc0b1935b11b24f1a189c05b02521cfc385874905360c92070c02100b6038418986f50752048409381a112021d6496143a98e7e391426b9327264a4b0c05f80c107510c4e47a873f0e161d2433581a10ec60484093831302c6132c0be931b0b410c4e125873f06b603e438283130496243c2bc875b26dd243e0d092c312034c6c6e148f58e7e1c2c3a4866b02524cc43b1c73f06b623d43ae86a50ec523d62bc83a891db098c24640e180b6008439f870b0e9254f414c8bae804326b402d870b004203841e4890111ea23b2480c0212272016a070c0e11201241e25a8530920b0e840164903882e1d52480c02100b644e4a244021935a008447cc96d11eb0cb44c348f38e16134c2688127077b521c1d940e180b6149c91240218042016c385873f02521d241de8e9728fa03844e6854d13890ef60948527077a1ef426c84b700a20ecc224947d02fd1f363e683b28043512402d812900420c849ad8e9691db30e42a68c3091d709547c98250808b095412880451f2523860948c7880430084a2443a98e161d241d4885f11bf38ec0bd48db97da51323b1c8c910be1d8c06443a989a6135c2c9818102f61124025948f02c5008602d83a90e7e1c2c3a4812906be02fc0108c7909a6135c2c98ef903010086094870b064a0c8477b802091b304a438591ef03da0774b0586468753016c09483210dee3c9a070c12909ae53c41d488890641016e02d835901c1235611b832291a718843038b3c91a305740eb818926151d9627d889a81c303844e340a181ca0282349c7651b4d006600c86928c8f0064323418d803206323d8c0190f610f9600c83e48dc30064370441f8032107a318c0190c61233600c933691970064ac441558032055206ec01901b9041e00c81069193006496d48c78032320a462c0191c6d088600c82208273006409c48c180324bca45ec01926ad22e600c92389083006442048b58032540a16fc01905bd22c600c8fe8915f0064960468180321a02451c01921851eae00c87aa913f006478a489b803239d234dc0190d35225600c8ce6912700645fc488d8032564a445c0191201222600c8bcc910f006458240c580320312441c0191205220600c958e90ff0064ad444e9803213a243ec0191bcd21e600c92e490ef0064aa5486d80325222432c01926c1218e00c94bc90c30064923485f80324b5242ac0192445212600c8f40908f00647b5484580323e62421c01924dd20fe00c91f6906300648fc40c980320322016c019005920be00c91e2904700648f245b98cc61242111d441029604b2070c0e10446016c2dc87071052208a3c6c0970545099e6fe8db304ce1e346f0482987260ab40cf48238a8a15446d448138a9e36e2408c5530aa22a4a407c70d0295202e2a9854b1535201e12f81fc8ff7440c8d691b1234a44ac60c47f98cd2492a3eec33716651f6e2a88db08f9736ec2a88dac8f7300649ef92c3092a39d23c6c48923591e16330924a8f07006439f86610e921b9c24d94e5258649bc3ad86d48eff25b43a9c331130d07ee0fd8c988e4b1cfc3ec471d8e7e206202dd3b700b51afe39f85ed8e0e47ba070c54501c1016e075805b1b6e37042f686b99a1630ca2f6c73f1a5a37046dd93e7177632d439f85ed103e36f22f6c3070b4a097c0fe83490a8619b43fc8db91de6163c2598db480b7433c075805b0032151465c8337166e152c2a98dcd15322ebc17982e11cea03142bc92c280b7088c6e0805b1a9d088e2a28dd7044635422dfc66901320a8a2dcc5451b9d163e183871710dd145e00c8e751e2a145a2c5c1e305ce0c9412c92fd06e1157e00c93d504c619b4163952725b50dae85d856f0a0a0daa247c6f5192a1e347d3448d803239d4179875288b716c434f865481d703ac6d485451b4d0e7e2aa85491b5103ae2a380ea873b1c244b242d38cb24f62133cdc10e3a37aa125c0190b71089600c890484470cd465c41fb8662306a0eac69f27a906b63328452822f05cc0d240ef87421342057c35302bd022e0da81fa81071f2c2c740718076116c045843501a61e0c3c2880b106201c41ee839d0a961232038c01901161e14418877f100e1e0c40587b905a6034c21a845b090200ec1c780832386) (ReplayFast.packedGroup 6 0x248c26946878d121a1a506cd4f0c3e35ba4f6c9b90c3e26b24d5c9a10c3e26aa4e5c3b31f69266e36b876704a5249e1f284d6923f16142ce490f91ba4b82483c5fb0bfa16cc7af49018c3e304247aca2b0c3e2762479c1230059237e2a985451581236629786a288f711ec42048679b324cbc6cf47838f06327c19b8b248f070cd419f8b0881d71e0c075481fa6120c2492981d903ce39e43868743020e207c46282210b62048c408481f820e3152075c0eb0efd130ea5f8331098513f6619854b1871104e38886a3175e14241648737073f2f2c44b85590ee2104c96140eb93aa0b6464d81c7139e219c38880eb09fa274a075c2d90e8603ac48f881f073d03ae16c870d055a03aa466c4bb118921de0d1881385e60dc2144c289111d2046184925303ce4974984880b820604ba3fdc82f01dd0dae1cf836b15311a4e408869281d74c2409480ea83f707ec65f47cd8dc2134a16cc0fd0f9a0b622eec5dd15451f3607e87cd1bc2150c6eb47cd80be003412d4287850e154c40947c985ea4c1c36b866118050a1e4058a9481fb03f41434799923e154c4e3468d8d1a4c1a3c0d2a7034d18ce530855319691866330849b15690ea63308632857b12d415e42f18a423ed215ed3ab0a420bc20d5c49b0b4103f6006805f04b60af44c389cd0356261c19880fd00be0af4385814b001a276438889cf085e25b44e9812919224b841928321071e06741b38b1f03ce1bdc3808e93058609043e442bd801a017c12d96271399096e5c58bae8357142476292f702520ea20bfc45f0aba15946e3415382521fea0a4c09902f903f64eb877f050e273c30c89870f0204a44d087cd0292142426984d902a603f437d844925d905264ea87170252003439b88910fee219ca8b92951796538c1a591e10cda14e40a4825b02fe05ec0d0879908be374c2d892f7057a193c32d81aa90cf00344ec47cd930e1e044d08129001a1f3428487fb91c2134a3e6c7170e6e22443fb834b066a356c5e585391aa10af62d88775217a197490b82bd1af91e0e4e786198c3227523c0c9c70a8a272a351c1a1119a4372350c741103d19062a28cb88bbb154c6e0458f8e824b8a28bc6a10d460322006d3b70019090e12193d6888f23e44d6420785f249da0a7c5551b6500364eb805f06b2003202dc15d03ae18ba006c14f088e0594006805b0e7e0de41034447801a053c02d844707521cfc65d83790bb9111e0a7851683f70cc461e414f9342273c0fd814e87530cc44b6414f80b61c2c00693b30e7e3e2c0a589cb0e16464465b83a90b1e053c2a48a96829f0c1c2598641029e274c2d2825f088d19065498aa1081a169412f86408b1f151c65943a98a8e2ee20fdc05b0e16003402f91912766273c3c183a9029607ec3a98c35171a30c461b897d181212cc9d385a50b1e21aa1d4c73f0fb21c2c7c581a10252237c1d4476380a220ba372c8d124b90f6e39f83da8bbb15346594517801a016c21e891e891f18546f24447a9ae1b9221ec70b0e7e04a440787d90e92009433081530a6212d426b92b7077910be4c38337127510ae42588672c510e2625a88c485b30b645514287850e247a1b5c54715250c4e1898a9b0a862a621a3ca9d0a9e376a189c54f13990036143800c85b315246eb42878a92272a006c00d123d044e08981110059081e10385550a9e36aa121ce2506bd081e54d854d1525069626b87ff097212dc0f681dd0059008606081a4801b00841ac800c83ab15ec06441ab834206740df8531264a515a07ec4d30972034a006d3b70019038649d896d014b0cbc4c3407184961952011c0230063414421684351fc1003639f802100b61c2c3a4800d0cb601c409080e1048600c425a84cb099a080c6e186f502ca067497e80a50712352c22640a58eba226c31886a9040d00c602d8021001a01c41218031011305f409081628063090c02d8021001a01c409080e1024e1c2c215873f0e9205947e792fd03aa1cb43958f890a62080c7648007165e443c891905d238642d41d0843d183e01f407e80cd006200b48e78089035602920eac05b004200340388287033a0752143c73f00b61c2c010800d00e2049c09487f91e5e090c09080e10e92196c2988203015a0d6c3c08dbf05b1090e02d8021001a01c409080e10e7e1c2c3a487f90f26023c22484471dfe090c37a86ff096a132c101828700420da40b2814711361d6c23c85f9000e44dc8d9905d221e061401b8346850f080c3ae889b0d52001c74089cc84871cfc38587490892023c76481d583aa15ec44d41d58e5a239c48340e18e7e1c2c3a481a11b86023c22392c30af2226a038c73f0e161d2432d807101c2135c03a84490e5a05fc0c0819d02c64d6c38285bb1136060e396857b0485038639f870b0e9201c425c80d308922362069c16302fd01c60d08e4502f6112401ad47d09ad003639f802100b61c2c3a480e100e219ac2178121024e003425a803502c6092c0be9557033a226c2bd86a50bb900d6093873f0e161d240df8ed4801b016c07080710e7e1c2c3a4866b085e128c0b284c10a62080c01a86f50e0612dc24784cd001a0dac00383d723a2470c8d991cf216a10b41ba80d3050d003602d82030a62049c090873f0e161d2433584a302ee06fc04f80c1028a08e42be81d50ff6001c8e8910f2386473c891800d23b1)))) (q (q (ReplayFast.packedGroup 6 0x1ccc02f40fb8c8213bc07d867b0c4e1cd42e781e9167207a439988930d464a8c2a0852e8b9f1cd4277864101f656dc44c866524be173c61147358c8219ec31384ef01f61cd40f4893a8e6b190407d88990cca1a4a33dc0d10c82330c27780fb0cf607a419b8b408cf7034432080fb113219943ed464189de034407d862b0c4a190433d864101f6034431288990cca154466883351ac919ee0f48b2d066a2c52320c67b09de189431580d101f6190439a81e90a8a2db239ad5b71132199492f85cf8b9e007c0d08baf19364cfc6e146418c4a18ac27780d101f62d543208b2a8cf70344312867a8d7312f441f467b8aa61514563464183d21e7230cd5fd1b25173e3d08eb500963912277c4ef0b9e151461b45cf86621902277c0d10c4a23c4198854519f906ce2a98a7281a303ecad681b301a21cccab781e90f0618ac59340d181f656b427781e903661ccc45882fb0aa6034227ac0c71af513be0d9873301f622c417d855309de0cc419a8a5489df19ec52f42878da61ba427a41b381f656b430c8ac3036632d435c81e90fb906ce30c80fb03660bd439988b105f60a1c1d48692836703ec32f95ad036607841098e0b09de173a27ac6d1290a17f20d9c0fb0cbe56b4705805103ea06cc38484f52a4a2ee227ac4f501f656b4705805103ea06cc39988b105f616a45e88a3b066e232a30ccac301f6197c38493d901f6382c45895ad0c56186439a82f503d21ccc17d8ab30752572419895be8e6b33d456d8b5d15ce2c6c12f8b691c45186656180fb0e6622c417d861905ea1cd41d48aa69197154cacf46198c5613bc07d95ad1c16197c27a81e10426173e5dc86f125d9084e37488fb042513d607d865f11621ccc17d8e0b2b5a13d427780510b521c2494981f50c32173c0d986cd14720ea45f986971ed21d22277cac301f6197c38493d901f656b4705873311620bec46581e905ea0ee42778ab30e5e56b470580510e120ea41d88541290e092411948cb81f616a43978a932b5a382c028873311620bec39a88cb07624a8c2a048cb8cbe0e8c4654a3b8cbe4a4c2e788cb88521b3239ac0fb11621ccc17d8ab28c330cc4a3144f58aa628ea07dc0fb001a178427a80fb001a1cac248869527ae16e4330890705861cd430c822b1116009430f8aaa8e6b1244330800d0c3e18ac522461985ea1b5c42a92e081f71ccc07d80eb0bc3187c60040fb8e6a03ea19dd4fb1b3d073619a89b881f707342f08ac30e660cec07d8bfc867723d4655833b17fe304a2f0c1cd0bc22fecaea45e1958607362f089ed0c3209fc97082f513560d9c0e688108c3332c42f0c61f0e6603f40968bed0e66187c07e874310321a4a27ac619001a187c31284f50a36147472c853b1c9513d630c800d0c4a187c51385e10e1a1864006861f0e7e1cbc39984fb09221a549eb853b0cc213d41d787cf0a662f6434388cb0dae2e5c07680bf18b20d7c18482f704ad2f6642186d718064b8413f4687866a1a1a3e7cbd919b5178630c87cf001a187c2f047cf8c32124429d87ce8c3318644e786190c4a2fe45134c0d9dfe096230cc7330c3e186402f8c078e662b0c0754bf98c322fe45fd8733158603ee07d8bff8e1a078c73c946d0382494a5fdc7330c3e03ac07e8ac31cf21e0a5fcc61917f22fec6084bfd866230a25fdc733158603ac2f0c6250bc12fe630c87330c3e03ac561944891eb2c4c3158cbc8c3323d45fc827f17fe207c30c49ed93260cd44f64619980e18645dbc2f5141b0d9c4d5c0bf0422214230ccc07132628345db8bfd17f626aca2a83350fee154430c8d62980f1ccc07e8c018c4a289a5ffc7330c3e207c07e4a0d866a28325fec3351b312fee19a854b1b192fe66588bed8c3e1dfa5eec51b13dd2f662a28cf684ff09fc217861f128d2f4634b83d10bf92f3ea4d89d4979b030417f4bc7ac5e2f3a5c3cb8701912efe15d8256977b0e8ca514bbb820a04ba024c049009a06025dcc5a9281e0dec6ef4b01977218ac5804bb9aa5a2be25c3c8cb09420ee25bdc3a729452de62bb859c96e71c24332924a96bf2d7c3068ecc967b07a459e4b618972076a581c2ff16052d7e647861318812d6e1738bae96ab2d54728854d1c192d562a58e2a83b707ac0ed802c908b166c42285a0968f50c449d4a41968e15545204a3f8aa228fa59ec5d102362cce2d685af11e52cae5ba854b16bd249e57a8e5c8bab00842ce401b80360eb42ea86f99cd61c242e686ff0df21bcc4934b178d26184c7044a9585ea4ec454a83b89603184c5804b07a16644840b491348b9f197ca178f870b9d2c16ab982a08bab17542e783ad05bd2bb676f93fb0ba92bae57586150c562742575c93b0c26252256dd2070f160ee2561d2c9158343fc318813c957f2e247114a999472198454c86cc84471d0c11149e39252278c0428962957b1d0c40c4aad8aa22ab255acd970c263552550ca390cc2126c79986cc953b0cec6ab4a9b8c3e537a54cc66d27b92a5e015801f03f1234e00d809e891f12d4283446388c6234c231848f16752a56318837095271a5c1e885f8951f20bc3824a89908623ec0644a83a1de25e253ad25d004a479a530c6d71a8a0544529c7470db1292e28a894091e704ac4794a45969a15445ad44f58dfe13d42fc4a3d8a8a152c69b4a398cc2562a4e5c123118d248e27c89ca8d13) (q (ReplayFast.packedGroup 6 0x9be13786d68c2b185419a80d08b9f173c540486b91e64c22372cc9b06121b9240ad24918dd201e17a825904ae0b0ca3847dd805600a400f81f910291ec63b7813506411d863b08ccb0aa233623d2c67d03ce076432247618a9a152c66347358976311237cc10702011a2e381830d188919f69298325024a2222339c6e90bf919164448061064118f619a862b936e152c4d845cf866a07ee0fd854f0b9d1856ab885532afd183630683350c27262c2a989188c1b1ccc3ca85531361150652f8553194513f63228335119633642a78a6488cb4f6c4c4443ba4a60c840c4950a868f0c2c46a42cbab9e208a0fdca630a9a29aa068c0d1198e155453240d18aa61544531401b9482154c51f40198032006c0688733179d034600d80190c4a184c516401b80321ccc00d834701a20bec23182cb1abe274430388b081a30d1c39980d1003600640fd802511e90ea61838806868f03441a39323003610ba1a3c01b00320d1c1d486070ec10ea654f85551b5d0d1e068801b003207ec0068aa113a2181c1a3401b803203440fd873300360bec1d480d1003207ec00d86130c3e118c6878e310a9a2a6c6af88f08753034400c81fb0036184c30f87330cc20bec2318d0f11e24b8417a930708764bb20fdc085105a118a042d46d03c60bac940401b875207ec309862b01a20064232865f1cd6006c0518889010913be38a871719d5021694892ed15de290c5a78aed010a2bca232c6130c3e0064511445391e60c8a1d4c1fb01a20ea433083a70ce656ac09186f8875307ec309861f0032343c2a088b083f7184c00c81fb162e2ab455b41fb9566198406880190fea2a8209ec3351375034600c87b101a218345af40d1803207ec3d88c3d0c0e30ec39982fb03f61ec400c8c3d0c0e30ec0688a5709de153c09e8c38859732f43038cbe83f70cc43d882cb03f6185458487b10e690b2e0fd86070f621e920fdc7b103f504f632f849b074e0ea422982cf2b55034600c84fd01a2228c5af40d189fa0b2c00c80d108ca04f43998c3d0c0e0bec61d44658cc6006439982fb001a03f423193d905d6294c369849918dd04f639982fb00321ccc07e846305d604f454e8607116232f2068c0d109fa0b2c00c8b01187a181c61d86630d1507ee00c81fa83cb2c1414f40d1859613f400c81fb01a2181c17581e50f4904f633190ff027a0d645e18471175219f49e141e583ca4a0423242cb8596006431e8b0116be30f43038c3b0e6b1ccc54a94488c7b0b2c45180190c7a0b2c0fd860706624ae465e42cb80320b2c5808b5f0c26305430f8c87066a2a5461542cb8c26189400c82cb0c26187c31e801906624ae4687463d89fa1ccc07e873500321f744be8b5f187a30cc5c68c091836097c2d383350cbe1c841838c21260e19b431e886b2b4e21ba3eec4fd11461f7427e873311eb0bec07e48a3803218361988cbf0c1a330a3eec4fd066218ca27ec7dd0c2613f439a801916be315c60a833518560bd41d4855118951f763ee8331114523c630f801911630cd455a48a38c26189430f80190e66343c68d82fb8e12197c92582fa8fbb006419886130fb733742a98a6e89fb1ec427e87530f63184c00c897b0c2600643d6c33113291cd600c8aea81a32c041988b090c2a32fa00cc73501a20064399805f1fea301a3cec0c707a509fe0f0882e81a3034400c873304fe03ac3ce87348f4304a470987bd09a612e441f479d8bc210ba277cc310aaa295a13fc0d104fe382c1d695ad0e6a078432f8e6b0cf509fe00c84ef00321ccc07e873504fe1e0e18492e124a64c243bfc53f24b91cd600c877e8d33266419a89be8d2f1a5c5578547158d1a5e2aa85491c3d13d630f8d9a838b083c0e291f509ea09da343ce6f0b3910f62d48b7a81f7147450e4019803203ec068862b087a2d1c2f0cb3d26064a44250c3a5061623ca21ec62500320e6e4cc833112fd03ee2f08019803210f40078ff501f60e6a1c4c70b071110f600c843d01f62ffc30f868711e910f607d89008427469ca1a903d07e6411a07dcac3003318ac06880fb2b5a10f400c821303d20a1e49c8335126d084e1cd865f1c1656b410982870d2e1a645c342139c160eb432f8e6b116216a439784b50f620d8200cc0d1087a03ec31580190cbe39acad68e0b03d20784976821311e61bc49d58bb8803356b4068870b0cbe4f6467a88b11c161ccc17d8019050e1a5c0fa82f50772128454446278aaa152466441f5926e0cc449a40198e16197c9ec8e0b075a39acad688b10b521cbc9d581f5003204d434c86fd28fd10f607d80d11c160eb432f8e6b2b5a1cd45ea862701f6034470583ad0cbe39acad6843d0e6b078433dc8890c8323cc190443d8e6622c417d843c8c4f03ec0688e0b075a197c73585a92b5a22c431586270e8630fc2c182870d2e2234440884301e20ee2313c5a916f6197c49b82f5254e2ea20fad5ad0cbe16a49d888350f5a07d22e7c555199510f61988a5c81f703ec30f89ec81f7173c07d8d5f04fd03ee2e780d101f61ccc012843d176e187c31589468b9f03ec2e7827f05ea4b840d189ab01921a5c24c86d68b9f09fc17a92e124921f2442089ab11461a54074836704b2095c1848a7514c11506330837904fe0bd49709307087710ec36c40fb8c3e32c2068c0fb138e03ec068862513e903ee32080fb09df) (ReplayFast.packedGroup 6 0x5720e4c30900321ccc284830f0a2a281c4ff8a010b4a19c497489dd14de494c19084d10d1207640918904802f1ccc07580190a6e005c29781c90b26006429b94e3132e006429b94e30b3e1cdc4488833109a19dc714839723e217040e386df2782131a0e4c0190a6e0cec3518a7d0aae28aa00bc0190b3e14dc39b88910fee005c0e4841329c60d341a58cfa869b29ec2a48d3a869700641a58bcb0a72283a0e4c01929c603fe5558996802f167c29b8a3100321cdc44b8771112221a43fb848314563a4c5ed85a5071e0e541cc8391038e32449298303110a03fc00b8a510a922faa00bc1c9002d03fe53f85491a7d005e959825f25520d3429e840f01fe242c00b45378a2a281c4d2898d12ba27fc500830704be19c42d281fc884b157439980eb041a301429884250a6e0064a718df68a6f006429b8557188e3b1a2abc59f0e6e2244426958713f114de72d854b1d79109653784d3025214da106c20d0e6603ac2ae862d103e1092258c4b119ca345c2a9812d14ed12c60e6812d1261109621284b10aae00642c9c41329c6164c2a9892a8b272ae42a48e428aaf155c67285451a01155e00c87170e6e224442687f710d2164c2ab95871a6a2f5c183825f25520d3429e8e488b27396c2a28ea08963006419d93cb112221342588993132e561c4c544b180320cec9e588910cee12c42c9467780324f2c44791e90e220cd4433433b8676267400c87170e6e224425883351b4512c63fb884d2b0e2a72212c51b084a2f74258898b134627e412f87170ced18b63978521096a4eac27c84d1024604041e7862c8e6b1c3412088c48c5b0904112420d8e5e1ccc10685330e6a2acc106c81f096a08340948c910f4a0c84a78935b2bc508362ae873301d6083429bc019159a538c56585430a922b52106c4b50e5e1c3400c85090a3a3f9c97b86891322258450d8a1714420e3c09181010ce24c7c1068d95079e14dc12f887d134d157e18485830b6616d4435455d8aba23b4529873f0e6614c431692ed0cd6157c54a462d94a615740a3873311da14c40068ab500321c5c39b88910fee0d6405688ed0e7e4bb4335855f151243e41948349147a268a2afc9cb14de03bc55d455d94a61574542826306121cac1ae80c90e7e1c3411c800d0e66492c33580c50c5a157c53c812910be023c0c0462d8a5e087c31685a08abf00640068a530aba2a143e687170e6e225c3b88a8b0abe054a545c335136a152448e4a85804a2ada355c70329e22aea342c7a5074232422aeca53001a1f342ae8685131e15144c5468580321c5c39b8891153e15144d38a0f163a2a845f04593866a283c2a28d728abb294c2ae870d0d0a29e409486e102a6492c26b866b0892110c0c085930d5529e64c78549123129b6536854919ed1a16529855d003200343e687170e6e225c3b886850abe2a3438b873711220cd454585a5136a15245428a7909660a422afc70d02521b842af924b09ae164c335844903011a1600c81530d0a2a3619a8a8d0a923612342c7170e6e224419a8a8b0b4a3a4c1c784d1095a0a443424a8b951615246c047cd8a2a263419a89b28abb00343998ab50a621f342ae4a9b99b6152c681455d80322a545e387170e6e224442687f70aba37dcac3945515351f3655b81290f99294e56388ed0306226c1798371033a2acc563818311360bcc1b880e914a52b5e479887f0649294e4e5830d096a1cac12c887f079e294c0874ac78e561cfc5638ad715b6087c13183090e560d742bb873f0e1a492c33580c50b3a21849f7421f86121c347bc821f03ce4c2a56dc02515652b5e5638ef50e561ccc29984fd0e6b1e9401483cf0e692b461e7868a958f12d43868ac70252135c3d2873f07425812563d3b3156d2aee18588f30222222255bca65150d2ad628e86c4955f462c78e9176955b04648ce411d8e5617e41ad811d0d5203240ce8a5495570cd44de4aa7866a2dc2550c7f728a92a7e00c87170e6e22443fb8a9dab4a268ca2a8e2895370cd46934a89978e2a24a77825f14792a26544825f1a5e150c6984a95aa0e152c6314a93ac3a392a544ce1d1c9d29f6732855315c124c64fc8553126129d633895d8948f2e7c2a98a4694e71b048e686392311272e395873f14de1c3492983210e0a079c4e54a6f8e0612e425b822494cb0cd448c854f1321297638a871713191ea6173825882d71ea40b5474f83421d3c7224a578f7e0c8214fc669053d2956395875d06e21aa4179889a94a704745f746f98d16494c19081e70df1237e46f89ee949b07841a34a4598fa152c62b48c99cc22f4ca2a8d3283b7076c2e8427f8252209426b81f304fd1aae13193d50d56232204fc1a1175e1e9417382f30052007c335809f25da4a3c0be4a4194822662099c1030265290e0248295852a4cf2520c337129928fe0a28f890972134a51dc54914210a7e38681e305ce39e475d81c1053d28b65398add149a515453e4a0388de11c49ea450f8a1e280a28cd50f0a32262a4f6cccd0aaa29b24c4ce330aaa2b5a480c46f08e24ee247dc8fb1576153c72848fb8a96154c56848f5a59e3bca478c6711da5235623886b091971c0c37b93f70db91e9e3d382528f7f1bbc3df48b1a9e6095a437c4fb10dd228e70c8e070a8e38fa437c765033a22022aec33518923632277c71309dd02ee05d855d1cf5))) (q (ReplayFast.packedGroup 6 0x4b465e453799de33ac4008ba08a3f344c5d388011a1d0c0e34c8ebb131a265418184af286d146606888690aa61f6c2a585a7153229aa287c335052112ce32f921085233a6c03980190e6e22444268e9b00322f5400782911946329465684af0b4e22141819253038e07a499a8caa8523213409e85a7136226cc2578291133e326c0e381e9266a07321a5c62714c6151c53443278dc22032039c34b09de006439b8891109a1ccc193805f17aa4ac4648827f0966071c1c78073039912ce193834b09de006439b889710ba224442686e1025209fc26b838f165e236c2598997279e33a425c83bf17020de4666854719ed12ce68793cf1a3109fe0f4827e864f0d2c53c873300be13bc00c8737111e225c42e8335027a26f44d985a7077e17a4193876d096626d227dc7330f2913962a48974898f3efc599945c8973344c6878d1106da33a2258c4090bd512463818aba840f198410340eb8e6603aa07ec73301f9118e23187c489071c542ca44578e3613920e0c6ef03810f0638c83c084d703541354433810221e213fc88704fd10263968408810316b45de407d80fa02021a7c34f0f6d109625b94f08827548c731440f88ae20aa03dc07b0f0d082e06b820a878318741e043d1a59a5332159c2b308650db638f836c8787224c33e434b801e2f5204fc1292606016c6af809e85d316a40f495f526060a8e0278f96838b3e24757814480d71dd40958e7905ce01aca6581c4853f26c428d89ac802f078c958400f802e078c64d800e812f19a40f187751d760c2c16d8f97012e0a9414f82a285b716fc3f0829f85b609ea131d3730e6d01ae75d81e3049e3bfc91493bb017e17ca007c01703c61c34007877524a60b9c14f81c1277606fc1b8400f80d6005c0f1870d001e1dd475d81c104c616fc00f8f9684c719a438681c10f1a2222007c017001e1ccc07e806b0e1a006475d86f70382071417482db0696098c34583d101910d2e1d78733061e14bc8d988a305d70e5c1ca89da84c71ccc77a853280d7005c2c5801703c6098c386806b0cd2310c75d42638cc60bac3d38eff054901ae00b81e304c62094035800f0e6603f43868ebb0e0607040e282c909a214241a585210b9d0d2e00c834b066a0cec4df869d1555098e00b81e3001e3d4c131946d05d6532c71c899a84c7005c0078f5300d61ccc07e81e3278e1c343ba8ebb008a2b5c26786f70e0207041bd81c5237e18d42b9847110e501ae00b800f0e6603f40f1870d00321cac2dc806b0eea3aec0958703038223ac0e282e90ae6134413184a30a62162428f84eb0eb9098e1318f2085131cac39f828880d7005c007872b0e7e1ccc07e870d00d60704007873f0e5601ac7a985b903c64f1c3ba804515ae133c1bd86350d5207141748573094e21ca0e2c1e3181a4eea035c70d00d6582a08ec6a91135005e00b81e91936047400b81e9113219943a295ad0b5257d4386840f26064a4496c8105009e07141208045074a54641e182111f2e23549618e02881f047400b81e911321994ad685a92bea4b64192804f008a103c1088eb506f6546457a8b02881f005c0f485a92bea4f1c1d283ad038b22240e2802c823b005c0f488990e8a56b42d495f50e1a1cac207930325220414027888904820e9408e812e881f005c0f485a92bea326c022821106bd0c6e38184b9096e21fc191405b8dc253c43d24017802e016c17a92e104861e0c5db40e9a492069c07480f114c2095a121c69527ae0d6c42a86d681f74b8417a89ab06ce1a549d984fb0f91016e02d801701f6222c18d40fb802e016c12180fb06c10e661cb8cc6869b14544d9434b93da189c5338a7114c60e5474c433b952215546b342438a760d8202dc05b04860094306424380b6005c27e833b04860d8219dc0190e660cec299834b079e1e921a5c72f15ee09e4544918a867718f428c431b86ca0b8c4d5405b80b61ccc03a8ab680b7016c3a1855e80b7005c02d8360841b16d432040fba7ae1cac34a822b120d016e25a872f0e1a1cfc07d8309004a4e541bc805a81f71a54115835f0bfa124405f8cf10cc23d6200bc01700321ccc18d8c2701f60834287873711221fdc34c833b102223641cc433b8696152c2a9833b11b228b2106c0fb002e0c6c61380190e660d3440f840f01d6083439b88910fee0d2c2a9825b1459103e39788fb0f4a00ac1e785330df10e6601288fa8697232467040fb869603ea1c8c1d724b903ee07d80170636309c00c83910e6e22443fb8399025228ec516439994de0c8419286fd061a4bb41cc887e81f729bc00b831b184e0064399881f01d618b407d873711221fdc19d854d0a9e28b40948c9125621e941c781c729e2064471943918e661df407e434d802e1a6219dcbf11d863424a2a8d4086370c6c47680171422150c50e431b802e0cec18d854506990cee5638017081e0e4418493090676326a207c70d02521e94470924b073353c43354391a7c600641c88737069a22442a487f714590e463be800c869b21ec6c34289918e2a3a03ac12911c201d2106c51b13e907262d995f6802f083439980eb0aba00642128017061207241a682890826494c190881106770cec92e42898032167c39b83910512265a1c8c59f155600641448736869b1ccc07581c9069614bc25886a310210d2e184925306424974094833b8246) (q (ReplayFast.packedGroup 6 0xfec85246199fb23f747718fda8c27414c818863920c518367fc900f1dc6401a000d09d0c963e1400045eb9bfa00346f5866b1c02113438d86710c764b122f4d44b288517862cc887308f23dc2165c6ff0dea0b2a2e7c0f31f8d170633593f1089916fe8e591b90c72461a2ddc5bb0c363a0c74f85651db916ee7458eb10aca3bb2255cb1f245204ac1924483940a28dc2418671095516e63c98813013516d6267805b8742016a288ca1f0a2228122cac4a30b2729bc26884d30742048c2bbc491044915ce5fb8edf064905ae0b591db233a1af48e8455d818e15722afc72701962bd40d392be8abb0304924931289671ba4754925327d60c92065c70d01950e46035830919360e4498440cb86124c2410684b28173032c05c420d8e0216cc106440d96a610345b745578c1e2dfa2a0c4af0e46150446f45558aa6151449245418b4a0e5c5e08553060e246a29ecdf11bfd14ee2a98545159114e650185378eaa54541b840b99cfe3b2c2b280b8819723fc06580b88a3f11e42be451ba4a60c8402692268a334c2464d830903ae1b9414983548a1f37e477487a30c52183c2878b8305d23b82287c6290bc22e0a27cc029025d1396924951489834d1c1c644b389961c12234d41903de0a8e151832488cf37bc6fd41978e721bdc0cb843a885b25bc2a3897487b70f6c52d854514b10f6e2a9854918a10c4624d83112b190eb6216843521590d368768a2086972d8cae4433b8f26026c24e85a086070c0c6ae854d1ad90c0e2a585511ac10a7e549961d0fc508265c7854b1725054e0eb835481ff020441f843280b71244190401781fe005c02d81531316146c4c3415380b6005c2848a7902a62f5202dc33500b60a7c00b405b866a0c0c104891d17aa016c0f484c70aaa26ba181c209002e14243d08bd485b714544ee854713f5082619a820884ff139448b4209803226e4104827f05e24ecc1c789c3279e212c19b833123d224e44b5800f2ac226ea104c209002d0a46120868a84ff005c1a689ac83670e941d681b2841326dc28e89ac812f1aac1904017802e025c4278984812f005c04b41b39112494a090c5331889042664883a50785034603c8eff17ee5852054ca4d0612326c984925903e6202a04bc73308d2016a042c12702420b7a039d41d112a00ba02dc3371271005e0428997010a01cc00c801700b60824068810917aa003c0f4827f012e225c05487710366291a13fc291098e15020d9c7db131620040d940d180e6005c02d8209021209fc0428bd503d23a2437f86f301a214849d584f90202048c233429194be1554650427f8cbe1b3451c80811f5d08260428bd500e6042402d80170c260bc427c83a511123aea084c08517aa003c02d801700e6006404b8891109a1834178838f279e29b2054c521014e0d2a02dc085002e299402d4097a7a6265202dcca90a9e297a00bc08500e600645ea800f002e4de402d8097021207a4148895f112e223c3b891e913164de4054813d0a8a33f416d95d8827b2e7c2a28ba28213021402d809700e62f5400b9379001e00644c58545027a042439b413d84fe04f400c8891112e223c42688690ee247a428f93a9038e0a441ed84b329c62eac1048d1c827b2e6c6578cad027a325a13fd3790675025e02d807317aa005c9bc800f010a00640f1829112be223c8f48e7904fe154404b830287b7346cab08d2286073344667881d19a509fe6708cdd103a3392054d3790606328a02dc08500e62f5400b805b26f2262c2a8854519921c741b0405b80e62f5400b805b26f20214054833a80b71c34a52872506c1005e0428a95010a2f54007801904fe0c9c1c7805b01d6005c1ed928313290f6e4488897109a1dc49e7851f1955016e00c808517aa003c1ed802502524ac43d2805b03ce00a425cc1631c790f6e193838f04fe0f6c4c992511d2512ce5cc8a7519390cee09687ce85b733f43378cf8810b021455541cd8b76555a054c1e91d1216b432f9211157a3ad4985408589660cd403980a9010a2f540f484c7003207344df82db29c60cea259c1cd0c190b6e9d98a86839b0cd40e642918e5a0b6a0e6c0190e2e02a439b888f23d22244042807317aa003c0f4827f039a0a441818d792ac235c2181c5451b0655846c542918e5a0a4416dc57719363c9a148c869004a0a4416d854b176a363c1048d2a85b7152c30c4291976635d46b882091a4d073613f81e90cce4c5c1e183a316e102a6042865f1c822f52042c1cd00321c5c054873711220214426958701d504f612f876a815302a416d808481530734042829117aa003c0548717025a0cd409e8957133e270c12f880881531c7419a80a885230cd4042829105b71304306429197aa02140f18ebb19360c2c16d80a98aa226ba042cc8517aa0cd438b80730032073404284fb159e02a4178408581520c9a039c073132e2aac039c07300321ccc148852f0a1e2f5400784ef0e6e225c42e87710972021418185370a761a641b6899486070064277873711221ccc2598b2f23860bec319851919aa0efc66e408597aa003c2878073010a0c0c4c544b980322f5400784ef0e6e223c41c889710ba2244426850f00e61ccc29784b9010a14e44c5958719d2343c257855124fe33342ac958d153514e629c8632897313bc07584b9163a262a29dccbf173a2004661453981fa) (ReplayFast.packedGroup 6 0x1dc036836f0db102a618f85db0e7a0c3c5c4806d0e1a108432f86610d9210ec1d787030dee0c243f482d90dba02a2210c31f0bb61cf421045db80da14bc39c92730de21bdc4038d0708750c7e03b8ac100d906ae1e9928d2491059e0d1869a8153101462c4077815201b4964837126120c84167834f0ede1bdc39c852f061e059c497892b1236245400c8076815301b4970870d009a0c741b892c9025e10ec01480a90cbe0c7c2ed873d03560c3c76c8e0b07ae316427045db8a5e0ac493993b7104239ca18fc06d25c24b2418e843b0a560c7c55f44e19276275c19b898688bb44b488c90a91eee4112158c6cf257a1d22157c8e90be24af47dd426b8bfa1b442ce865f08f207e401583d2848b0abc116917322d245e489290f709c209aa03dc245045e403c810901f205a3f747fd901b204a0dd422e85d90562061403d42afa05640c480a8fe5200a1dec15780cf06564bc22d9c5db209d156e30990050ef60cac6764541a05640a4810902d1ff61a642ec8ad885af494c18582d687d30fa41959367221510c621890268a73013491d870507ca16b40fc4445a57a4bb2218d15d07ea45ba1f4c22d1e3a0d043f887790c9642541fa909687630d6c45a42358f8a409a009d03921f6464c8cd909f045a004a0cbc3e90ab5058682e914f18ee08d4754919c80db01b43e940e7aa7e0ed2036c70d032e1ccc00c852f061e01b407381c502c2494c19286fd06531bdc38080411775058610e8369062a09240ec81e3102209e43c340e78ae601b60cb8733061e14bc00c8369062a039c10e800f038a443c0368b2f0c660a8c0f481d903c60ebc1da88110f3200a413c8873025e05848c58787088a43a48919399155a42d2036c733061e14bc82e91b3006e08a44e8806d1392271c4ea87130b4e54743bc84af11221fc44428329068108a68d9905d18b20fd420291d081cf039c11482a285d70ec4251816f86f621ca073c0e702de4eb42e8422981ce065c399830f0a5e2e243d1816f81ce07bc0f981970e660c3c00c852f17120da41148587282e028c85a842f2366417462c83f517e647448e78da108da10c401484a7025e03c4874816f226d08a60cb80e70e660c3c00c852f085e46cc82e8c5907ea474425180811b41039e07381970e6614bc1878b8901d608a41d792ed08861782114c1970e660c3c2978019045203ac82e91b318b20fd48e88da10052007ca0a4229832e1ccc297830f171208a402883af076a4f9ca9f4229832e1ccc18780190a5e41745c4870d23660bac18480eb254631641fa917723a2368423687dd27ce015c10a80f304524672175c1970e6614bc00c830f236641745c480eb18b20fd48e88da10056007c0fc93e705d61502073c1970e660c3c00c852f0eda003429c82a30e660c3c297905d17121c348d98c5907ea474427284051b4211b439585b3003e12a411c8bbb01ce0c243624539801a1c3429c8051075e0ed401587f903f114e682e91b318b20fd48e8853908091db60cb8733061e0064297876d01d60a8c28f47f78052007c09747db9f2e0c9228fcc590a3e23dc8ec476d832e1ccc297830f17121c343ed83090fee01441da8f7906f603ac95187310eda21ca3fbc1970e6614bc00c830f23664174190804d025e03ac0148c590fc70fd46d091d08fb7071c0cb80190e660c3c075859f17b615064c989ef0a8227fa3e2d15d07c64592362c7c502be1b140b3854312491f3e05f81a68f8b208495384a88f870cac88747b7857216448fd93b88f4f03fc25147a38b964bb23cac2130d251e363a480c50cd516fe309876907c616fa3c3d10f22ee0cac55746b18dba52ac08e83cd0d611e0e3088dfc8efb031c15d8d7a8ee723749d046358dea18d4146876a8edb249c2fe476b8b6617f4a88838c8ebb417432590b48e4b07e417e802b037203046ef8d7b0e562bd231ac21317e617c431a86128e4711b43aa4197832e14ee29d89f68b133eec91e823888430c3c63041978b1215cc93993b70e7a1ce437886f724a60c8494e804d2bd204bc014810307ae1c942108837032e0ec4109845e832f505c0cb4421a76e1cf439c86f10dee494caf48321009a04bc081872524e600a41eb929d0de61ab42b9949922ae1c8c0d192ed052e062417e85cb2946031c2104723a76e4afa210c4210426117c31cc6390e451c962cb837129324afa391c613045e1a6231ac21317e618e431a862c8c73091411687c322fa18e48b6471f845a45f237cc5cf0dc3165c1b8455b8dc2409222fcb370a8e2cc20bfc17f08be156c6f146ef852e4bb2370d01f07ba408236fc00d16822d1459a881716751b36410811d27aa11e470d401593aa27444ac801513411af61b7942d257d1aa63788f4e8d3b08b41f4c69d07ea0fa48ac469d8ee6458a29ecdf50a791a66a5a90228d2b056412b45898f324d2c93995e910ee4edc39e87390b161bdc40892530642079c58f812f00520ed41eb82130b2e4afa0ccc3430fde1fc43d787790c96066484583ef210d066606a81988427084c2c4463da0060f7ca32905a8c7718ec3d7863c8d1319ac9764677889a48dc2ce464187ea0f8c883463d85a20d0c3f587970c1a18640678198800318d4000463b8fde0d0a31ac7790fe20d0a319c04f00a20c9208cd037201640bc08c8fee8c5b192c313c62707ea10048544627a15e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c341be81a5063a0a24417820d00d64a8c6be82c70ed5032e000800303ba07b433d837d01960bbc07140cb800607740f6867b06fa20bc26880cb0e8a062a08cd24906e1038e0ee81ed105e135c16e81dd03da2fcc3868123063a0a24a88867280032b0c0b081ed03ba07bc001806b0e1a05ac071866906e24adc1d9882f06f64a8c000811909a60c742fe84e90c620b1c1db85988233133c52b400182c205ac071800300d607b40f7866925460ecc1bd81c7094600046a3819b106e21cc01cc6df167d00060b0816b01c619a4251800300d61d140f681ef25460ecc1bd820d05360a4c2eb827d06d20c5429884cf0e665554984855f0f621d2c006834d018600e400081191fc5030e242848b13c900e601c8227018500e6868909322aa00e488a40e383ba000c386874906e21bf478b832101c60e84479416b82c207b40ee81ef000601ac386816b0e8a0a4c14d818b18fe048c18e819909a21bd42c488228333000c63f83710e8a149c2cb819b0a3214fc386812309960c747c492a305b220dc109894b0b123f1430987690e5642741fa947f22e6447c88682a7104d062e0f681dd0e1a08340d2882f063a134438287270a6105ae0b081dd00061c340b5874906e24f6437d8f1710ea4c3c26881e50b2e112a0b5c16103da077400188af0197000c29883710e4e1f3c924886105423c5c065930e82c307bc001806b05de0a5c939819b15e24bb2045cc050a2101b663c84d480071c3403687410006022c92983290649022e3b980028027223493388410ca9000e036870d0296000c0b0801304b100de2518877094d004e036816103d2079c0ec81e3006e004c350869280fb0cac2494037875e0ed41be865b28ea00a42db86530582062a009c06d02c205ac0f381e300fa004c01b80b480fb2fcc1eb83d9270206f401480c70caa04bc045403782c2076400182d30a5d004e0b58003080a06641b8859700260c3c62c401382c20664036800306e21a8443b84a708d6115406385971a96079c0f180a302d610140e2821d06d20c54399922528e22084984812f03ae03dc03e801306861fac3f887970ef200dc105861908ca0cac7ff83df1ff9082e1fc83ed0c96428a01bc03720420f7c80f403787f2192c8484013846a004c1a187eb0fe21e5c3bc8037208618f48244037806e192c853416b8006058412c816124e601b417481e703b2078c105816b01d61772105c5b1075e0ed41be865b1f5200a4341818b84e604bc984416b831605840f181d903ce49cc187852f05d201b400180b517e6082c12b80b50bea176c0b5949e841716c432d8fa9089a1a0c13985b92611062e0b0806d05d249cc187852f03321a8443b83af094e11b462c814e806f0f8c01b911b2382062c1054199800613941b8400382c201b417382e100060d1c151925319360c9405987011aee3e5c00f80670332086c12a42af8822226c352857927710666939852f061e316416c406797e623a432a400382c20bd40e2821d06d20c540f482cf048e0664297830f0006001c88791770eba0cac9d1400386de058403681990a5e0b8417382f305ea07141b4884503d2087c0338002843f03ac4eb40038a5e091c2b785b1061e0b3c0ec81e703d2071c38683150da221cc5f98003075e10c410f830926120abc0978029020635ec23c88f7160d087e2ed8d770a3e0fa41f99054800716c40f4874100063ea422685f1043e455a033c4a300ce2304001419982c2079c0f4806d24e61ce439e95e90dee1a8419083af025e00a41eb81990b2e1e520ccc16124e6079c39c86f7064204bc01483d703d201b435083af03321e52210c5b320421764816419982c257a439c86f70642079c097810300da0bd493986a100520f5c0f483af0b0e1cf43998247059e071410e8369062a1ddc349863b05a211741f78199191a445a168c3fb05a110466bb88211e864dba1aac0b3112a3d9a169d2730d2901c62538471118201c2168c3e3226644747bb90aa84e3129c14684710bf9064e9c08654819f18dc1098bf307b24e041a1865508aa1fb43f587ef0fe24d043af87970f5e1de4316860d0046186416880cf0822064c0b49008847f128c033947482c315cc036870d029608fc1a38271061e14bc03693e90336058464d82a305b246cc49f8397128d09c6999823f847e01b4184870d26120134097810306aa0b4c13842af855e4e020a7c0eb029e2a8a1ccc399199908fe036823f0cb2530a11fc421061e1b14297819b20ba01dc11f836f23391b464968929125e2464490871723e11b16362837100da143432c85ab22ae3d9c35093188d8b1b140e28421061e066c82e837106d20c548ab86e90f0e08b48bb46c5884214ba34cc21305b1108603687390dee0c84026812f0d42497c2b6850d031101de4898553127d01b6036807708421a64970869ba5fa0c9234cc573084301dc036825d00ee326c036807726660c3c29784208bb746cc8d684012085158e63b8623003228a2210c34709be09e4271933306d20c540e281a90f0e00644a7431f809e2eea0d5c82108f23eca054c563069e494a03bc06d00ee243c76f407780ee0c7c2ed873d00da02a417a81e91022095c16181ab0dae53ac43982d8835703c40d3849911360d9a054c077063e176c39e806d0152108432f843b06120c2c0fc82d9003e06ac43944218152) (ReplayFast.packedGroup 6 0x2bc4976820b0b81020e001801503b231fc095867b03d207cc265831d0002272c041825705c21dac5f985c10889020e0ec8271063a091c10883710a7e51fa00ac1f3000607140118c7f0996149c284800101960c740e383690e1a4a8c11881e1035a09c41308083037a2bc497685c90e0a1cc41ac8015085e2d0a00ac837059200544e9408384262fcc1ec9381018e030417e88371296020c00c85571465020e3b4861307ea020c8868275865645ca130c00104e2000c1188c7f02561c342d485cd0e8a1c14395826104ea17c414e82c72a2109d66be816a84c31c3400082310b5217343a287050e1e084c5f98fc504c200642878639129d09c613a8279017e031c4464261848a252c4a787690c261cdc52083f5112e1dc453942458c72265c19b8a2e8463066c57892ed0cd61134105cbf3042603ac6fc85eb1b9107ce001802318fe149c00080cb063a04ac386859706e21ba4079925b05720bf40f481d90cf607cc0038af10f1907ce011837101e6000415c82fd00060da400789cb04e2083446a84950bf6223416c81f3040728cc30d8a2883e70c5431a8a2e81074274313808300320fec200840d2351020e3b483f5233245cc8c48261010500ee3568213033205840de91cb236a42dc8318459007610d438f93fc837b00643c14161a0b2475c858917504620064308840a81b328145098565146d032e1678f008047000c386802324a6326c19286fd061604ac33d816106f2032c267837b09420b5416c88731f3e03620b0c0030046494c18583250256000433d86fd019612841d086888197008c92987030006134401180ca828b170478040e9a0023ffa011c003028a008c298808b17120de40b081e903ce076497082f50f9e49246018a6f0cf606f41bd86d710e6003426986b5063a03a20dec00302c229bc0118ec882c3051400180230a62022c5c4837900020584711962a82c3051400180230a620004036818b0256382c3c481f9152e06e462e8dde8047051493988070e7a0514939800100061c3439c93b70de21bdc379929d29ee0c8409584cf014650bc3a48a97291605840118371102a1b5a011d27307ae084c39c86f129ee4edc35b8265004501ee109893b042601ec461824482ff084c0b5c9d30c7224ea011c3d7246a109c0bf802308bd058636780d986e24924601402381b240a4011904b20c2178c6d740d9845a459c8af917122d645ec8a8837501b2103a0a2c00302d607cc101808b028a07a42ca800702c241740de8b2f287105160f98003040605ac0008369062a062c02882930116118c0c4948b0f1241748bb822d028a1e1a0c5c06d031604ac10542038e7a07ce0b5800100061c3429881f303d2079c0ec82030e721bd437886f70de60c8433d87490cd60c4c267829b03cb07942e0429b880a10e41c642038a620dc43e792490d5e080c2be95848407000c1c8878083e7000c10181e103e608d410181f303c205ac00180010a6215741ec85370e724edc10986f50de61c3c14d8407053b0e3433d429b833227344e989d9139227442b08e668407000c29880010aba14dc0b5806b0e721bdc190812b03f200ac1eb8213062505ae0b58003001e57046a38593156105ae00195c11a8e022c000816b053a01441498d4706d20c540cd8789291620dc14d408b8116080a14ec16b2b820004001806d0256082c001806d0256351c1b4831503361e24a4580e3106e069c14dc1c50f0d05ae0008003041a05ac02881c10527078411ac3a50cf507060fc878900561df4392416b8006000416795c11a8e01b4095816b0b9e0704105c1e1105e49820e0c19b03f21e24071821300561e74392416b89a21bd437f84b71d0a19943c48dde8153065c113869d206a317c1ee903280d701442678fcc8003000c1b4870d062a01ac000925319360c9405481c50dfa1bdc185816b042e07043a493e7016e4ccc0d4846305b2069c078828f0f0e133c1b787b70b3a4d1c10941c1a4a60c2c192812b193619ec06582d5105a062c16c8b2f0742128c439416b80060004192925306161bf40548c9b00d64f9c0e0816b06e206fc14e416b8e021bdc16e82ed1d521ac46ef40f186e206fc1a7829c81974ccc2984039928a150c4a140019586000c065800103da07740f781c700d60da43868315056a118c578874927ce3bdc1498297253a20dc01c81a701e228fc3c340f1906e0dc4001859702d6000c15a8463106e00e407881e597e6084a0d3ca4b129d05ae1c782b508c61424267930905b2253c52084ef2a36225c0c8881b16ca2ddc47e8b4c81e30dc40018c7f115e3e2441b82b508c6165c4a5853f0dbe084c9c086130ed242741fa919922e6447c88682ab104d032e00081dd01960336177866325921f3c92481a710c203c415086d51dde2f0a065c00103da07740f7800300d60334065873d0316118c59781bd10e605ac25141bd801a080c35691db033314f423340cb800601ac29880cb06e24edc28c878083171cf42318160819714c494f80ca819b000c03581ef000207b40ee8297059e4e6495e80cb0e7a118c0b08b2f02d6128c439800d04061ab485a905d22ee470c8ed80cd045a0aca0b5c3a10cf50586071808b0451038e006820302fe15fc8ec40cb9e9e14c2000c00300022fcc06580e305de198c96494ed2abe068c42086d481c707b40ee867b0052)) (q (ReplayFast.packedGroup 6 0x1b240ab81910f920dc20c5c0010d461cf4648830f17124bb43308c5918450556000873d19220c3c5c492ed0cc22b0c386814b0d460bec9298155061631640c985db04ba0c3c10a81a903163aa436b41939f3e09640c8c661080a3d6436480bf1195062e80e856282af10142368f5904721cac953415585b204b43e540e38df612dc02883790765036618480cf83ae4962061c0c30cbe16bc2e940c38cbe174c38085ad08a5028e8d98c590fc6417201bc11b0256055200ad10d07ea4412001cb13072a2c2a000c003000212ac2b982f30a6900063868001029600540008003019e038c01b863301464f1c9298c9b064a4fa412c830b0482222416c8d77099e0b8417983a100e221ca051c015000600dc0ec815101b207a40e38633071e038c06780010e821c34537867b00520dec1d080a30d2a26ac85d836706124c2443684cf0e1e053c06182030c4a187c4c440c3984a0b6c06190b482a318cc1be867a81b30054179824703b200dc31980cf00021d04001870d0cf600a41bd815101b20c241ac87311179036600a81e9019e000c0008037048e0b8417981d90c6619ec1bd83a102a2001c2db802905b2455c32a807110e614c406c86a50919036643985090cda0b2499c80d908e6098c34b40d981b22f920a8c5170bf900de00a80e3019e0004001850d006e494c64d832504b20954381830b05b204ac17082f30cf6086c0ab8bf3083a106c2538212806f00540ec81510d2a00540a8825703b2079c00080e3000626ac537867b02ae2fcc20e841b006e084c1b541578b621d04386838d05ee17dca75830901f219520a8c01503b2079c000800305c20bcc0a8867b083a03220a8c01505e60b840ec81e701c6033c000874100061c34537867b0b6e0e340a880231aee0c241ac88ee82a316dc1c683cd0191038e0f187a8819f005410e800100060c543999333056a1ce4939934b25f24edc033858b038e079c0ec84a30dea1bcc0e282d30cf61ba40678bf3042601b2067c37301460da41c683d9249201b425180ce818706444f1406d93aa27444e785df13b101ae0618a1d090e2782011cbf303250056000870d0296000c011832524a60c2c37b8703038a326c000874106d20c5499993e903360b6400a84cf0b1e021c0d481a724ce1e1a00ac02324a61c0c00184d10046005464d800126664fa416c925306161c0437b87030e8214c435086f9010e084c5f9806b27020f6466f865480d715bc2fd92bf0346145a011c0010e1a052c00080030046014400a829300d5019e39c873d0dee133c1904023800600043a0870d0a1a008c0cd858f03122a5c03686a1254631fc09588f32916092c03380e302a2055c16c88d1036d055e1148213034e173c41b41518df2132c109923b001a1cc2071c50d0596134437c8213043d01b62868a970a62022c0c5806d20ba16c4071812b2896522c03340238002143400182b50e7249cc97c93b709461bdc3798321025615b4a458a9700ce084c011409d8f024afa035c6a12c55008e4ea89cf13b224ec4e8815712b100562c780018006000400a9253064a1bf4185812b25da19ec01183a1094219ac12e801519360c94001800124a6008c25084cf05aa0b6437e812b061619ec1bd82790dee1c0c0e28369062a021c0d487bf034e118c3c34023802a01ac12a802281372b7c2a48eac8047000c011801524a61c0c26885270dfa326c04d83710346165c04e8e2305b21b5c23d8212813b008c001801524a61c0c268809b06e2165c00083250f26149c380809c8137000c011801524a61c0c26885270dfa000464d86f70e1a026c0a88e2305ca099416c88cb042606ac1ec41518e1a000401180151936000c929870309a2026c293870102a20d6c17e80e50139054638680010046005464d800324a61c0c268809b0a4e1c0437e8325257e3f0c04ec5d10461026e158859701e64afc1ad82fc80d7000c011801524a61c0c26885270dfa4bb4192812b0e021bdc64d800100d6021c12c82f50ba2079416c40878e1a1fa2035c00300460054929870309a2149c37e830b19361c34240859706e2138c7cf81592b6e003c47682d91466080c2418a2e802b000c0118001002a01ac0f382f510ee29bc04d823304ae020e17a81d90e1a056416188ed176e0c24441815902a21b5a035c001002a000c011808300a201ac14980512c563f3419d808680d7133c0358c4d0641020e951801500060004386808309a21bd437d86ff096e49e47118ddf08c60f5c04e86e505b102761148213034e3e7c41b4083802a008c000800318fe04ac386852709c2020c065809d0466388c54b81ac81d3319c32080e8835b084c47486d6813b027454b92bd1c4502769518083257a099410983d706de09aa043c6610621020e15886e0802b000c00a8051052600040018023002a014404181ad10ee164c04e866b25da2bcc043823306de2c820d6c05101061c34951962b1f9a07e426681b9056a066c57892ed2476110c2f0800d01d61cc45a181c1106d020e26783210dfa22242da92ed074a19aa00ac0030046000463f81230196005426884b714de20fc26884b70dea1bfc93c86fb25da4a8c6ef83d7038a31fc095819b291608c43359559093a1254446889b05b21ab42c2944b0ab6150200ac0010046000c63f80cb0256149c0f9801503d2076404180070d2a) (q (ReplayFast.packedGroup 6 0x20dc05483d52a0a0dec9308a9681534a7425180a30b7a20fc73583a50cb2084c01d8b4103322cc424486ad02c1028e94e962b00cd00c60189429000102860cb80e9065602a449b403180622a9203dc8e70a6613fa018c0a300620be400082ef0eca0b9417a870d096a12cc0669249171601241849309009a048c47385390de601ec1e5867b03ae06da03dc0a100f603ec132847e81f711f40eb937f293101ee026845508ea11dc27f82111c46522c03d40cd908600c2061c6330481028e018870d040900c60808533000200c41088e230fb20c94984963301f6201a018c001020214cc25a83710f9e1c340c583670e5a00c44d4928901f60562018c0010316040429983710f9e0d9c3968261096a4924601870d00620ee412782d903ce48ec33d80c301463eea061c19701d20cac0fd40318002062c080853306e21f3c1b3872d04c212d49248c0310c21c3412e84eb0a0a12c49dc93d72aae1a3c18585f3019a00c4051c31d09ad00c61b4831501860b6423188370146002c0c8803115c9097625a850722221b5a0c5c3710e1a0c249848c9b0fb2052c3bf410186e21f3c000825d06ce1cb4130818b0c660404148832082031cb476c84b50246040439a8502831700041b8825d2492300c7da8b491c46062a130c8e71d5e050a12ec3712492300c1dc8c9b06e24c249248c030e1a097473c81d90296036212ec6d90cc6195c372424783362bc2121d2a1194d05be0b783b48433086411cc53302a907ce7cf81f3258508c62d0859b01e63e7c23784a68453203c0124219896a2032108c4cf1db1082e06380c105f908167cf84a283e715d442141e58e1a555cafb86b883a7541410941c590e63d540aac155013e100c1fb83fd2081070662c944b07d617a20dec015200906b64a6894f12a2545c4a441ab83c216a40d2406189460ebc03041a78cae1b620d2ce0f119a00b2033c4630946084c0758051198a019cb0b8df283272ba42a28ae683230fd48a6919903a646220bfc6a101b1055604f815507f20fc482b4155a08a0ffc8d7411b9a96081425340a3a08a451c8c781d32305022e045848509162d42045cb75090e2d2a036c94f0a3a2512030c09f014501460758b428047237434d40018002008c3b983248003008c000812525fa2fdc40992288093326c1b3402380020144011808b0a560684024930906424d6c0bd4049800201840288023011614ac5d780491552199435e4049800201440308023011614ac092811b063a2ebc15c92f9009205dca4c93b480930004024805100c2008c045852b024a046c5d792f90572071c16481a102fa2e1406293e70b3a15649db927306ce067c0368a27144628ac307828282372ebc0d0867d1936494c38186fd0e023d3c9ad817d1e3e1124220927309821672045c5b51921008e000806100a2012404581a1175e0ae40bf80232696046c0f793b702a9046e0bf8125023505fe5d781a1064a290c72240238002049408f806100a2022c29383af175e0ae40d080490e1a046c14a817d1a1a0a5c335824b0e724edc93986f5252e008c0aa88771092032420e838c82ab1be434382fc82372ebc0d08c9b24a61bf47a7933f26b605f2045c00100a214ac0948c912562042489c8321256e1bf4976808b033a3bec069408b82520c8437e92ed192218cc363837080c30144000870d0a6206845d7852f025232440c08633257a1d242da933e80a31cf40008061023601441d183c280a301840bf80510002046c02d83b506f61a8c0458b890092055410f405b8252016a0bfc00102360c9408f843300c218cc00087bd19360c3c5c4811b076a0b641bd815590e6110c976411b8002018408d87a102aa0c3c5c487a282ab0184000811b0f42381402493e90d4618cc17589d7085e003c022814104b1046e1d78f5302521ef43b184d280c3055400087e5061e012435183c300c200a40f487a7013e1382030c5d1023616bc2d68060814703ac051415580021a8c0aa80010fca0c3c38683c902fe062e04f82d882ff01240aa80010fca0c3c38683c905b231640abc46d0a6d0556000804902aa068486e927108de3ae4253415580021f9418780490946027c61140a38946099a04fc5db013e0fcc1fa905c813f41541fd91d080cf37f46d984891bc10126024809f0146019c32f80e38d521ce2033c0490002027c05180670a560ebc5d792bd29ed028e000852f0a6204a472282fb009616d41d9837b025206840bd82fb1abe1c3495b80a32c564a3ca2040a385f604a4722804b07660e040d08d5f1ea6138c386814b25a64c2c37e86f709be4a1c639933f0b3a17fc137409f8e7a012400082fb013e04a43de80e309a5027e00082fb00920c3c1d78b891031012600080a3013e01249398c91268a1014961852a80932fcc000852f0a6204a44128461034215c40d28e4500921ecc1e9409f81461c340a58001013e49cc648852b0342357c5d792c905f20b9410c82b10b3a211c440857908ea20841848c9b24ba0d4c0bf409f8e1a052c000852f0a620bec04f8129104a135c0d08e45034a1bd437d86ff096e0124639837925da1e242ce933f1bbe09ba051c18b02aa000439e8c91061e2e24976866115861c340a586a3004a0bec16c815701464b8417a880704862832051c5db25462a5c10a8431045e028a0abc6611586052c0128f9f08da) (ReplayFast.packedGroup 6 0x14942c382f1007621c409740158016013400181e906de03a400a84f907690056001800b06de03a4170887703b207a410e804d063a0b3c37481c70002149426d8369062a146c09780f7020600540bf881f111a001c2ba814f008e0a340de813702761e7c92087f30ef20d04316832b2055011e22e86d105a23f9480a816920190056001800100160dbc074804d025e00a4170887703d20b3c00a86a1018a19da00ac52505b2003c0aa80a309d61672007c4a708e23bcc5c5400b864a494c00593e7001e0dc40df82a50cba03c2007c00300164f9c007832519360004292870d05da011c3d8836f013a11a41b4819b075e005410a845c810f1484178837b1245002e007925306161c0437b8703064a326c00180010a4a035c1b8808724ce239c3c9873b01860bc42e8819b0352002c0c940d7801e326c055c00300020ae41b782fd257e03cc5bc400f8006000404d82e7001d026e92986f70e060c941b882d711ce01ae035873a801f000c1b780e905c20c9464d9253061635dc38086f700021c340558bbb063e007c00782e9108a1edc5bc8048801f000c0008c9b0a4a0b6406b88ed001e208468f84290136080c3b488df072e5282074c0010e1a14842c9809c8157000464d836f05c221dc929830b0e021bdc192870d0d4202745dd801f055e23b4024409d8a4208c2001c0030e7e1d0c04e40a9a57a08ca001c00300023a1c559406d8e1a06aa035c70d04b2013418e81d9034a17bc12b400380062aca033c20b0ea9000e00180011032019c035806d265202ac05483210186515a054c00100da4ca440c870d0256048c07f80a907aa4fe40ee855c81530e8454b83cb0152477c0488056815700041929253098e04ac0618491079614dc054c44b089a19a432d814480db0f3c10684910b0501ae0338003000212d438685930b6a13c4a2c812300d601b41f2831d1f7501b6929830b01d21a52035c3cf00d5019e00180970006206403380a902024a74270831d0246000425a870d021e050c08c85b5241e3114055872d106e01b409a4119896a134428481190e5a04d41678755041611ac8ef4135906e06b208cc4b50a721c141f2848f0cd20e2c910809108a1043e43985b50425040600084b519360c9492984c7278e0b6409586f70e020c2c345802d0b6a084c1c684170a6d02a600087bf041a160a033c003103200042c985b528b2048c03380a903d2078c0ec887f0d2a0b8417982cf020248840a188c1091e1bcc67f4101889a084c20d80d905b102a62c985b5000212d464d9253098e1c04185849105b20e3434a89030425019e00185930b6a000425a806b041a0e3420d800f15a5000e00180011d0e2a92018c32b126d000e55280a900060b8417980310002019c0ec81e70cf603e61e580c880cf019c054800301d30b8406b4031954a019c054800305c200c425180d7038e07a4074832101f203ee00680eb1bfa37cc6f585df1c0103e6109821110e503a600180a905c2019c01880d703b2079c33d802903d2000425a82e709461c3437b8701061203e416c8213117203a432a960481af494c12a830b0435019e00180310946000440f8067079e01ac07d81e9075e035a07dc001103e0c9475a95b701af08e416c406b841a160c186830b15ad019e0018001103e00c42518067014607a4000872f00d5028e1d7869880d7494c381830d0241019e00180a9000208342c1830d06162b5c00f80670dd21a02033c003000208342c1872f0d16207c01884a3064a133cadb86988007000c55240378a662d240304015a4a606a41858ea8800702a40188001096601ac001832526120c848ab8701061a03ec00a932902020b7414b81ed0ca622241e586af048a00e200ac00300d60c940188321061a03ec051400380620004095812300060b7c00a831d094200da00ac4b509461c34929883f074a4984a82821309c1000e018806b015212cc25180010336035c37b830906160c7416c88f30352019c1bd808b02aa45cc82b91af09e60054195800281af00c4054812b024601ac25984a300021c3492980d726520404145829703ba4fe47dd837b07960e1c39684f1242a0d140aa816a8203082c54b83d481af00c403580a381521c347ce80a280d702a425980310002175c06b832506420c343df80fb06424c24251819b05b2030c98284f3037a01ac873917311c6415a06bc0010256048c06b831d0711035e00092530616033447940a9954a000405480d7064a076434a832503ce0c8444483cf061a1bdc08780e9a222050c24740d78152035c18e825881af048c095800124a60e240ec86948153046401884a300020da4054832526120c8418580e904fa07bc3da81ed05b219ec066929d106e022c8cc917320ae439c15580d71e8e3e12074c321061a0c9407480fb152e0f5405140fb9c2620fa074c321061a4c24192800109461efc1e780c3107e4c140cd82d9254613cc41b81bd126e022c13a40a981520c7418583090dee048c01884a3000223cc06682170352019c1bd8037026a066c16c808b02aa46648b99057223e13cc15580d7104e06f2033c123096a3114267803700cd03361e787be8153048c0958031094600043869253015207bc3da81dd071223cc94e883700a2022c03691d1099e385403340a9a4a6048c0958001096a00c4386957b071214e494e86f30e5a)))) (q (q (ReplayFast.packedGroup 6 0x28a44fb89671382020c10f407d804600a43d28001007e0c249848c4f1936079c94891390e8649cc03d870d00fa51d40438385079a0bdc297805f00fe51842d040878bfa0924297805f075e070203ec02919360c2494880230f4a44e43a1927300f60004386807d070a3f1203ec30f0b3e071c297805f17be3c4458f8e11010e19b494a8a3513f247c4515407b80461c3401487430612326c98487a503ce047c466403f804600a418491390f4a3aec012803f28ea380a01fc023005244e4af4803e80c3026c001808a807f00a4011870d079200a401183091d76009438680012272326c3d281e92612239c2998b49007e1a441d78bdf000612940aa805e807f1d0c1e483af00be0184251807d007e09241c28fc500f5028e2d185e510ae170a050c6f50de60e3204fc1e90165004e3d285b7031e004a04ed29f29ed026e05f80c10d65022e04582c5177d022e3598bcd1161021e2dd862509e9020e1668b6a80ff0714a59825680fb01f4788850a80fb1e3c3c891ad07ce469203dc007075e1e3c8e891b322ee4ca41d687c3073101ce12c814104a901b60598659112a1eea011c023002901ae12b89ab02b1019e3a0896480b724bc02bc5491425014600b8c2480930e842bb40478dee2b42011c00100520c2498481230045010605f821a807714aca14853280370c24444818f003500de07686d880631d04943402980020d82011c15d2659007e64d836080371c040098888802b1554a50401388363ea2007c66f11e1002e57185491d61000e58f922900820c92000c00300021e2c01183708007000419292fd06e200047dc83248003000c00581a1175a000c000800b26f22ebc292870d0e9207cc009801527ce006c17680b7052e227c64d83cb001e028a009c00300162ebc15c80010f4a21dc00980290976032494881430aea0f2ca2840158e1a2ebc0f982b90d46068417e80f301ca4b0c5bc8e450e9e139c2768049063a14e2009c00300162ebc15c800126f21e9443b8029097603240a1857507964b0c28380c511821bcc1d78cfe8017000c000800b0dfa0c8409494290a66090a005c0030002002c3ec8013021207bc03f8667283220c4929867d06f61bdc7a7812080270004a14800b04fa000c0b280132272326c73c8b490a6600dc0cd92a320ba45dc04c822d1dfa42d2009c0030016006c2c58013002a0dc200dc67d03ba07b43224015800609840ce82d900160004386802b0052007c00a93c300e61eac02b9475018e09ea00ac4bb0056066c26d870d094600dc10c812902a2118419086f7019a49ec247883701163d748eb910d22e6473403e91bc8027002c001870d23de00dc3e092b08017002c00194170212380a005c0030002002c009886f06e20674114882110821b4ca1186d68027002c00180010e1a004c1909253023e04a40928015004a092c00d8b490a660f24030401b824a1c3439483710e0a05cc0db8106802b000c0098321024a04a40058001285214cc16c801506e254546a5846d00f500560b7815480270c2418686f70e06000c00080132852048416c80c302ae0862009c309061a000c0948c9100b60ef2005c0030002004c00a800b05ea006c190812501ce50a4018822905b100c63868f9f0431006e005801305ea2a5c42187010dee1c0c0c480150002050c6b594290a661404090400b80260054001800100160c84092801b01ce019ca14821909c1006e0018321024a047c0e3800106d21c3418a821d0f4a0b84466942901f61ba45a4853300c2006c8ab942500ba106c11f947508962424439401b800e239c3c3400b80260054184830d0dee002a00ac0030252324489c83210c66016c186829501a5004e001800125620c94929867d023e1c0c37b801305ca0be407c87390241004e00192530dee0c9408f8c9b2562002e00087390dee1c0c16c8b490a66048439180c3013d000e00586fd24a6000400185250026078c0f78ac3048d004e00586fd24a60c8406580a880171c340058e232882000c386800b1f16004c00a80012c56006a009c00300260dc4130800b00021c347c592530e061bdc39d80c300370bc4a5340158006004c1b881a30016000404d81d903ce005419081070106214200ac0010006004c04d870d00163e2c18e93ab294d004e1b7800b0e1a000c7c58001008e529a005c00300021494005801327ce078c0f792a3033600541b8883700a2098400d83af042a45840189104803714849d98649010e21ca00ac00b0dde004e005800300021494386801506e2068c130803b26120c849d587030dee1c04186830b0e760f4403592a3013a21049af801300da505c00d406d813a4a8c54b806d07a90276204882080db068c3668841106901ae000887f079e1a5201dc003002a0dc413081a30016000418e804d019601ac951809d282e078403680ab1db2143406c803b0df2046a01dc50d106e16f4026831d007624ec41080a102aa12c40f240ab846a0bc204ec5250e1a07e421d8837037212d429082bd27661924028870509ee21ca035c04d06e2098400081d9020e1a54397806a802b005404e93090155006e122801a813b0004001887705c20dbc984809d018a003a04ecb791715005600582cf0dd2000c000831d009a005410582b906de0bf407980470876505c03685bd1db2143401dc8f50075011e29088448077) (q (ReplayFast.packedGroup 6 0x5c027841b076903de0cf87b90af254f4047889a81eb1ee42bc889b06b2023ca9e40f18342564424d86612b2a211c04780f481973bdc71a408b8116020a00cc01901962be2077c0ef12ed02be0578074807f196c01f91a081d31c544c640af8cc2126c057959480d701ac07440ef8a3a03f2074ca79066209fa073c7330985036632d8357252a19b41039595092e2304432865081af2084420886526b901f603e833115f5034e24092f4819f2c6419e87508037195c15f801a819b144c87940cb8cae1a3461e40c3a1d625c205dc9430a8e24f205cc757131502ce17982e1019102be0b392e08043168c01040ab8c160e0a054c0030ae5028e25b80ee81431d041ce408d811a02ba04fc72d1d1d024e7cd953c80df19740a68e690126223403787010496056c97540858dfe021426b408b82c6234ca9e408383424f2203fc35b04ed0026173800880fb2c34605407ba1e22c4457f407583ea0cdc19e896880d3316c2a58c8080cf31944be40618e66520a02fc6590c7d016e15c830080a302ec33a80b880931c349cd4047909e3562022c4190191010621593a8807f1a9c35280c880570004014c003114200a419f95fa8053000c14340218e4208043059101295d004e5ab854b16cd003e380818c8017000c10b929d2171001e9f0894480071c34003800b0612000c00781c90f4a002c1848003001e004c75d800b06121c3400381c90e561d0c04185b1020a0892007c70d00161d0c00380030e560c24009800f04421c1408f812900f612fc75d802900160084012402980160c24003870d00c10086386800b0612001c395874327da00ac445924b06ba00a40f48061004100a664d800a804349643358177018a1132007c013000e000c395800b06121d0c386800f0fee08dc91787050b623aec067400f8e1a001c00583090006004c0958123001e0a22009d3090017001c9398021002601640108013001604a4569400b8016001c014803f00821e941908533008d0106014801300d200fe00580011de900a698187750006002c00993b315a61a14193807d0779002e00392730026008402c802100ea002c010c02100521a14000801318f500a6009805a804300040038003007e0142003c003276e001a00bc0c5089d001e00383091d76001c010801700260104045819f1451008600383091d7600840208007061201fc022402180262b4c0208007061200840ec80cf00890086003930b0006022c1848743000200a40a980cf179209b401080c50b4216743ac9098808b4c2400340418e1a019c0454017abf2001e0098007000231ea003c08b0d0a001a007c02b0449001e00180070e3a022a003c0070e1a1fe40454007802614ec003801327662b4a003c0070017004c5694007802614ec02081d90116027c00980010e1a003400389c1008a048c479805f0016005c024924b031e003c16680a104262fd41269195231e0f7414040a18b2210e40508f26808b0c6c3558425028e057c0894041808a04ac020409f96e6022a020c04124a5026e1df80a28117000c9db80131849011619187ff06160564022404186160102043c1d519c5020e0148ec100ff08dc067407d896a18ba036c4bd039900860a9802110c63c6c1294017949e15245f440138002004c00b80030cba1fd2009c0130002005c04f806d07460f0c0008013002e027c03683ab03d2131c3ed406d802607a464d806c80f70dfc842406d802607a40008017013e06cc00981e90002005c04f80031c0a497c0368323009e0d5444a82730d4e4b9a036c001002e004c0f4809f1c0a497c2d580030e7e1c3438186f70c6601b202fc12b0ff623ca00dc1390c9d004e0098001002e195c3fa80028027000400d80132272017c04340138026000c000807d00f64ecc3e6800c80fb006c18480031936076400080170026079c984815300be55ec399870d00f64ecc09188f3105e492c144824b000e190c03e81d7216a13ec0b6912280fb133c007838c80f7000402f86148037000c00080170e1a01ac965924b010e04a419383212192006a035c00109f615244da8335131d00fe395869f0b6208ac779860306be2fcc15f845a8027000400b803f00d601ec0098761066a0c0a03dc00109fa01ae0008017007e01ac09492b1064e0c84319807c80d7000455b405f8002005c001870d259500fe386803f2272017a030c5b70e7e1cac34f8fbb0bf1017e1568e02809752dc3e840318cb600c201fca6500021c340338a808053054c0e180ce804747b40bd401b8036012c069400fa68e10142ea83d880070004007802906ca326c17180bf03b2000c035400f80f600a41848c9b0046000401f81e9038e3aec89c87430e1a017c00b8365018e01842928f4f07b2161433588290d5a27fc4e78a0b144a289c5158a23001e5402030c13f0105017e01483092612008c000803f189e1c3402f82ad17be55dc253891e80bf008c0149309023e326c0f3824b0612000401f8ebb0f4a44e403d852500be0184a3a807f17be000a03fcc9b03d20ebc18481d902b2079c3a1825705723aec000870d11620bfc06080f303a601fa043caa7069501f618e81e300370c3400d84b8808301cc47580410005018603d800100c101ee011800100f649cc014830922723aec948807d002e0c3c0968a2880fb008c014913924e601f441e40839466) (ReplayFast.packedGroup 6 0x199c14580cd018e0b0487f8429095200ba066c7090ace1d22056c98d128202b41998001136502f606a8f488173032c0fb40b3847a0ebc2248e44815f25fc19689be815b25041978972813f133c710409ba63604cc0c04017802e025e04b875313ad00d64c3832f1275005e4ea80970136229439c872913921c3c37986f10dea49cc4c389d1060a00d415a89cd0a9a27145bd89cf0bda181400b8958806b271c25788850b4e00d44e9409ba4e64edc4ea89d1103a276204bc095000225b204ac4470006025411d8b08812b000c04a833312750256001823b1649023e094809680b72f7c02d408d92d20a1449a4089830205f4081940a80ff01fc1f083fb2025021e08b932c80ff449c1f7901080fb000c068407b80f618a40ca86231d9d01ee0ca81b116f900b60ef802d03e210ca034ca831451019e96b874880c31484053405591565422027c0a30d962d847f640458cea10fa020ce0300da2e946fb86690132073c0698d7e804f009c49981cf12a500fe3378040807b0bd46b49306806b271c2a892f9138900ce0e88609013500c64888a1e804f0744b1240258a9e2492011c0f30192126417e40138026150c2a28b58803324fc2a28942802f21340dd8ac51219001628b8004801f0004006c00d0c3e181c310800f0ea60062007c00d0c3e16f4075400d80d600340078baf05ce01d2007cff30a86006a006c06b0b7a003403a8023175e1a8c6af8877059214241cd802512de005c29080eb0116121c1ac800e802f003400b80259cae151c00d40239fe60034ae34017ab6602e2006c06b001a008c00b86a3006214241cd806729c603d403040238e16397c1bc87851e1e01d200dc853131d005e0068031002e01841cd85bd00ce538c075851d1fe5005e035800d0e1620a403a83c7006216f41ad889b0036009c00b401b8e16042a00bc06b001a1c2c4148075078e226c1ad80170062019c00d811d00460e3c52e8e9280474f5423c872b12020374019810f012a1bfc417820f0825006e035870b105202b403385a50e6613bc39b8e9317b6224444b838f038e21a442e801b004602540bc84d70c8e12b437a9405110a4ee40ff83170cda00f4b14402380661bd4764401b871e01ac38588290e661d6401981790a62136200bc06b001a1c2c4148075078e00c4aa785bd06e20ae444d80230592022422480350036009400b802781de033470b40258e5a12d4043401b878e226c20f8a550eb21d6c23c85f8802f019c1cd84ef0e6e225c3b895130cde01ea006c06b001a06843518509002e03c4ac880af227a033a00bc06b001a1a8c2848baf0592005c1cd8061073e4f2a007d3712a8d00360358027033a01d4073800d0cc203e417a80f70762018494a8bcb0ab2003c06c866d00364ee2007c06b00c21c442de802500ce03f458e80b8801b01ac013839b001a039c0ce800f00c200fca8b807b0b62011201fc06b004e00340ce800f0cb649a406b400f8cb649a401f400d8736039c033800d29c60182006c06b004e019c073819d113600341c78e930e2e01a40c180e8801b01ac013819d06de226c1ad802500fe019c2d280e70b7a003c006872d03aa060c04f840912020374019866d19fe112c04a874701fe141c25e802d00d21cdc5ed80551122225c0e3831910d2013a034c7170e26265202ac5a50e6e2f6c4488897038e21a4089804f90ba5014b1481ff007b179c5ca400d804e01ac0ce802500fe0d6c44d804f0e6616f4296803d0e5604749ea8901006611e40068eff016900f6399852d00ce039c2778bdb011a01ac0128a8921a9003e027845500ce01ac01280e70b7a1bcc48080dd006602540ba8055028e00f400784ef1d25015637986eb0dfe075407f8ce2807b019c0738733028e14b400784ef17b6023401e90e521ae435487190c12196037c15481af06ee0152027c06700d600940738733022a05e4019870f0e561cb439b8bdb0a5a01a444881c71b12044c104403392020374226402780d600cc0278027071e018407393cb112221342e3807d011b0c64036407d822601b6b098c528067009c1c7803300c2019c0739566806701ac013838f0e7e0dc41ad807500ce039c01180b3078e3a4c0808717089203a40828748804f00cc0358027009e01841cd806d01ce4a54a8b866d00f616c4022935d011a49aa03dc7ad18e101b60358027257e013e32d926901f5009e0138033a5c201ea013c02700c20e6c07387112796223c8f4932f00cd009e035802506d2059439985bd06e20d6c073800d004e06040bd808f11360bf410e804f269214a477f80b9072e410c881912900664362027c183020e01b2013c5bd001a039c035836902ca1ccc03a80230a6608740808eff2c02009c05c804f072e410c8819129017a4512034c4ef29a2044c034407b80f6152c03e406992fa13bc39b88970ee201a2089c331037604f2034c0690d8619bc5224035806a05ea087c44d02f2135a085c72d03aa102407f848e81bb03746c8410988925742044c089030103fe0a1810b01fd041e2bd8409257651aa082c1d5081251aa036c16326b601b2080c35927c9008e473802281ff060c03640fb86b24f94047803f807e226a07cc66124d103de3788a48808b145c022404fa97238d2022c65b26ba19341348044802f01ac2de80f70cb61ee42bc889b017e023c24e92851c8a))) (q (ReplayFast.packedGroup 6 0x1c3c378804d1436014c50e8ac312c200cc7118a1680a72074955836c809b005401680111c5a1ce439489fd24e6286439e89cd077e14241978945276e28840248a1d103a229c41d84571411012639c86f324e6004417a8807034e1604076806d094900fe33686750cf228749b28a1a805b00b40088976805b00540088003128a0ccc00089b6801f003c658401d96f60e9c04240159c5e0046008802d003a24bc15a8014805b004401682b5294e00b439c86f10bda00b439c86f1056a00fca7b855313e900fe016803f00920ad439c870f0de21c9c2928053009a154c4f840538aa627a2026c6b7002e4edc2a9895b13f219d401995d313dd012615a801107b500fe01687390dee0ad49db801100024be41b08c9b26124974081803e805b015c00ec06b0023007404a858702ca007401485250e721c9c00880870e7a165c2c883d9005a0a9c0a380bf00b22c7c03386f1056a4edc3838049062a0244307804d0936510466b8e34809302fc58f814700521c1c0388049137625ec4ca833300062522024cc1f054e05942c3860f0c2e1824024806f077e01a4898904b2212061406a80530f8e19fc8b382c5239101c6056800312e501be4c1800312a101a630b82a70ad615a402990131e92036c81a82bb056e1082029c053017a01fc0b890868093235c45b8049119d019e60f8029276e01bc0388333065a01a400180ad12a22524459806680e3307c45d899d131a019c4ca406f983e270c4d988bf00ce26ea034cc1f12e6260c4bd88b700cf0efc3bd91c72266061c2b480bc80b3007401487390dee494c02c801d00521ce437b925300221cf40438597056a019c04c825880cf0ae4016c01d298200a200ec011175e1a8c0d082b9003a4b0c06488812b9603940c0817d0e9e00b42c2800109d6005c04f8212805b0d640b1402380ea1b8c4c0401d975e0ae400880f30191004606380c1002211ac238846f018a1264236802d00ce1a8c0d08001175a008c5ad808323da022c0ad835306a201a439c806f0dda1bfc9ec85f90caa19ac00e86ff00f212dc0ed406f818a141c297870b250e01e438284d7010a049c038866a80d3019c06080c7002203140118b5b010611c4045835306b200040d086a3175e00b4236849908d61bcc07b86550cd601bc03482b524e60072037c06701ee008c5ad80110932031c06280c1010611c4237808b06a611ac37986550cd600040d0802d0e5e0af400ec09b003a07ac039406981ee14bc39880790ce656da011c06703422eb45d7801108de11c4063802300d24ee4373809280d3019c0d08bad00222ebc0638023016e000403a82c90932005c062848106b201ec4f38a3300d2066c51b83951ef60d8c0e3806f145d01ee03381a1175a00445d780c7004602dc000802d0932005c23680c508e211ac38382b524e63d3c2b680cb075e52b403d828f035216fc4a5406780524edcabb402d8022030477f889d0ece01f472280290e7a0ad401680888023019c0148baf258600442bc8b8a80230044014c029298900463a180c124e24b0c000850908f215d4297870b250e023400b801116b601e41098eff113a391203cc1a1099e1324722817b02124c92008c1a1175e49c400880790532084c2678e44811b2ebc3a182f50446388c03440678e0e4edc292873d056a55dc41087390a12019c5d793d9258606840008743268a026404688070446341ca5680b90352251a04cceff0111023600b8001175e084c0598aa90cce172c70280730415021e9db808704b60d82043c08d0e721bdc29293b7010e1614961408797be0d9415c82c310a220dc2c288050b3a021c984408d856a3bfc04692fd17ee000c044408d8e721cf415a8067011902464ca832d137502360688eff030248ac46e801d02b2218c128404d815e266201bd51b0e2e25a2006c661001a038ca62400d92d2198404c800d24e602344bd8979006e0bbc17a802703ee24d43058201009900de0069273013219840488807006e01b2048c099001a02344bc927312f625b430485a312d21c844bb893504020334103866d0bce216442e884d115252bc4a99353012225d408681b51dde39b44c140cda4e6105403c8b2329ed02867f5883680db49cc39c873d100e1bd401d9229113a0442006c099130201d400682f512f22f141dc849f245201b421e80088133126c04e898100ea003417a83b912f1023639c873d0de61ca45bd852a810351144b8406da98a201c03a405d86c24a8c64d405986720232026cfeb2275012e2d38679075101064b189790396251a008c01106e100fe098812f009a326a016c59700761ce437a84d680130024040401384be19c41a481fd0ffa1b6c456932e8013002413e8ab31c060004036802d0cb61984332805d1bee2a24025829f03a2004c02c92730f36181401f402d800201b4071805900270cc454a400981022acc7018bc7005a002402c800f053d00265e387071566380c04083c925f217b401686bf053e0024009809900961874000804081334be4177809921fd00269398ac30d5a0022040c62b01020cb454a40998fc20f149e1408180da000c00983331529019e393872f0a5d00be384802f26760524081839302c500be04c86670e123c5c3a4402d8cce4bec040802d005e4cec0818148805f1c24333802f00ce4f0a017c19d01320204016874f0142) (q (ReplayFast.packedGroup 5 0x20dc005821d276e016c00bc00b007a49cc00b80010c2e18a4647400b807e000400a8337006200fc3868015066601044dc92731376182c01489c3004e0804054800b1646008474389b1072e00dc0a589bc804326eca6a80210fb2255a022c029100500de33c8036808300bc32f8015066e087401892730e724edc379942f27f6200c050402f807a00ba01fc005007b0cbc00a403b8e964edc50a40398052001201ac33d06622c3a018c011006100ae198803880534edc01540278052275401389d3007626b40008005012e012401a403b91f200a44ea8369000608ec01d4027804e00f400080e0807b009c11d8032804f000c0028097002e23e401393b724e61ce439e8987135a273c4ec89d10dea1ca4182800700222b0c2d28679139214ac4ac858d03a2171445340398006001200cc0190072023c05d403b8176000438687850fce0d8201cc0770002011c4a789130a9e0ad44a24033802200e2017c001000900b61cd8c9280531adc00b4027814a005449d833113ae005c196865f00221ce439e93b724e61bcca17803b135a01241d3803c801b168c33a88a5114e22a4426885b0ee21f5ca2983dd0d8100160068979085a2dcc0024023805210b400689790cca50b4002400d807e0016016802301023a1c006897f005e0014a6c8976800b00344bf8033005e12044c189730e360204211896d090e25bc2c2898312f200344bf802d126a15641e0897b01020304002897d0ce2534c05883bb004d00ce0178481010200344bf927312da122c243897712de149c21185a1074e1b2c0518c6d11ba02d2017c98312e61c6c040800d12fe0104939896d18d601144bd402d805a00bc939897a805f00b40408e8713061c644b6800d12fe00bc4bb848b18d60112017c02d12da0204006897f1306149c0178979006625ec02686f50e5213444b9838f00a5013601694b1010100ce39394b0805f0204016852712da00344bf89830082013c243896e805b25b40408981006625e4017842d087a00b4030804c805f2604006897f006625e4aeb802f04fd014e30d87de809b25ec4b9800d12fe260c4ba895500aa27ca006c00d0859010629385250082351c4bd404192e61c6c4b68955008900fe01993b71301003e007803e80671ccc019403f8e6600a201bc0ab10ae1802019c5bd001e00a2017c96d0e1219940168037112e1dc4017930d12fa19c45b98982805f00bc4a986252bb21b044b5848b16e625dc4c1805f03421d344be402d92da142428a80c3014e25ca013c0270081001e008802d143e001c70b800312ed00b6008802d1c5a00549db8a21065e25149398a19007e273439c872913fa) (ReplayFast.packedGroup 4 0x8543000d000600080151369000600080030a9a2822001c0030e7a149c000855113d500060088009001e005c00083c913bd0006001873d0a46005c4ef92f9003a002c93983c7013a00642f6803b142a282c0008cfd1a7a3aac752804b17cd0006013800309ba285400080050036003467c8be31d4634e41828012801b0034a84401b80061cf429188f68033005c37d873f25ba28542bf86ad24522ec40288064800b00146074015802a58441b48022800b31d45c8897d183a0c1c00940038062000c4c7802b000a00d40008afc80070014018843700062ca200bc017002a006a00bc0310e7a005c29389eb0aa6249200bc0251411005600180050031003e38687090e0e003c018400b8066001601f8001000a00fc10e805d007a00e2002c03d000a00bc00a800b0656089c1178029008a1aec47390fc801700f400280010016018c41b8015066e0ccc01e8037276e200a005c03d000a00a4017800b003e40aa005c00b002a0cdc01e8021002e00b400b8001002a0cdc00583330faa369200bc00b002a0ccc01e80170082005c9db801f803e010c4724041985a18a461040218016005419b803d00420104016c4c50059010641b803d002a0ccc19b8021000200de0228c2e8043)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39197 : (runProg 6 (evenMask 217) (s39197,get4 s39197 0) p39197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h69 h76 h79 h91 h94 h95 h100 h109 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s39197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z6759,(R u1 Z4 1)⟩,⟨Z926,(R (R Z4872 u12 12) u76 76),Z926,Z926⟩,⟨Z1837,Z5310,Z1837,Z1837⟩,⟨(R Z2664 u116 116),(R Z5707 u100 100),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,Z6900,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z4980,Z1079,Z1079⟩,⟨Z2030,Z5400,Z2030,Z2030⟩,⟨Z2846,Z5800,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z415 65),Z4562,Z7267,(R u65 Z415 65)⟩,⟨Z1233,Z5083,Z1233,Z1233⟩,⟨Z2238,(R (R Z5487 u91 91) u109 109),Z2238,Z2238⟩,⟨(R u121 Z2962 121),Z6012,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4797 u12 12) u76 76),(R Z7641 u116 116),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z5187,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5626 u109 109),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3373,Z6432,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z6811,(R u65 Z25 65)⟩,⟨(R u28 Z972 28),(R (R Z4888 u12 12) u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5340 u100 100),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2681,(R Z5730 u109 109),Z2681,Z2681⟩⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z6990 u116 116),(R Z297 u69 69)⟩,⟨(R Z1126 u94 94),(R Z4998 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2076,(R Z5432 u91 91),Z2076,Z2076⟩,⟨Z2863,(R Z5827 u109 109),Z2863,Z2863⟩⟩,⟨⟨Z473,(R (R Z4741 u12 12) u76 76),Z7392,Z473⟩,⟨(R (R Z1337 u92 92) u94 94),Z5112,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2269,(R Z5505 u91 91),Z2269,Z2269⟩,⟨(R u57 Z3033 57),Z6084,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z800,(R (R (R Z4814 u12 12) u76 76) u100 100),Z7731,Z800⟩,⟨Z1743,(R Z5213 u91 91),Z1743,Z1743⟩,⟨(R (R Z2506 u110 110) u128 128),Z5643,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3430,Z6512,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z6858,(R u65 Z63 65)⟩,⟨(R u28 Z988 28),Z4911,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1960,(R Z5360 u100 100),Z1960,Z1960⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5763 u109 109),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7049,(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5030 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R (R Z5450 u91 91) u100 100),Z2136,Z2136⟩,⟨(R (R Z2899 u54 54) u64 64),Z5845,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4759 u12 12) u76 76),Z7518,Z519⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5135 u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2313,Z5569,Z2313,Z2313⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6228 u116 116),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4836 u12 12) u76 76),Z7827,(R u65 Z854 65)⟩,⟨Z1787,(R Z5253 u100 100),Z1787,Z1787⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5670 u100 100),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3503,Z6660,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3795,Z6882,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,(R (R Z4954 u91 91) u100 100),Z1038,Z1038⟩,⟨(R u7 Z1992 7),(R Z5382 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2812 126),Z5783,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4178,Z7158,(R u71 Z361 71)⟩,⟨Z1213,Z5053,Z1213,Z1213⟩,⟨Z2207,(R Z5470 u91 91),Z2207,Z2207⟩,⟨(R u57 Z2946 57),Z5864,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z4777 u12 12) u76 76),(R Z7610 u116 116),(R (R Z650 u69 69) u109 109)⟩,⟨(R u95 (R (R Z1602 u79 79) u91 91) 95),Z5156,(R u95 (R (R Z1602 u79 79) u91 91) 95),(R u95 (R (R Z1602 u79 79) u91 91) 95)⟩,⟨Z2407,Z5601,Z2407,Z2407⟩,⟨Z3319,Z6308,Z3319,Z3319⟩⟩,⟨⟨Z899,(R (R Z4852 u12 12) u76 76),Z899,Z899⟩,⟨Z1821,(R Z5286 u109 109),Z1821,Z1821⟩,⟨Z2631,(R Z5691 u100 100),Z2631,Z2631⟩,⟨Z3551,Z6725,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,Z6773,(R u1 Z10 1)⟩,⟨Z941,(R (R (R Z4876 u12 12) u76 76) u109 109),Z941,Z941⟩,⟨Z1873,(R (R Z5315 u91 91) u100 100),Z1873,Z1873⟩,⟨Z2669,Z5712,Z2669,Z2669⟩⟩,⟨⟨Z269,Z3840,Z6942,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),Z4984,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2044,Z5405,Z2044,Z2044⟩,⟨Z2850,Z5810,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),(R Z4633 u109 109),Z7275,(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),(R (R Z5090 u91 91) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R Z5491 u91 91),Z2242,Z2242⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6028,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4802 u12 12) u76 76) u91 91),(R Z7680 u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5191,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,(R Z5630 u109 109),Z2459,Z2459⟩,⟨Z3384,Z6448,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,Z6815,(R u65 Z32 65)⟩,⟨Z976,(R (R Z4892 u12 12) u76 76),Z976,Z976⟩,⟨(R (R Z1923 u69 69) u109 109),Z5346,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨Z2685,Z5734,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R Z7014 u116 116),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z5005,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R Z5436 u91 91),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2868,(R Z5831 u109 109),Z2868,Z2868⟩⟩,⟨⟨Z485,(R (R Z4745 u12 12) u76 76),Z7464,Z485⟩,⟨(R u28 Z1344 28),(R Z5119 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2289 u100 100),(R Z5513 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z3047 121),Z6148,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4819 u12 12) u76 76),Z7803,(R (R Z809 u76 76) u79 79)⟩,⟨Z1756,(R Z5220 u91 91),Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R (R Z5655 u100 100) u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3449,(R Z6528 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,Z6865,(R u65 Z67 65)⟩,⟨Z999,(R Z4929 u109 109),Z999,Z999⟩,⟨Z1969,Z5366,Z1969,Z1969⟩,⟨Z2761,(R Z5767 u109 109),Z2761,Z2761⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R (R Z4018 u12 12) u76 76) u109 109),Z7063,(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1182,(R Z5034 u109 109),Z1182,Z1182⟩,⟨Z2164,(R (R Z5456 u91 91) u109 109),Z2164,Z2164⟩,⟨Z2907,Z5850,Z2907,Z2907⟩⟩,⟨⟨Z599,(R (R Z4763 u12 12) u76 76),Z7548,Z599⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5140 u109 109),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5581,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6244,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z871,(R (R (R Z4840 u12 12) u76 76) u100 100),Z7831,Z871⟩,⟨Z1791,Z5264,Z1791,Z1791⟩,⟨Z2593,(R Z5678 u100 100),Z2593,Z2593⟩,⟨Z3519,Z6680,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3803,Z6886,(R Z163 u12 12)⟩,⟨Z1051,(R (R Z4958 u91 91) u109 109),Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z5388,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2818 126),Z5787,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4274,(R Z7168 u116 116),(R u71 Z365 71)⟩,⟨Z1220,(R Z5065 u109 109),Z1220,Z1220⟩,⟨Z2217,(R Z5475 u91 91),Z2217,Z2217⟩,⟨(R u121 Z2950 121),Z5869,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z654,(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z7616 u116 116),Z654⟩,⟨Z1606,(R Z5167 u109 109),Z1606,Z1606⟩,⟨Z2418,Z5608,Z2418,Z2418⟩,⟨Z3324,Z6340,Z3324,Z3324⟩⟩,⟨⟨Z905,(R (R Z4859 u12 12) u76 76),Z905,Z905⟩,⟨Z1825,(R Z5290 u109 109),Z1825,Z1825⟩,⟨Z2637,(R Z5695 u100 100),Z2637,Z2637⟩,⟨Z3568,Z6732,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z6785,(R u1 Z15 1)⟩,⟨Z950,(R (R (R Z4880 u12 12) u76 76) u109 109),Z950,Z950⟩,⟨Z1894,(R Z5320 u91 91),Z1894,Z1894⟩,⟨Z2673,Z5716,Z2673,Z2673⟩⟩,⟨⟨Z289,Z3859,Z6963,Z289⟩,⟨Z1108,Z4990,Z1108,Z1108⟩,⟨Z2054,Z5413,Z2054,Z2054⟩,⟨Z2854,(R Z5818 u109 109),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z431 65),Z4709,Z7303,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5095 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2247,(R Z5495 u91 91),Z2247,Z2247⟩,⟨(R u57 Z3019 57),Z6040,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z762,(R (R (R Z4806 u12 12) u76 76) u91 91),Z7713,Z762⟩,⟨Z1715,(R Z5200 u109 109),Z1715,Z1715⟩,⟨Z2485,Z5634,Z2485,Z2485⟩,⟨Z3390,Z6472,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R Z6827 u116 116),(R u1 Z36 1)⟩,⟨Z980,(R (R Z4900 u12 12) u76 76),Z980,Z980⟩,⟨Z1931,(R Z5352 u100 100),Z1931,Z1931⟩,⟨Z2690,Z5738,Z2690,Z2690⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3978 u12 12) u76 76),Z7030,(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),Z5010,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5441 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2875,(R Z5835 u109 109),Z2875,Z2875⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4750 u12 12) u76 76),Z7471,(R Z489 u76 76)⟩,⟨(R u28 Z1398 28),(R Z5127 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5544,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3069 u91 91),Z6184,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4828 u12 12) u76 76),Z7812,(R u1 Z823 1)⟩,⟨(R Z1760 u100 100),Z5234,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2544 121),(R Z5660 u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3472,Z6628,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,Z6869,(R u65 Z71 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4936,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1975 u110 110),(R Z5374 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2769,Z5771,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4030 u12 12) u76 76),Z7102,(R u7 Z337 7)⟩,⟨Z1203,Z5039,Z1203,Z1203⟩,⟨(R Z2183 u110 110),(R Z5461 u91 91),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2925 u116 116) u128 128),Z5855,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4767 u12 12) u76 76),Z7575,Z615⟩,⟨(R u95 Z1485 95),Z5145,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5590 u100 100) u109 109),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6268,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z882,(R (R (R Z4844 u12 12) u76 76) u100 100),(R Z7844 u116 116),Z882⟩,⟨Z1808,Z5273,Z1808,Z1808⟩,⟨(R Z2610 u116 116),(R (R Z5682 u100 100) u109 109),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3528,Z6700,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3821,Z6890,(R Z188 u76 76)⟩,⟨Z1067,(R Z4962 u91 91),Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R Z5392 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2827,(R Z5791 u109 109),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4338 u91 91) u109 109),Z7184,(R u71 Z369 71)⟩,⟨Z1224,Z5069,Z1224,Z1224⟩,⟨Z2223,(R Z5479 u91 91),Z2223,Z2223⟩,⟨(R u121 Z2954 121),Z5960,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4789 u12 12) u76 76),Z7624,(R u46 Z667 46)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5171 u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2426,Z5612,Z2426,Z2426⟩,⟨Z3335,Z6360,Z3335,Z3335⟩⟩,⟨⟨Z909,(R (R Z4863 u12 12) u76 76),Z909,Z909⟩,⟨Z1829,Z5295,Z1829,Z1829⟩,⟨Z2656,(R Z5699 u100 100),Z2656,Z2656⟩,⟨Z3585,Z6744,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z6804 u116 116),(R u65 Z19 65)⟩,⟨(R Z968 u91 91),(R (R Z4884 u12 12) u76 76),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1900,(R Z5326 u91 91),Z1900,Z1900⟩,⟨Z2677,(R Z5726 u109 109),Z2677,Z2677⟩⟩,⟨⟨Z293,Z3863,Z6978,Z293⟩,⟨Z1118,(R (R Z4994 u100 100) u109 109),Z1118,Z1118⟩,⟨Z2064,(R (R Z5419 u91 91) u100 100),Z2064,Z2064⟩,⟨Z2858,(R Z5822 u109 109),Z2858,Z2858⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4736 u12 12) u76 76) u91 91),(R Z7375 u116 116),(R Z461 u12 12)⟩,⟨(R u28 Z1302 28),(R Z5101 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2254,(R Z5499 u91 91),Z2254,Z2254⟩,⟨(R u57 Z3029 57),Z6056,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4810 u12 12) u76 76) u91 91),(R Z7725 u116 116),(R Z783 u12 12)⟩,⟨Z1728,(R Z5208 u91 91),Z1728,Z1728⟩,⟨(R (R Z2501 u110 110) u128 128),Z5639,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3424,(R Z6488 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z6835,(R u1 Z40 1)⟩,⟨(R u28 Z984 28),Z4905,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1953,(R Z5356 u100 100),Z1953,Z1953⟩,⟨Z2735,Z5757,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z3990 u12 12) u76 76) u91 91),Z7037,(R u7 Z316 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5017,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u121 Z2119 121),(R (R (R Z5446 u91 91) u100 100) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2884,Z5839,Z2884,Z2884⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4755 u12 12) u76 76),Z7493,(R Z514 u12 12)⟩,⟨(R u28 Z1405 28),(R Z5131 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u46 Z2299 46),(R Z5561 u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6208,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4832 u12 12) u76 76),(R Z7821 u116 116),(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),(R Z5247 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2551 121),(R Z5665 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3491,Z6644,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,Z6877,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4942,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z5378,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2803 126),Z5776,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4042 u12 12) u76 76),Z7148,(R u7 Z341 7)⟩,⟨Z1208,Z5047,Z1208,Z1208⟩,⟨(R Z2188 u110 110),(R Z5466 u91 91),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z2930 u116 116) u128 128),Z5859,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z625,(R (R (R Z4772 u12 12) u76 76) u100 100),Z7605,Z625⟩,⟨(R u95 Z1583 95),Z5150,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2401,(R Z5596 u100 100),Z2401,Z2401⟩,⟨(R u95 Z3256 95),(R Z6288 u116 116),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨Z892,(R (R (R Z4848 u12 12) u76 76) u100 100),(R Z7849 u116 116),Z892⟩,⟨(R Z1816 u100 100),(R Z5277 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2619,(R (R Z5686 u100 100) u109 109),Z2619,Z2619⟩,⟨Z3546,Z6714,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3826,Z6896,(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1074 u69 69),Z4966,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2021 71),(R Z5396 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2836,Z5796,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u100 100),Z7234,(R u1 Z389 1)⟩,⟨Z1228,(R Z5076 u100 100),Z1228,Z1228⟩,⟨Z2233,(R (R Z5483 u91 91) u109 109),Z2233,Z2233⟩,⟨(R u121 Z2958 121),Z5984,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z689,(R (R Z4793 u12 12) u76 76),(R Z7630 u116 116),Z689⟩,⟨(R u1 Z1672 1),Z5180,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z5616,Z2435,Z2435⟩,⟨Z3355,Z6404,Z3355,Z3355⟩⟩,⟨⟨Z913,(R (R Z4867 u12 12) u76 76),Z913,Z913⟩,⟨Z1833,Z5306,Z1833,Z1833⟩,⟨(R Z2660 u116 116),(R Z5703 u100 100),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3593,Z6749,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z6760,(R u1 Z5 1)⟩,⟨Z935,(R (R Z4873 u12 12) u76 76),Z935,Z935⟩,⟨Z1838,Z5311,Z1838,Z1838⟩,⟨Z2665,(R Z5709 u109 109),Z2665,Z2665⟩⟩,⟨⟨Z247,Z3833,Z6926,Z247⟩,⟨Z1082,Z4981,Z1082,Z1082⟩,⟨Z2036,Z5401,Z2036,Z2036⟩,⟨Z2847,Z5805,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z418 65),Z4578,Z7268,(R u65 Z418 65)⟩,⟨Z1235,Z5086,Z1235,Z1235⟩,⟨Z2239,(R Z5488 u91 91),Z2239,Z2239⟩,⟨(R u121 Z2963 121),Z6016,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4798 u12 12) u76 76),(R Z7665 u116 116),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5188,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u79 79),(R Z5627 u109 109),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3375,Z6436,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z6812,(R u65 Z26 65)⟩,⟨Z973,(R (R Z4889 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1920 u69 69),Z5342,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2682,(R Z5731 u109 109),Z2682,Z2682⟩⟩,⟨⟨(R Z298 u69 69),Z3881,Z7009,(R Z298 u69 69)⟩,⟨(R Z1127 u94 94),(R Z5000 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2077 u100 100),(R Z5433 u91 91),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2864,(R Z5828 u109 109),Z2864,Z2864⟩⟩,⟨⟨Z476,(R (R Z4742 u12 12) u76 76),(R Z7393 u116 116),Z476⟩,⟨(R Z1339 u94 94),Z5114,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,(R Z5507 u91 91),Z2271,Z2271⟩,⟨(R u57 Z3034 57),Z6092,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z804,(R (R Z4816 u12 12) u76 76),Z7798,Z804⟩,⟨Z1744,(R (R Z5214 u91 91) u109 109),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z5649,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3443,Z6516,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,Z6859,(R u65 Z64 65)⟩,⟨Z989,Z4916,Z989,Z989⟩,⟨Z1962,(R Z5361 u100 100),Z1962,Z1962⟩,⟨Z2755,(R Z5764 u109 109),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4003 u12 12) u76 76) u100 100),Z7050,(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5031 u109 109),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u46 Z2147 46),(R (R Z5451 u91 91) u100 100),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z2900 u54 54) u64 64),Z5847,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z4760 u12 12) u76 76) u109 109),(R Z7520 u116 116),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5136 u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5577,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6232,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4837 u12 12) u76 76),(R Z7828 u116 116),(R u65 Z856 65)⟩,⟨Z1788,(R Z5256 u100 100),Z1788,Z1788⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5671 u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3505,Z6664,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R Z6883 u116 116),Z141⟩,⟨Z1044,(R Z4955 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5383,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2813 126),Z5784,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4221 u109 109),Z7159,(R u71 Z362 71)⟩,⟨Z1215,Z5054,Z1215,Z1215⟩,⟨Z2208,(R Z5471 u91 91),Z2208,Z2208⟩,⟨(R u57 Z2947 57),Z5865,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z4778 u12 12) u76 76),Z7613,(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u95 (R Z1603 u79 79) 95),(R Z5157 u109 109),(R u95 (R Z1603 u79 79) 95),(R u95 (R Z1603 u79 79) 95)⟩,⟨Z2411,Z5602,Z2411,Z2411⟩,⟨Z3320,Z6324,Z3320,Z3320⟩⟩,⟨⟨Z901,(R (R Z4853 u12 12) u76 76),Z901,Z901⟩,⟨Z1822,(R Z5287 u109 109),Z1822,Z1822⟩,⟨Z2632,(R Z5692 u100 100),Z2632,Z2632⟩,⟨Z3563,Z6726,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z6774,(R u1 Z12 1)⟩,⟨Z942,(R (R (R Z4877 u12 12) u76 76) u109 109),Z942,Z942⟩,⟨Z1876,(R Z5317 u91 91),Z1876,Z1876⟩,⟨Z2670,Z5713,Z2670,Z2670⟩⟩,⟨⟨Z270,Z3841,(R Z6944 u116 116),Z270⟩,⟨Z1103,Z4985,Z1103,Z1103⟩,⟨Z2047,Z5407,Z2047,Z2047⟩,⟨Z2851,Z5814,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z427 65),(R Z4645 u109 109),Z7283,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5091 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R Z5492 u91 91),Z2243,Z2243⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6030,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R Z7683 u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5194,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,(R Z5631 u109 109),Z2463,Z2463⟩,⟨Z3385,Z6452,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R Z6816 u116 116),(R u65 Z33 65)⟩,⟨Z977,(R (R Z4893 u12 12) u76 76),Z977,Z977⟩,⟨Z1924,Z5347,Z1924,Z1924⟩,⟨Z2686,Z5735,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R Z7020 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z5006,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),(R Z5437 u91 91),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2869,(R Z5832 u109 109),Z2869,Z2869⟩⟩,⟨⟨Z486,(R (R Z4747 u12 12) u76 76),Z7465,Z486⟩,⟨(R u28 Z1349 28),Z5121,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5514,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z3055 121),Z6168,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z811,(R (R Z4820 u12 12) u76 76),(R Z7806 u116 116),Z811⟩,⟨Z1757,(R Z5221 u91 91),Z1757,Z1757⟩,⟨(R u121 Z2538 121),(R Z5656 u100 100),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3469,Z6532,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,Z6866,(R u65 Z68 65)⟩,⟨Z1002,Z4932,Z1002,Z1002⟩,⟨(R Z1971 u110 110),Z5368,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2764,Z5768,Z2764,Z2764⟩⟩,⟨⟨Z334,(R (R Z4022 u12 12) u76 76),Z7064,Z334⟩,⟨Z1195,(R Z5035 u109 109),Z1195,Z1195⟩,⟨Z2166,(R Z5457 u91 91),Z2166,Z2166⟩,⟨Z2908,Z5851,Z2908,Z2908⟩⟩,⟨⟨Z602,(R (R Z4764 u12 12) u76 76),Z7549,Z602⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5141,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5583,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3211,Z6248,Z3211,Z3211⟩⟩,⟨⟨Z875,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R Z7832 u116 116),Z875⟩,⟨Z1802,Z5268,Z1802,Z1802⟩,⟨Z2605,(R Z5679 u100 100),Z2605,Z2605⟩,⟨Z3521,(R Z6684 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z164,Z3805,Z6887,Z164⟩,⟨Z1058,(R Z4959 u91 91),Z1058,Z1058⟩,⟨(R u71 Z2007 71),Z5389,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2821,Z5788,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z366 71),Z4306,Z7169,(R u71 Z366 71)⟩,⟨Z1221,Z5066,Z1221,Z1221⟩,⟨Z2220,(R Z5476 u91 91),Z2220,Z2220⟩,⟨(R u121 Z2951 121),Z5871,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z657,(R (R Z4786 u12 12) u76 76),Z7620,Z657⟩,⟨(R u28 Z1623 28),(R Z5168 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2420,(R Z5609 u109 109),Z2420,Z2420⟩,⟨Z3326,Z6348,Z3326,Z3326⟩⟩,⟨⟨Z906,(R (R (R Z4860 u12 12) u76 76) u109 109),Z906,Z906⟩,⟨Z1826,(R Z5291 u109 109),Z1826,Z1826⟩,⟨Z2651,(R Z5696 u100 100),Z2651,Z2651⟩,⟨Z3581,Z6741,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z6786,(R u1 Z16 1)⟩,⟨(R Z964 u91 91),(R (R (R Z4881 u12 12) u76 76) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1895,(R Z5321 u91 91),Z1895,Z1895⟩,⟨Z2674,(R Z5717 u109 109),Z2674,Z2674⟩⟩,⟨⟨Z290,Z3860,Z6966,Z290⟩,⟨Z1109,(R Z4991 u100 100),Z1109,Z1109⟩,⟨Z2055,Z5415,Z2055,Z2055⟩,⟨Z2855,(R Z5819 u109 109),Z2855,Z2855⟩⟩,⟨⟨Z436,(R (R Z4733 u12 12) u76 76),Z7304,Z436⟩,⟨(R Z1282 u91 91),(R Z5096 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2248,(R Z5496 u91 91),Z2248,Z2248⟩,⟨(R u57 Z3020 57),Z6044,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4807 u12 12) u76 76) u91 91),Z7714,(R Z779 u12 12)⟩,⟨Z1723,Z5201,Z1723,Z1723⟩,⟨Z2487,Z5635,Z2487,Z2487⟩,⟨Z3413,Z6476,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z6831,(R u1 Z37 1)⟩,⟨(R u28 Z981 28),(R (R Z4901 u12 12) u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u46 Z1933 46),(R Z5353 u100 100),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2691,Z5740,Z2691,Z2691⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3979 u12 12) u76 76),Z7031,(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R Z5013 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2095 57),(R (R Z5443 u91 91) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2876,(R Z5836 u109 109),Z2876,Z2876⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4751 u12 12) u76 76),(R Z7472 u116 116),(R Z490 u76 76)⟩,⟨(R u28 Z1399 28),(R Z5128 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5548,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3071,Z6188,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4829 u12 12) u76 76),(R Z7813 u116 116),(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z5237,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2547 121),(R Z5661 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3473,Z6632,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R Z6872 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1019 u116 116),(R Z4937 u91 91),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1976 u110 110),Z5375,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2770,Z5772,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4031 u12 12) u76 76),Z7111,(R u7 Z338 7)⟩,⟨Z1204,Z5040,Z1204,Z1204⟩,⟨(R Z2185 u110 110),(R Z5463 u91 91),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2926 u116 116) u128 128),Z5856,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4768 u12 12) u76 76),(R Z7576 u116 116),Z620⟩,⟨(R u95 Z1487 95),Z5146,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5591 u100 100),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6272,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z885,(R (R (R Z4845 u12 12) u76 76) u100 100),Z7845,Z885⟩,⟨(R Z1813 u100 100),Z5274,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2611,(R (R Z5683 u100 100) u109 109),Z2611,Z2611⟩,⟨Z3530,Z6708,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3823,Z6893,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1070 u69 69),(R Z4963 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2016 71),(R Z5393 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2828,(R Z5792 u109 109),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z370 71),(R Z4358 u91 91),Z7199,(R u71 Z370 71)⟩,⟨Z1225,Z5072,Z1225,Z1225⟩,⟨Z2224,(R Z5480 u91 91),Z2224,Z2224⟩,⟨(R u121 Z2955 121),Z5964,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,(R (R Z4790 u12 12) u76 76),(R Z7625 u116 116),Z679⟩,⟨Z1659,Z5173,Z1659,Z1659⟩,⟨Z2427,Z5613,Z2427,Z2427⟩,⟨Z3351,Z6380,Z3351,Z3351⟩⟩,⟨⟨Z910,(R (R Z4864 u12 12) u76 76),Z910,Z910⟩,⟨Z1830,Z5303,Z1830,Z1830⟩,⟨Z2657,(R Z5700 u100 100),Z2657,Z2657⟩,⟨Z3586,Z6745,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z6806,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R (R Z4885 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1903,(R Z5328 u100 100),Z1903,Z1903⟩,⟨Z2678,(R Z5727 u109 109),Z2678,Z2678⟩⟩,⟨⟨(R Z294 u69 69),Z3866,(R Z6980 u116 116),(R Z294 u69 69)⟩,⟨Z1121,(R Z4995 u100 100),Z1121,Z1121⟩,⟨Z2070,(R Z5426 u91 91),Z2070,Z2070⟩,⟨Z2859,(R Z5823 u109 109),Z2859,Z2859⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4737 u12 12) u76 76),Z7379,(R Z462 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5105,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2256,(R Z5500 u91 91),Z2256,Z2256⟩,⟨(R u57 Z3030 57),Z6060,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z4811 u12 12) u76 76) u91 91),Z7727,(R Z784 u12 12)⟩,⟨Z1729,(R Z5209 u91 91),Z1729,Z1729⟩,⟨(R (R Z2503 u110 110) u128 128),Z5640,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3425,Z6492,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z6837 u116 116),(R u1 Z42 1)⟩,⟨(R u28 Z985 28),(R Z4906 u91 91),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1954,(R Z5357 u100 100),Z1954,Z1954⟩,⟨(R (R Z2740 u54 54) u61 61),Z5758,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z3991 u12 12) u76 76) u91 91),Z7046,(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5018,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),(R (R Z5447 u91 91) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2885,Z5841,Z2885,Z2885⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4756 u12 12) u76 76) u100 100),(R Z7499 u116 116),(R Z515 u12 12)⟩,⟨(R u28 Z1407 28),(R Z5132 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u46 Z2300 46),(R Z5562 u109 109),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6212,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4833 u12 12) u76 76),Z7823,(R u65 Z849 65)⟩,⟨Z1765,(R Z5248 u100 100),Z1765,Z1765⟩,⟨Z2556,(R Z5666 u100 100),Z2556,Z2556⟩,⟨Z3498,(R Z6648 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,Z6878,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R Z4944 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z5379,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2806 126),Z5778,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4046 u12 12) u76 76),Z7152,(R u7 Z342 7)⟩,⟨Z1209,Z5048,Z1209,Z1209⟩,⟨Z2189,(R Z5467 u91 91),Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z5860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,(R (R Z4774 u12 12) u76 76),Z7607,Z631⟩,⟨(R u95 Z1588 95),Z5151,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2402,(R Z5597 u100 100),Z2402,Z2402⟩,⟨(R u95 Z3257 95),Z6292,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z894,(R (R Z4849 u12 12) u76 76),(R Z7851 u116 116),Z894⟩,⟨Z1817,Z5278,Z1817,Z1817⟩,⟨Z2620,(R Z5687 u100 100),Z2620,Z2620⟩,⟨Z3547,Z6715,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,Z6897,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u69 69),Z4975,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2022 71),Z5397,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2837,Z5797,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z392 1),(R Z4502 u100 100),Z7244,(R u1 Z392 1)⟩,⟨Z1229,Z5078,Z1229,Z1229⟩,⟨Z2234,(R (R Z5484 u91 91) u109 109),Z2234,Z2234⟩,⟨(R u121 Z2959 121),Z5988,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4794 u12 12) u76 76),Z7631,(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5181,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2444,(R Z5617 u109 109),Z2444,Z2444⟩,⟨Z3357,Z6408,Z3357,Z3357⟩⟩,⟨⟨Z915,(R (R (R Z4868 u12 12) u76 76) u109 109),Z915,Z915⟩,⟨Z1834,Z5307,Z1834,Z1834⟩,⟨(R Z2661 u116 116),(R Z5704 u100 100),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3594,Z6751,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z6762 u116 116),(R u1 Z6 1)⟩,⟨Z938,(R (R Z4874 u12 12) u76 76),Z938,Z938⟩,⟨Z1839,Z5312,Z1839,Z1839⟩,⟨Z2667,Z5710,Z2667,Z2667⟩⟩,⟨⟨Z267,Z3835,Z6928,Z267⟩,⟨Z1088,Z4982,Z1088,Z1088⟩,⟨Z2041,Z5402,Z2041,Z2041⟩,⟨Z2848,Z5806,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),Z4582,(R Z7270 u116 116),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5087,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,(R Z5489 u91 91),Z2240,Z2240⟩,⟨(R u121 Z2964 121),Z6020,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4800 u12 12) u76 76) u91 91),Z7669,(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z5189,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5628 u109 109),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3380,Z6440,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,Z6813,(R u65 Z27 65)⟩,⟨Z974,(R (R Z4890 u12 12) u76 76),Z974,Z974⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z5344 u109 109),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2683,Z5732,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z302 7),Z3882,Z7011,(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),Z5002,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2078 u100 100),(R Z5434 u91 91),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2865,(R Z5829 u109 109),Z2865,Z2865⟩⟩,⟨⟨Z483,(R (R (R Z4743 u12 12) u76 76) u109 109),(R Z7421 u116 116),Z483⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5115 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2274,(R Z5508 u91 91),Z2274,Z2274⟩,⟨(R u121 Z3045 121),Z6100,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4817 u12 12) u76 76),Z7799,(R (R Z805 u76 76) u79 79)⟩,⟨Z1746,(R Z5215 u91 91),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z5650,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3445,Z6520,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z6861 u116 116),(R u65 Z65 65)⟩,⟨(R u28 Z990 28),Z4919,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1963,Z5363,Z1963,Z1963⟩,⟨Z2757,(R Z5765 u109 109),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4010 u12 12) u76 76),(R Z7051 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5032 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2154 46),(R (R Z5452 u91 91) u100 100),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5848,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4761 u12 12) u76 76),Z7542,(R (R Z541 u76 76) u79 79)⟩,⟨Z1447,(R Z5137 u100 100),Z1447,Z1447⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5578,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨(R u126 Z3197 126),Z6236,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z859,(R (R (R Z4838 u12 12) u76 76) u100 100),Z7829,Z859⟩,⟨Z1789,Z5258,Z1789,Z1789⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5672 u100 100) u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3506,(R Z6668 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3800,Z6884,Z160⟩,⟨Z1046,(R Z4956 u91 91),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5384,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z5785,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4222 u109 109),Z7163,(R u71 Z363 71)⟩,⟨Z1217,Z5062,Z1217,Z1217⟩,⟨Z2210,(R Z5472 u91 91),Z2210,Z2210⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5866,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z652,(R (R Z4779 u12 12) u76 76),Z7614,Z652⟩,⟨(R u95 (R (R Z1604 u79 79) u91 91) 95),Z5159,(R u95 (R (R Z1604 u79 79) u91 91) 95),(R u95 (R (R Z1604 u79 79) u91 91) 95)⟩,⟨Z2413,Z5605,Z2413,Z2413⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩,⟨⟨Z903,(R (R Z4856 u12 12) u76 76),Z903,Z903⟩,⟨Z1823,(R Z5288 u109 109),Z1823,Z1823⟩,⟨Z2634,(R Z5693 u100 100),Z2634,Z2634⟩,⟨Z3564,(R Z6729 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z6777 u116 116),(R u1 Z13 1)⟩,⟨Z943,(R (R (R Z4878 u12 12) u76 76) u109 109),Z943,Z943⟩,⟨Z1879,(R Z5318 u91 91),Z1879,Z1879⟩,⟨Z2671,Z5714,Z2671,Z2671⟩⟩,⟨⟨Z287,Z3854,Z6955,Z287⟩,⟨Z1105,Z4987,Z1105,Z1105⟩,⟨Z2052,Z5408,Z2052,Z2052⟩,⟨Z2852,Z5815,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),Z4682,(R Z7285 u116 116),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5092 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2244,(R Z5493 u91 91),Z2244,Z2244⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6032,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4804 u12 12) u76 76) u91 91),Z7707,(R u7 Z723 7)⟩,⟨Z1706,(R Z5196 u100 100),Z1706,Z1706⟩,⟨(R u46 Z2469 46),Z5632,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3386,Z6464,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3691,Z6817,(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z978 28),(R (R Z4895 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1925,Z5349,Z1925,Z1925⟩,⟨Z2688,Z5736,Z2688,Z2688⟩⟩,⟨⟨(R u7 Z308 7),Z3886,Z7023,(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z5007,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5438 u91 91),Z2083,Z2083⟩,⟨Z2873,(R Z5833 u109 109),Z2873,Z2873⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4748 u12 12) u76 76),(R Z7466 u116 116),(R Z487 u76 76)⟩,⟨(R u28 Z1395 28),Z5124,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2291 u76 76),(R Z5522 u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 Z3056 121),Z6172,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4826 u12 12) u76 76) u100 100),Z7808,(R u1 Z814 1)⟩,⟨Z1758,(R Z5227 u109 109),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z5657 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,Z6604,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R Z6867 u116 116),(R u65 Z69 65)⟩,⟨Z1008,Z4934,Z1008,Z1008⟩,⟨(R Z1972 u110 110),Z5371,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2766,Z5769,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4026 u12 12) u76 76),Z7065,(R u7 Z335 7)⟩,⟨Z1197,Z5036,Z1197,Z1197⟩,⟨Z2171,(R Z5458 u91 91),Z2171,Z2171⟩,⟨Z2914,Z5852,Z2914,Z2914⟩⟩,⟨⟨Z603,(R (R Z4765 u12 12) u76 76),(R Z7559 u116 116),Z603⟩,⟨(R (R Z1472 u30 30) u61 61),Z5142,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5585,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6252,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z877,(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z7835 u116 116),Z877⟩,⟨Z1803,(R Z5269 u109 109),Z1803,Z1803⟩,⟨(R Z2607 u116 116),(R (R Z5680 u100 100) u109 109),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3524,Z6688,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3806,Z6888,(R Z165 u12 12)⟩,⟨Z1060,(R Z4960 u91 91),Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R Z5390 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2825,(R Z5789 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4322 u91 91) u100 100),(R Z7170 u116 116),(R u71 Z367 71)⟩,⟨Z1222,Z5067,Z1222,Z1222⟩,⟨Z2221,(R Z5477 u91 91),Z2221,Z2221⟩,⟨(R u121 Z2952 121),Z5872,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4787 u12 12) u76 76) u100 100),(R Z7621 u116 116),(R u46 Z661 46)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5169 u109 109),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2423,Z5610,Z2423,Z2423⟩,⟨Z3327,Z6352,Z3327,Z3327⟩⟩,⟨⟨Z907,(R (R Z4861 u12 12) u76 76),Z907,Z907⟩,⟨Z1827,Z5293,Z1827,Z1827⟩,⟨Z2652,(R Z5697 u100 100),Z2652,Z2652⟩,⟨Z3582,Z6742,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z6791 u116 116),(R u1 Z17 1)⟩,⟨Z966,(R (R (R Z4882 u12 12) u76 76) u109 109),Z966,Z966⟩,⟨Z1897,(R Z5322 u91 91),Z1897,Z1897⟩,⟨Z2675,Z5718,Z2675,Z2675⟩⟩,⟨⟨Z291,Z3861,Z6974,Z291⟩,⟨Z1114,(R Z4992 u100 100),Z1114,Z1114⟩,⟨Z2058,Z5417,Z2058,Z2058⟩,⟨Z2856,(R Z5820 u109 109),Z2856,Z2856⟩⟩,⟨⟨Z440,(R (R Z4734 u12 12) u76 76),Z7327,Z440⟩,⟨Z1288,(R Z5099 u91 91),Z1288,Z1288⟩,⟨Z2250,(R Z5497 u91 91),Z2250,Z2250⟩,⟨(R u57 Z3021 57),Z6048,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4808 u12 12) u76 76) u91 91),(R Z7716 u116 116),(R Z780 u12 12)⟩,⟨Z1724,Z5203,Z1724,Z1724⟩,⟨Z2489,Z5637,Z2489,Z2489⟩,⟨Z3415,Z6480,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,Z6832,(R u1 Z38 1)⟩,⟨Z982,(R (R Z4902 u12 12) u76 76),Z982,Z982⟩,⟨Z1937,(R Z5354 u100 100),Z1937,Z1937⟩,⟨Z2692,(R Z5753 u109 109),Z2692,Z2692⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3986 u12 12) u76 76),(R Z7032 u116 116),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5014,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R (R Z5444 u91 91) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2877,(R Z5837 u109 109),Z2877,Z2877⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4752 u12 12) u76 76),Z7483,(R Z492 u76 76)⟩,⟨(R u28 Z1401 28),(R Z5129 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u46 Z2296 46),Z5550,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u28 Z3091 28),Z6192,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4830 u12 12) u76 76) u109 109),(R Z7817 u116 116),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z5240,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2548 121),(R Z5663 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3475,Z6636,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,Z6874,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4939,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1977,Z5376,Z1977,Z1977⟩,⟨Z2771,Z5773,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4038 u12 12) u76 76),Z7114,(R u7 Z339 7)⟩,⟨Z1205,Z5041,Z1205,Z1205⟩,⟨Z2186,(R Z5464 u91 91),Z2186,Z2186⟩,⟨(R Z2928 u128 128),Z5857,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z621,(R (R (R Z4769 u12 12) u76 76) u91 91),Z7583,Z621⟩,⟨(R Z1498 u94 94),Z5148,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5592 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3254,Z6276,Z3254,Z3254⟩⟩,⟨⟨Z887,(R (R (R Z4846 u12 12) u76 76) u100 100),(R Z7846 u116 116),Z887⟩,⟨(R Z1814 u100 100),Z5275,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2612 u116 116),(R (R Z5684 u100 100) u109 109),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3534,(R Z6712 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3824,Z6894,(R Z190 u100 100)⟩,⟨(R Z1072 u69 69),(R Z4964 u91 91),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2018 71),(R Z5394 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,(R Z5793 u109 109),Z2830,Z2830⟩⟩,⟨⟨Z386,(R Z4362 u91 91),(R Z7200 u116 116),Z386⟩,⟨Z1226,(R Z5073 u91 91),Z1226,Z1226⟩,⟨Z2226,(R (R Z5481 u91 91) u109 109),Z2226,Z2226⟩,⟨(R u121 Z2956 121),Z5972,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,(R (R (R Z4791 u12 12) u76 76) u109 109),Z7626,Z680⟩,⟨(R u1 Z1663 1),Z5175,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z5614,Z2432,Z2432⟩,⟨Z3352,Z6392,Z3352,Z3352⟩⟩,⟨⟨Z911,(R (R Z4865 u12 12) u76 76),Z911,Z911⟩,⟨Z1831,Z5304,Z1831,Z1831⟩,⟨Z2658,(R Z5701 u100 100),Z2658,Z2658⟩,⟨Z3589,(R Z6746 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,Z6807,(R u65 Z22 65)⟩,⟨Z970,(R (R Z4886 u12 12) u76 76),Z970,Z970⟩,⟨Z1909,(R Z5332 u109 109),Z1909,Z1909⟩,⟨Z2679,(R Z5728 u109 109),Z2679,Z2679⟩⟩,⟨⟨(R Z295 u69 69),Z3868,Z6987,(R Z295 u69 69)⟩,⟨(R Z1123 u94 94),(R Z4996 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2071,(R Z5430 u91 91),Z2071,Z2071⟩,⟨Z2860,(R Z5824 u109 109),Z2860,Z2860⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4738 u12 12) u76 76),(R Z7381 u116 116),(R Z466 u12 12)⟩,⟨Z1322,(R Z5107 u109 109),Z1322,Z1322⟩,⟨Z2259,(R Z5502 u91 91),Z2259,Z2259⟩,⟨(R u57 Z3031 57),Z6076,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z798,(R (R (R Z4812 u12 12) u76 76) u91 91),(R Z7728 u116 116),Z798⟩,⟨Z1734,(R (R Z5210 u91 91) u100 100),Z1734,Z1734⟩,⟨(R (R Z2504 u110 110) u128 128),Z5641,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3427,Z6504,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z6856,(R u1 Z45 1)⟩,⟨Z986,Z4908,Z986,Z986⟩,⟨Z1956,(R Z5358 u100 100),Z1956,Z1956⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5761 u109 109),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3998 u12 12) u76 76),Z7047,(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5019,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R (R Z5448 u91 91) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2888,Z5842,Z2888,Z2888⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4757 u12 12) u76 76),Z7508,(R Z517 u12 12)⟩,⟨(R u28 Z1409 28),(R Z5133 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u46 Z2304 46),(R Z5563 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6216,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4834 u12 12) u76 76),(R Z7825 u116 116),(R u65 Z851 65)⟩,⟨Z1770,(R (R Z5250 u100 100) u109 109),Z1770,Z1770⟩,⟨Z2560,(R Z5668 u100 100),Z2560,Z2560⟩,⟨Z3500,Z6652,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R Z6879 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1024,Z4945,Z1024,Z1024⟩,⟨(R u7 Z1987 7),Z5380,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2807 126),Z5779,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4171,Z7155,(R u7 Z343 7)⟩,⟨Z1210,Z5051,Z1210,Z1210⟩,⟨Z2194,(R Z5468 u91 91),Z2194,Z2194⟩,⟨(R u57 Z2941 57),Z5862,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R (R Z4775 u12 12) u76 76),Z7608,(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u95 Z1594 95),Z5153,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2404,Z5598,Z2404,Z2404⟩,⟨(R Z3258 u128 128),Z6300,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z895,(R (R Z4850 u12 12) u76 76),Z895,Z895⟩,⟨Z1819,Z5280,Z1819,Z1819⟩,⟨Z2623,(R Z5688 u100 100),Z2623,Z2623⟩,⟨Z3548,Z6718,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,Z6898,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z4976,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2839,Z5798,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z398 1),(R Z4510 u100 100),(R Z7246 u116 116),(R u1 Z398 1)⟩,⟨Z1231,(R Z5080 u109 109),Z1231,Z1231⟩,⟨Z2236,(R (R Z5485 u91 91) u109 109),Z2236,Z2236⟩,⟨(R u121 Z2960 121),Z6004,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4795 u12 12) u76 76),(R Z7632 u116 116),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z5184,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u79 79) u109 109),Z5618,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3359,Z6424,Z3359,Z3359⟩⟩,⟨⟨Z916,(R (R Z4869 u12 12) u76 76),Z916,Z916⟩,⟨Z1835,Z5308,Z1835,Z1835⟩,⟨(R Z2662 u116 116),(R Z5705 u100 100),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3596,Z6756,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z6764,(R u1 Z7 1)⟩,⟨Z940,(R (R Z4875 u12 12) u76 76),Z940,Z940⟩,⟨Z1871,(R Z5314 u91 91),Z1871,Z1871⟩,⟨Z2668,Z5711,Z2668,Z2668⟩⟩,⟨⟨Z268,Z3837,Z6939,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4983 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2042,Z5403,Z2042,Z2042⟩,⟨Z2849,Z5807,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z422 65),Z4610,Z7273,(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5089 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,(R Z5490 u91 91),Z2241,Z2241⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6024 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R Z7671 u116 116),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5190,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2454,(R Z5629 u109 109),Z2454,Z2454⟩,⟨Z3382,(R Z6444 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z6814,(R u65 Z31 65)⟩,⟨(R u28 Z975 28),(R (R Z4891 u12 12) u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1922 u69 69) u109 109),Z5345,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨Z2684,Z5733,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z304 7),Z3883,Z7012,(R u7 Z304 7)⟩,⟨Z1129,(R Z5004 u109 109),Z1129,Z1129⟩,⟨(R Z2079 u100 100),(R (R Z5435 u91 91) u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2866,(R Z5830 u109 109),Z2866,Z2866⟩⟩,⟨⟨Z484,(R (R Z4744 u12 12) u76 76),Z7461,Z484⟩,⟨(R u28 Z1343 28),Z5117,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2280,Z5511,Z2280,Z2280⟩,⟨(R u121 Z3046 121),Z6124,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4818 u12 12) u76 76) u109 109),(R Z7801 u116 116),(R (R Z806 u76 76) u79 79)⟩,⟨Z1755,(R Z5216 u91 91),Z1755,Z1755⟩,⟨(R u57 Z2518 57),(R Z5653 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,Z6524,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,Z6864,(R u65 Z66 65)⟩,⟨Z997,(R Z4922 u91 91),Z997,Z997⟩,⟨Z1966,(R Z5365 u109 109),Z1966,Z1966⟩,⟨Z2758,(R Z5766 u109 109),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4014 u12 12) u76 76),Z7061,(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5033 u109 109),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R Z2160 u58 58),(R Z5454 u91 91),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5849,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R Z4762 u12 12) u76 76),(R Z7544 u116 116),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1464,Z5138,Z1464,Z1464⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5580,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R u126 Z3204 126),Z6240,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z864,(R (R (R Z4839 u12 12) u76 76) u100 100),(R Z7830 u116 116),Z864⟩,⟨Z1790,(R Z5260 u109 109),Z1790,Z1790⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5673 u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3517,Z6672,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3801,Z6885,(R Z162 u12 12)⟩,⟨Z1049,(R Z4957 u91 91),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z5387,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),Z5786,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4249,(R Z7165 u116 116),(R u71 Z364 71)⟩,⟨Z1219,Z5063,Z1219,Z1219⟩,⟨Z2216,(R (R Z5473 u91 91) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2949 121),Z5868,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z653,(R (R Z4782 u12 12) u76 76),Z7615,Z653⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R Z5165 u109 109),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2417,Z5607,Z2417,Z2417⟩,⟨Z3322,Z6332,Z3322,Z3322⟩⟩,⟨⟨Z904,(R (R Z4857 u12 12) u76 76),Z904,Z904⟩,⟨Z1824,(R Z5289 u109 109),Z1824,Z1824⟩,⟨Z2635,(R Z5694 u100 100),Z2635,Z2635⟩,⟨Z3566,Z6731,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z6780,(R u1 Z14 1)⟩,⟨Z947,(R (R (R Z4879 u12 12) u76 76) u109 109),Z947,Z947⟩,⟨Z1893,(R (R Z5319 u91 91) u109 109),Z1893,Z1893⟩,⟨Z2672,Z5715,Z2672,Z2672⟩⟩,⟨⟨Z288,Z3858,(R Z6957 u116 116),Z288⟩,⟨Z1106,Z4989,Z1106,Z1106⟩,⟨Z2053,Z5409,Z2053,Z2053⟩,⟨Z2853,(R Z5817 u109 109),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z430 65),Z4698,(R Z7288 u116 116),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5094 u91 91) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z5494 u91 91),Z2245,Z2245⟩,⟨Z3018,Z6036,Z3018,Z3018⟩⟩,⟨⟨Z758,(R (R (R (R Z4805 u12 12) u76 76) u91 91) u109 109),(R Z7710 u116 116),Z758⟩,⟨Z1712,Z5198,Z1712,Z1712⟩,⟨Z2472,Z5633,Z2472,Z2472⟩,⟨Z3388,Z6468,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z6824,Z35⟩,⟨(R u28 Z979 28),(R (R Z4899 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1928,Z5350,Z1928,Z1928⟩,⟨Z2689,Z5737,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3974 u12 12) u76 76),(R Z7029 u116 116),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z5009,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5440 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2874,(R Z5834 u109 109),Z2874,Z2874⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4749 u12 12) u76 76),Z7470,(R Z488 u76 76)⟩,⟨(R u28 Z1396 28),Z5125,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5543 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z3058 121),Z6180,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4827 u12 12) u76 76),(R Z7810 u116 116),(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),Z5230,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2542 121),(R Z5658 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,Z6620,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,Z6868,(R u65 Z70 65)⟩,⟨(R Z1017 u92 92),Z4935,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1974 u110 110),Z5373,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2767,Z5770,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4027 u12 12) u76 76),Z7078,(R u7 Z336 7)⟩,⟨Z1198,Z5038,Z1198,Z1198⟩,⟨Z2177,(R Z5459 u91 91),Z2177,Z2177⟩,⟨Z2920,Z5854,Z2920,Z2920⟩⟩,⟨⟨Z609,(R (R Z4766 u12 12) u76 76),(R Z7562 u116 116),Z609⟩,⟨(R u95 Z1484 95),Z5143,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5588 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6264,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z879,(R (R (R Z4843 u12 12) u76 76) u100 100),(R Z7838 u116 116),Z879⟩,⟨Z1805,Z5270,Z1805,Z1805⟩,⟨(R Z2608 u116 116),(R (R Z5681 u100 100) u109 109),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3527,Z6692,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3818,Z6889,(R Z166 u12 12)⟩,⟨Z1064,(R Z4961 u91 91),Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R Z5391 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2826,(R Z5790 u109 109),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),(R Z4330 u91 91),Z7181,(R u71 Z368 71)⟩,⟨Z1223,Z5068,Z1223,Z1223⟩,⟨Z2222,(R Z5478 u91 91),Z2222,Z2222⟩,⟨(R u121 Z2953 121),Z5956,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z663,(R (R Z4788 u12 12) u76 76),Z7623,Z663⟩,⟨(R u95 Z1640 95),(R Z5170 u109 109),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2425,Z5611,Z2425,Z2425⟩,⟨Z3328,Z6356,Z3328,Z3328⟩⟩,⟨⟨Z908,(R (R Z4862 u12 12) u76 76),Z908,Z908⟩,⟨Z1828,Z5294,Z1828,Z1828⟩,⟨Z2655,(R Z5698 u100 100),Z2655,Z2655⟩,⟨Z3583,Z6743,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z6793,(R u1 Z18 1)⟩,⟨(R Z967 u91 91),(R (R Z4883 u12 12) u76 76),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1898,(R Z5325 u91 91),Z1898,Z1898⟩,⟨Z2676,(R Z5725 u109 109),Z2676,Z2676⟩⟩,⟨⟨Z292,Z3862,Z6977,Z292⟩,⟨Z1115,(R Z4993 u100 100),Z1115,Z1115⟩,⟨Z2059,(R Z5418 u91 91),Z2059,Z2059⟩,⟨Z2857,(R Z5821 u109 109),Z2857,Z2857⟩⟩,⟨⟨Z459,(R (R Z4735 u12 12) u76 76),Z7370,Z459⟩,⟨(R u28 Z1290 28),(R Z5100 u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2253,(R Z5498 u91 91),Z2253,Z2253⟩,⟨(R u57 Z3022 57),Z6052,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z782,(R (R (R Z4809 u12 12) u76 76) u91 91),Z7723,Z782⟩,⟨Z1726,Z5206,Z1726,Z1726⟩,⟨Z2498,Z5638,Z2498,Z2498⟩,⟨Z3422,Z6484,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,Z6834,(R u1 Z39 1)⟩,⟨Z983,(R (R Z4903 u12 12) u76 76),Z983,Z983⟩,⟨Z1951,(R (R Z5355 u100 100) u109 109),Z1951,Z1951⟩,⟨Z2719,Z5754,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3987 u12 12) u76 76),(R Z7036 u116 116),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5016,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R (R Z5445 u91 91) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,Z5838,Z2878,Z2878⟩⟩,⟨⟨Z493,(R (R (R Z4753 u12 12) u76 76) u91 91),(R Z7484 u116 116),Z493⟩,⟨(R u28 Z1403 28),(R (R Z5130 u100 100) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u46 Z2297 46),(R Z5559 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6204,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4831 u12 12) u76 76),Z7819,(R u65 Z845 65)⟩,⟨Z1763,Z5241,Z1763,Z1763⟩,⟨(R u121 Z2550 121),(R (R Z5664 u100 100) u109 109),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3489,Z6640,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R Z6876 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4940 u100 100),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z5377,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2800 126),Z5775,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4039 u12 12) u76 76),Z7124,(R u7 Z340 7)⟩,⟨Z1207,Z5044,Z1207,Z1207⟩,⟨(R Z2187 u110 110),(R (R Z5465 u91 91) u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2929 u116 116) u128 128),Z5858,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z624,(R (R Z4771 u12 12) u76 76),(R Z7586 u116 116),Z624⟩,⟨(R u95 Z1581 95),(R Z5149 u109 109),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u46 Z2370 46),(R Z5593 u100 100),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u95 Z3255 95),Z6284,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z888,(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z7848 u116 116),Z888⟩,⟨(R Z1815 u100 100),Z5276,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2613,(R (R Z5685 u100 100) u109 109),Z2613,Z2613⟩,⟨Z3545,Z6713,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3825,Z6895,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1073 u69 69),(R Z4965 u91 91),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2019 71),(R Z5395 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2833,(R Z5795 u109 109),Z2833,Z2833⟩⟩,⟨⟨Z387,Z4462,(R Z7225 u116 116),Z387⟩,⟨Z1227,Z5075,Z1227,Z1227⟩,⟨Z2232,(R (R Z5482 u91 91) u109 109),Z2232,Z2232⟩,⟨(R u121 Z2957 121),Z5980,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z683,(R (R Z4792 u12 12) u76 76),(R Z7628 u116 116),Z683⟩,⟨(R u1 Z1666 1),Z5178,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2433,Z5615,Z2433,Z2433⟩,⟨Z3353,Z6400,Z3353,Z3353⟩⟩,⟨⟨Z912,(R (R Z4866 u12 12) u76 76),Z912,Z912⟩,⟨Z1832,Z5305,Z1832,Z1832⟩,⟨Z2659,(R Z5702 u100 100),Z2659,Z2659⟩,⟨Z3591,Z6748,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z6810,(R u65 Z23 65)⟩,⟨Z971,(R (R Z4887 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1918 u109 109),Z5335,(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨Z2680,(R Z5729 u109 109),Z2680,Z2680⟩⟩,⟨⟨(R Z296 u69 69),Z3875,Z6988,(R Z296 u69 69)⟩,⟨(R Z1124 u94 94),(R Z4997 u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2072,(R (R Z5431 u91 91) u100 100),Z2072,Z2072⟩,⟨Z2862,(R Z5826 u109 109),Z2862,Z2862⟩⟩,⟨⟨Z472,(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z7390 u116 116),Z472⟩,⟨(R (R Z1336 u92 92) u94 94),Z5110,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2267 u12 12),(R Z5503 u91 91),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z3032 57),Z6080,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z799,(R (R Z4813 u12 12) u76 76),Z7729,Z799⟩,⟨Z1735,(R Z5212 u91 91),Z1735,Z1735⟩,⟨(R Z2505 u128 128),Z5642,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3428,Z6508,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,Z6857,(R u65 Z62 65)⟩,⟨(R u28 Z987 28),Z4910,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1957,(R Z5359 u100 100),Z1957,Z1957⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5762 u109 109),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3999 u12 12) u76 76),Z7048,(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5029 u109 109),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2131 u109 109),(R (R Z5449 u91 91) u100 100),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2897,Z5843,Z2897,Z2897⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4758 u12 12) u76 76),(R Z7510 u116 116),(R Z518 u12 12)⟩,⟨(R u28 Z1412 28),(R Z5134 u100 100),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2310,(R Z5565 u109 109),Z2310,Z2310⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6224,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4835 u12 12) u76 76),Z7826,(R u65 Z853 65)⟩,⟨Z1773,(R Z5251 u100 100),Z1773,Z1773⟩,⟨Z2576,(R Z5669 u100 100),Z2576,Z2576⟩,⟨Z3501,Z6656,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3793,(R Z6881 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z4953 u91 91),Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5381,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2809 126),Z5782,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4177,(R Z7156 u116 116),(R u7 Z344 7)⟩,⟨Z1212,Z5052,Z1212,Z1212⟩,⟨Z2198,(R Z5469 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z5863,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z4776 u12 12) u76 76) u109 109),Z7609,(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u95 (R (R Z1600 u79 79) u91 91) 95),Z5154,(R u95 (R (R Z1600 u79 79) u91 91) 95),(R u95 (R (R Z1600 u79 79) u91 91) 95)⟩,⟨Z2405,(R Z5600 u109 109),Z2405,Z2405⟩,⟨Z3318,Z6304,Z3318,Z3318⟩⟩,⟨⟨Z897,(R (R (R Z4851 u12 12) u76 76) u109 109),Z897,Z897⟩,⟨Z1820,(R Z5285 u109 109),Z1820,Z1820⟩,⟨Z2626,(R Z5689 u100 100),Z2626,Z2626⟩,⟨Z3550,Z6723,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R Z6899 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z4978,Z1077,Z1077⟩,⟨Z2024,Z5399,Z2024,Z2024⟩,⟨Z2842,Z5799,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z405 1),Z4526,Z7265,(R u1 Z405 1)⟩,⟨Z1232,Z5081,Z1232,Z1232⟩,⟨Z2237,(R (R Z5486 u91 91) u109 109),Z2237,Z2237⟩,⟨(R u121 Z2961 121),Z6008,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4796 u12 12) u76 76),Z7639,(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z5185,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5625 u109 109),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3372,Z6428,Z3372,Z3372⟩⟩,⟨⟨Z917,(R (R Z4870 u12 12) u76 76),Z917,Z917⟩,⟨Z1836,Z5309,Z1836,Z1836⟩,⟨(R Z2663 u116 116),(R Z5706 u100 100),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3613,Z6757,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39197 ok39197)
