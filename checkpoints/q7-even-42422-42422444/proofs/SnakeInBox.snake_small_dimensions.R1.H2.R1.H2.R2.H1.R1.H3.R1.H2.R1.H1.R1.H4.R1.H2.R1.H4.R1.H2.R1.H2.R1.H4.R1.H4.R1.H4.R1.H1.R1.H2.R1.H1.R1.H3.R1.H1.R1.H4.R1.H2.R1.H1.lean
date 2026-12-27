import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s40481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 1044957172092092478) (lf 57349)) (node (lf 15637815465) (lf 819749698234925100) (lf 15637815465) (lf 15637815465)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 5534689831825006821388) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731785) (lf 7822338305145354944536) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833321) (lf 7822257255745224917044) (lf 132503030833321) (lf 132503030833321)) (node (lf 8191327264458147414166) (lf 1144039663368699980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 7674521155976508391444) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797321) (lf 837755300651417628) (lf 2214797321) (lf 2214797321)) (node (lf 104466155454634) (lf 8043618185729653817398) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034719) (lf 8486511200076538052698) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277079) (lf 8781505945485701529622) (lf 3277079) (lf 3277079))) (node (node (lf 12819112095) (lf 810740299956912168) (lf 12819112095) (lf 12819112095)) (node (lf 5973352517) (lf 125356808634426) (lf 5973352517) (lf 5973352517)) (node (lf 61029808365607) (lf 936857582399258694) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 8781623044573571514400) (lf 3375445) (lf 3375445)))) (node (node (node (lf 581639) (lf 983047) (lf 1044946177512521798) (lf 581639)) (node (lf 128655344124075) (lf 11543707692) (lf 128655344124075) (lf 128655344124075)) (node (lf 1080987069898653840) (lf 128657893703776) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9372026984762366017742) (lf 6493929530858903093260) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7674638256168252833928) (lf 981868289704280088) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102266796671155) (lf 17047126068) (lf 102266796671155) (lf 102266796671155)) (node (lf 6510288981) (lf 8265123246295321624660) (lf 6510288981) (lf 6510288981)) (node (lf 1007709) (lf 7010555462912068419604) (lf 1007709) (lf 1007709))) (node (node (lf 972861642219094152) (lf 8633995046589074866204) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11732412989545260630046) (lf 17047142454) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612319) (lf 139652607443034) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 1044953870872805398) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164750401552) (lf 8633913988392851816488) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129206509478091) (lf 954865383637680186) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143526567) (lf 7969660047360073564168) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 7969930279830390702118) (lf 3318163) (lf 3318163)))) (node (node (node (lf 80999653353768227677749252) (lf 8855211858086892765208) (lf 1044953874765119568) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1144030865128063020) (lf 4228259887) (lf 4228259887)) (node (lf 102762974708232082422267924) (lf 16107110512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194289) (lf 7969714092754625363980) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136348821) (lf 7822176177757792567324) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8043744285419708792884) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905638552) (lf 8634112170965712289876) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1148553160883421374) (lf 8191327227616722354196) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 1859781) (lf 8634031089679745056822) (lf 1859781) (lf 1859781)) (node (lf 12986944728738600452128) (lf 1053967665184194660) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391797) (lf 1044953871141240858) (lf 3391797) (lf 3391797))) (node (node (lf 15369412777) (lf 8855355982071061905448) (lf 15369412777) (lf 15369412777)) (node (lf 100344827939109294114947084) (lf 8855464078357723643962) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582820) (lf 7305658325498614562824) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359083) (lf 1044953872214982698) (lf 3359083) (lf 3359083)))) (node (node (node (lf 385055) (lf 8855256894083166552088) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 8855464070661142249516) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 1144031966787190860) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 811059) (lf 7969885229540465754124) (lf 811059) (lf 811059))) (node (node (lf 117658348617879) (lf 8855247889082935050268) (lf 117658348617879) (lf 117658348617879)) (node (lf 3557105689) (lf 8634103146174271488052) (lf 3557105689) (lf 3557105689)) (node (lf 122060489179290) (lf 1008923972329013334) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178765) (lf 6494019608349008805910) (lf 3178765) (lf 3178765))) (node (node (lf 87971467575444) (lf 8855473069064303984668) (lf 87971467575444) (lf 87971467575444)) (node (lf 125908377247941) (lf 1144037462869016630) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 720652914447876108) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 7674728328156437577760) (lf 3211591) (lf 3211591))) (node (node (lf 126455515512999) (lf 1053934679835361320) (lf 126455515512999) (lf 126455515512999)) (node (lf 5302214727) (lf 125358016593996) (lf 5302214727) (lf 5302214727)) (node (lf 129207784521898) (lf 7305793433487435923464) (lf 129207784521898) (lf 129207784521898)) (node (lf 3424627) (lf 1044953872617635888) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 8781541999571487998020) (lf 155659)) (node (lf 1400875) (lf 8633913990591875072044) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 131955757547606) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 6272559594774731063308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436088337) (lf 918817894920978456) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328744) (lf 8855274923874838855732) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798001593970114710) (lf 1144040762880344140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 7231817312605183361044) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 119857237147676) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124085) (lf 837769594302578742) (lf 4094124085) (lf 4094124085)) (node (lf 12913153249393488019486) (lf 1144037465284935770) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195163) (lf 7969876227838769135638) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 7896026211044618059816) (lf 14966579355) (lf 14966579355)) (node (lf 1477229061658427460) (lf 12483231802) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 13208400242012121219110) (lf 127557308473424) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 7969786164642314584102) (lf 3490133) (lf 3490133)))) (node (node (node (lf 92919001391241) (lf 125352379449355) (lf 1044949476047454278) (lf 92919001391241)) (node (lf 59926672416811) (lf 8412634126500250615852) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107619411) (lf 126459138850916) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762097385646) (lf 7674521151578461880332) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1220629) (lf 1008889887468552216) (lf 1220629) (lf 1220629)) (node (lf 12148170901) (lf 8855355988668131672116) (lf 12148170901) (lf 12148170901)) (node (lf 5973385241) (lf 981901275053113428) (lf 5973385241) (lf 5973385241)) (node (lf 892989) (lf 7969786154746709934100) (lf 892989) (lf 892989))) (node (node (lf 50031738724379) (lf 8265096193911231774748) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551866543) (lf 8265060179407863906358) (lf 140200551866543) (lf 140200551866543)) (node (lf 8265145767599913156766) (lf 1144039664710877280) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195179) (lf 7305631313796454940698) (lf 3195179) (lf 3195179))) (node (node (lf 88521223381137) (lf 116559507521576) (lf 88521223381137) (lf 88521223381137)) (node (lf 14698537163) (lf 8855401027962940342330) (lf 14698537163) (lf 14698537163)) (node (lf 131407143297191) (lf 7305586267904576503816) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 7231916403891613597738) (lf 3440993) (lf 3440993)))) (node (node (node (lf 95118293082253) (lf 7896017195049270280216) (lf 1044957173836922968) (lf 95118293082253)) (node (lf 7449468971) (lf 1144031964639707180) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 8043735291414593568844) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 7305676342096147333132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 116560313417877) (lf 1144006674798149660) (lf 116560313417877) (lf 116560313417877)) (node (lf 855784546461073558) (lf 8265123228703135580212) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 8855491114249139077204) (lf 1794139) (lf 1794139)) (node (lf 17047617760) (lf 6493974572352735019030) (lf 17047617760) (lf 17047617760))) (node (node (lf 33537051025429) (lf 1144034162589253660) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728715) (lf 8486466144289054965814) (lf 1728715) (lf 1728715)) (node (lf 123710025179297) (lf 139653278531684) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277113) (lf 1044928582776078368) (lf 3277113) (lf 3277113))) (node (node (lf 15302295720) (lf 8265096200508301541416) (lf 15302295720) (lf 15302295720)) (node (lf 114912724082829) (lf 1035930176930496570) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957033566376) (lf 7969759126551875895304) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506539) (lf 7969849220534656024624) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1302673) (lf 837753101628162072) (lf 1302673) (lf 1302673)) (node (lf 62125695688749) (lf 8855491092258906521644) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 8855419052257054507084) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 7969930265536739541004) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 100066027552796) (lf 1253401) (lf 1253401)) (node (lf 1405152774043533336) (lf 8634112153373526245428) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6241869909) (lf 8855464093750886432854) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 7010555464011580047382) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 1144042958682406940) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854511622) (lf 1144039661892304950) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1876195) (lf 972865488294707232) (lf 1876195) (lf 1876195)) (node (lf 3342663) (lf 8781532972581023940640) (lf 3342663) (lf 3342663))) (node (node (lf 1384489) (lf 7527082324569524437036) (lf 1384489) (lf 1384489)) (node (lf 7449731143) (lf 13691191372) (lf 7449731143) (lf 7449731143)) (node (lf 7315742797) (lf 1044942874816839688) (lf 7315742797) (lf 7315742797)) (node (lf 3375481) (lf 7305793463174249873470) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 872488965) (lf 1080956277062172683) (lf 1044949475913236548) (lf 872488965)) (node (lf 102816082665643) (lf 116559775957036) (lf 102816082665643) (lf 102816082665643)) (node (lf 132505178595533) (lf 125358956118106) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058031) (lf 7305577262904345001996) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 954846691940007960) (lf 11879456909) (lf 11879456909)) (node (lf 1080961228892078224) (lf 117659824472116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882133) (lf 1080976068808933452) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 7305631310497920057364) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307280507017) (lf 128653330300956) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 117659958689846) (lf 4094074909) (lf 4094074909)) (node (lf 123710025195679) (lf 1144039664308224090) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 7969885235038023893014) (lf 3178785) (lf 3178785))) (node (node (lf 8191210140627843104918) (lf 819747499211669544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 8633995063081749282874) (lf 1663051) (lf 1663051)) (node (lf 128108608643239) (lf 5682227753418909384712) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 1044939578295173158) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11275534473) (lf 7895909108658213191704) (lf 8781623065464292442182) (lf 11275534473)) (node (lf 11068532865973856059404) (lf 1144026467081486380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14698602707) (lf 17047519332) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662171728) (lf 7231817308207136849932) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 46732801155093) (lf 1035911485232824344) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309015) (lf 8043735278220454035508) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769369) (lf 8634085149367948017748) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783935) (lf 7674737328758622568468) (lf 17114783935) (lf 17114783935))) (node (node (lf 120407194837147) (lf 8855392004271011168284) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 8855355989767643299894) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9371950412022486253726) (lf 1053965466160939104) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457325) (lf 7969786158045244817434) (lf 3457325) (lf 3457325))) (node (node (lf 725166411895472272) (lf 125355600674856) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1679437) (lf 8412697184591615311930) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 5903651732698609958920) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391845) (lf 7969876238833885413418) (lf 3391845) (lf 3391845)))) (node (node (node (lf 94568470151309) (lf 810731503863889944) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702699) (lf 8855419034664868462636) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 8634031101774372962380) (lf 117112082825364) (lf 117112082825364)) (node (lf 958547) (lf 7305703363693911605260) (lf 958547) (lf 958547))) (node (node (lf 84022336846697872777953286) (lf 774704905868115996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220062870) (lf 8855419039062914973748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357895706) (lf 1144046260975435860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 7969714098252183502870) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 8855446047466539712540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5704884293) (lf 8265123229802647207990) (lf 5704884293) (lf 5704884293)) (node (lf 15101272273) (lf 139653412749414) (lf 15101272273) (lf 15101272273)) (node (lf 3506491) (lf 7305703374689027883040) (lf 3506491) (lf 3506491))) (node (node (lf 88858040197222780681601030) (lf 963862687287787560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968260748) (lf 1144042960695672890) (lf 114362968260748) (lf 114362968260748)) (node (lf 109412288176133265261609002) (lf 7674638242969750470664) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375473) (lf 7674737344151785357360) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1695903) (lf 119856968712216) (lf 1695903) (lf 1695903)) (node (lf 11215841098488869093392) (lf 1144046258291081260) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 8486511192379956658252) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255098540210) (lf 8191327223218675843084) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214797335) (lf 8043600157037493141532) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 1053941276905127988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321741) (lf 1035945570093285462) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 7969786155846221561878) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 94569274638376) (lf 6375612447) (lf 6375612447)) (node (lf 127008023109831) (lf 1080963974181027894) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 936839990213214246) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 1044943975939096608) (lf 3195211) (lf 3195211))) (node (node (lf 3288670217) (lf 1144013272941756460) (lf 3288670217) (lf 3288670217)) (node (lf 14966989007) (lf 123159530176596) (lf 14966989007) (lf 14966989007)) (node (lf 7584194605) (lf 7674755336560062316552) (lf 7584194605) (lf 7584194605)) (node (lf 3473785) (lf 7674737351848366751806) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 4630618117) (lf 139650056749063) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 102266259734699) (lf 125355869110316) (lf 102266259734699) (lf 102266259734699)) (node (lf 1080987069898670284) (lf 14630715482) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 140203773485263) (lf 8191020978444014092300) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940553) (lf 8634040080386325397528) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 126455917625396) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 8634040113371674230868) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007723) (lf 6494019607249497178132) (lf 1007723) (lf 1007723))) (node (node (lf 119307817394313) (lf 7822338307344378200092) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576148511) (lf 126456051843126) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099727) (lf 8855491117547673960538) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293473) (lf 7969930271034297679894) (lf 3293473) (lf 3293473))) (node (node (lf 53328528777233) (lf 7896044225443127574568) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385855918090) (lf 8043735281518988918842) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805324288199) (lf 7674476113383164837896) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473755) (lf 7969876236634862157862) (lf 3473755) (lf 3473755)))) (node (node (node (lf 352267) (lf 94568200896536) (lf 1044949476315889738) (lf 352267)) (node (lf 96768634470540) (lf 8486457131592242069548) (lf 96768634470540) (lf 96768634470540)) (node (lf 46734814781461) (lf 17047535718) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 1044919785340747788) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980840614172431630340) (lf 1144046256948903960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65425170161687) (lf 8634031088580233429044) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709622509721) (lf 8634103163766457532500) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310388959) (lf 1044946174157078548) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 119857371906203) (lf 8855401011470265925660) (lf 119857371906203) (lf 119857371906203)) (node (lf 1144019320927797406) (lf 8043735279319965663286) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332689952801) (lf 8855473108646722584676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 7969885237237047148570) (lf 3244337) (lf 3244337))) (node (node (lf 1008894837687255184) (lf 11275272232) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 51132458688525) (lf 8634085135074296856634) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404901) (lf 7674566185375712411656) (lf 132506789404901) (lf 132506789404901)) (node (lf 3359079) (lf 1044943976610185258) (lf 3359079) (lf 3359079)))) (node (node (node (lf 253969) (lf 8264961083723387158552) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 8855446056262632734764) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 8043744298613848326220) (lf 48934106488855) (lf 48934106488855)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899))) (node (node (lf 118208171548823) (lf 8264952078723155656732) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120623157) (lf 8634085131775761973300) (lf 8120623157) (lf 8120623157)) (node (lf 122610245001371) (lf 1144034166481567830) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 8855464061865049227292) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412128261) (lf 8412724203990356328502) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976446263456) (lf 139654083838064) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309887) (lf 7305766425083811184672) (lf 3309887) (lf 3309887))) (node (node (lf 127005338443943) (lf 8855446054063609479208) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436465227) (lf 116561923440716) (lf 5436465227) (lf 5436465227)) (node (lf 131407411765419) (lf 7305766411889671651336) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 7969930285327948841008) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1140957193) (lf 128653061865496) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526761) (lf 8264961099116549947444) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976533143) (lf 8486529206778466173004) (lf 122609976533143) (lf 122609976533143)) (node (lf 958517) (lf 5903633724897170210836) (lf 958517) (lf 958517))) (node (node (lf 18143619751945) (lf 819740902141902876) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 139650057306164) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241755165) (lf 1144042962574721110) (lf 6241755165) (lf 6241755165)) (node (lf 3227925) (lf 7453340372176197894166) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 8412490009113151242280) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 116560715481146) (lf 4765294601) (lf 4765294601)) (node (lf 1603345246266892356) (lf 936845487771353136) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3440973) (lf 8191291205416773091360) (lf 3440973) (lf 3440973))) (node (node (lf 97318121824393) (lf 8264961094718503436332) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714443) (lf 131955623329876) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 8191327221019652587528) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 1044949475510583358) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 7674737355146901635140) (lf 90117)) (node (lf 15637749897) (lf 1144014372453400620) (lf 15637749897) (lf 15637749897)) (node (lf 6510223439) (lf 125358687682646) (lf 6510223439) (lf 6510223439)) (node (lf 13503521126143398363182) (lf 5682263784414951669772) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 3288473609) (lf 7896125281440327368728) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 8264979113515059462196) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 8634112166567665778764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 7969669061156398088212) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 112160655638556) (lf 5972959257) (lf 5972959257)) (node (lf 104466155454618) (lf 8264979114614571089974) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001999) (lf 8634085152666482901082) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293463) (lf 7305793441184017317910) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 6863008542915004121128) (lf 14966595743) (lf 14966595743)) (node (lf 5436383241) (lf 126456320278586) (lf 5436383241) (lf 5436383241)) (node (lf 56631493189671) (lf 972886379418288198) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 1044957170078826528) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 983051) (lf 8781560015069509140550) (lf 1122313)) (node (lf 1417261) (lf 17047060524) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 131956428636256) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 7231799293808627335180) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 1144034162320818200) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 7822338320538517733428) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 8412697198885266473044) (lf 66526963769429) (lf 66526963769429)) (node (lf 958557) (lf 7231916391796985692180) (lf 958557) (lf 958557))) (node (node (lf 972865490711134344) (lf 918820093944234012) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911309487) (lf 7822338321638029361206) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202699579599) (lf 8634103170363527299168) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309863) (lf 8781623039076013375510) (lf 3309863) (lf 3309863))) (node (node (lf 88521357631641) (lf 8855274917277769089064) (lf 88521357631641) (lf 88521357631641)) (node (lf 14698520779) (lf 1144030866067587130) (lf 14698520779) (lf 14698520779)) (node (lf 127008828350631) (lf 1044916486537379848) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342687) (lf 1044949473899970598) (lf 3342687) (lf 3342687)))) (node (node (node (lf 81000833945388945089052676) (lf 1144008873553002520) (lf 8781623070961850581072) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 8412679162496524402732) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 17047617648) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507191877809) (lf 1044923083875680268) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966516727957) (lf 8043537106642709839900) (lf 98966516727957) (lf 98966516727957)) (node (lf 135802505322663) (lf 8265105214304626065460) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311374647448) (lf 8855473099850629562452) (lf 119311374647448) (lf 119311374647448)) (node (lf 2089201) (lf 1044953870738587668) (lf 2089201) (lf 2089201))) (node (node (lf 18143888236557) (lf 8634058096983858167836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663175) (lf 954863184614424630) (lf 1663175) (lf 1663175)) (node (lf 12986944727638820388896) (lf 1144042963514245220) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424565) (lf 1044957169676173338) (lf 3424565) (lf 3424565))) (node (node (lf 15369412781) (lf 918826691014000680) (lf 15369412781) (lf 15369412781)) (node (lf 100344827939107644646129676) (lf 1026922977675739194) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110461608) (lf 7674593206973476683784) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391851) (lf 8781623050071129653290) (lf 3391851) (lf 3391851)))) (node (node (node (lf 647199) (lf 819738703118647320) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 1026915281094344748) (lf 16040583343) (lf 16040583343)) (node (lf 122610110882003) (lf 8265123241897275113548) (lf 122610110882003) (lf 122610110882003)) (node (lf 111830139851395718072385586) (lf 1044943974596919308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117659959230615) (lf 810733702887145500) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120606761) (lf 8855464075059188760628) (lf 8120606761) (lf 8120606761)) (node (lf 120410617757850) (lf 1144037465016500310) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195149) (lf 7305676347593705472022) (lf 3195149) (lf 3195149))) (node (node (lf 87971467575436) (lf 1035913684256079900) (lf 87971467575436) (lf 87971467575436)) (node (lf 125358554316997) (lf 8486529194683838267446) (lf 125358554316997) (lf 125358554316997)) (node (lf 6913024035) (lf 936825696562053132) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 7969876233336327274528) (lf 3227975) (lf 3227975))) (node (node (lf 126456052383911) (lf 1080956277599633448) (lf 126456052383911) (lf 126456052383911)) (node (lf 6375989323) (lf 126457528238156) (lf 6375989323) (lf 6375989323)) (node (lf 1071985919098699946) (lf 7453367386077380771848) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3473779) (lf 8781623053369664536624) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286731) (lf 1008889885857349639) (lf 7969903274725300846660) (lf 286731)) (node (lf 58827831877675) (lf 8855274919476792344620) (lf 58827831877675) (lf 58827831877675)) (node (lf 7584096337) (lf 14362280022) (lf 7584096337) (lf 7584096337)) (node (lf 132507192090831) (lf 6493920523659648335884) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219409) (lf 1144026465739309080) (lf 5436219409) (lf 5436219409)) (node (lf 8855234388183685070992) (lf 837768494790950964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777753) (lf 8855491109851092566092) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 7305604288900155785236) (lf 17114783959) (lf 17114783959))) (node (node (lf 119307280507029) (lf 123155772080156) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124077) (lf 1144016572147777590) (lf 4094124077) (lf 4094124077)) (node (lf 12913148743045081579550) (lf 8486529214475047567450) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440925) (lf 1044942875756363798) (lf 3440925) (lf 3440925))) (node (node (lf 12819095703) (lf 8264961092519480180776) (lf 12819095703) (lf 12819095703)) (node (lf 1477229060987322376) (lf 17047175226) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 13208400238163494748198) (lf 1071971068778758224) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539285) (lf 1044931881713664038) (lf 3539285) (lf 3539285)))) (node (node (node (lf 92369178460297) (lf 131949449314315) (lf 8781587036667273412678) (lf 92369178460297)) (node (lf 33538393350157) (lf 8633995055385167888428) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 128658162139236) (lf 14430150867) (lf 14430150867)) (node (lf 9372022478413690945710) (lf 7969669056758351577100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 46731190509587) (lf 1144037460855750680) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148162708) (lf 918833288083767348) (lf 12148162708) (lf 12148162708)) (node (lf 66526426865689) (lf 1144034166347350100) (lf 66526426865689) (lf 66526426865689)) (node (lf 761917) (lf 8781442893991406600212) (lf 761917) (lf 761917))) (node (node (lf 50031738740763) (lf 8412670146501176623132) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200551866527) (lf 8412634131997808754742) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161194654) (lf 1035951067651424352) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244331) (lf 7674566195271317061658) (lf 3244331) (lf 3244331))) (node (node (lf 123705863938201) (lf 117659019165736) (lf 123705863938201) (lf 123705863938201)) (node (lf 15772278987) (lf 963872582892437562) (lf 15772278987) (lf 15772278987)) (node (lf 135805189808295) (lf 7674521149379438624776) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 7305703380186586021930) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112710479126669) (lf 8043591147639215128600) (lf 8781650096957661364312) (lf 112710479126669)) (node (lf 4228243495) (lf 8265123224305089069100) (lf 4228243495) (lf 4228243495)) (node (lf 118761551708356) (lf 8265096220299510841420) (lf 118761551708356) (lf 118761551708356)) (node (lf 16174948529) (lf 8781415867995595816972) (lf 16174948529) (lf 16174948529))) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 8412697181293080428596) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232909840411) (lf 1053958869091172436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 7231844335302459260950) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 8412724189696705167388) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859787) (lf 8855401025763917086774) (lf 1859787) (lf 1859787)) (node (lf 15101321425) (lf 1053968764695822438) (lf 15101321425) (lf 15101321425)) (node (lf 3309881) (lf 8781415878990712094752) (lf 3309881) (lf 3309881))) (node (node (lf 15302295724) (lf 954855488033030184) (lf 15302295724) (lf 15302295724)) (node (lf 112713566560397) (lf 1144040761672384570) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 1044928581165465608) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 7305793455477668479024) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1433745) (lf 112160387203096) (lf 1433745) (lf 1433745)) (node (lf 62125695688745) (lf 1053936878858616876) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653084887) (lf 981896877006602316) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 8191291194421656813580) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 7527091322972686172188) (lf 18143619768341) (lf 18143619768341)) (node (lf 11511308763640348606488) (lf 1035926878395613236) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6241869901) (lf 1026938370838528086) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 7231916392896497319958) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1080949680529866780) (lf 2214846491) (lf 2214846491)) (node (lf 14430101703) (lf 1035927977907241014) (lf 14430101703) (lf 14430101703)) (node (lf 15772475619) (lf 972865488697360416) (lf 15772475619) (lf 15772475619)) (node (lf 3408201) (lf 7674737335355692335136) (lf 3408201) (lf 3408201))) (node (node (lf 3288670247) (lf 8633886968994110799916) (lf 3288670247) (lf 3288670247)) (node (lf 7449862223) (lf 17047322700) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 7674737322161552801800) (lf 7315742765) (lf 7315742765)) (node (lf 3408249) (lf 7674728344649111994430) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1409359877) (lf 12080021511) (lf 8781587035567761784900) (lf 1409359877)) (node (lf 129204361732267) (lf 117659287601196) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353741) (lf 126458467762266) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485287) (lf 7453151215494289850380) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14026940557) (lf 1144030863785885720) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 139651667918924) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577650871) (lf 7674566191972782178324) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954912905) (lf 131951865233436) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094009373) (lf 119858981978166) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162959) (lf 8634112174264247173210) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 1044943975268007958) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 918836586618650682) (lf 58829174317131) (lf 58829174317131)) (node (lf 135805726957799) (lf 5903588682303826657288) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359067) (lf 8781505954281794551846) (lf 3359067) (lf 3359067)))) (node (node (node (lf 92369178460297) (lf 702645112806801432) (lf 8781650087062056714310) (lf 92369178460297)) (node (lf 11879686315) (lf 8043735273822407524396) (lf 11879686315) (lf 11879686315)) (node (lf 1761491) (lf 128658296356966) (lf 1761491) (lf 1761491)) (node (lf 1657386792662171696) (lf 7305604284502109274124) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 46732801187861) (lf 1144040759390683160) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691307031) (lf 8265096207105371308084) (lf 3691307031) (lf 3691307031)) (node (lf 8120901657) (lf 8855446078252865290324) (lf 8120901657) (lf 8120901657)) (node (lf 17114718431) (lf 7969885233938512265236) (lf 17114718431) (lf 17114718431))) (node (node (lf 120409073885339) (lf 954848890963263516) (lf 120409073885339) (lf 120409073885339)) (node (lf 1144019321196298414) (lf 918834387595395126) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1843297) (lf 1144042963245809760) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 7674701303260138422298) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821505688) (lf 126455112319016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 44535388921925) (lf 8634058113476532584506) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 7674539163777948139528) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424613) (lf 1044942877098541098) (lf 3424613) (lf 3424613)))) (node (node (node (lf 112160656195725) (lf 1144013271599579160) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879702695) (lf 981879284820557868) (lf 11879702695) (lf 11879702695)) (node (lf 118761551593620) (lf 8855392030659290234956) (lf 118761551593620) (lf 118761551593620)) (node (lf 1007735) (lf 7969786150348663422988) (lf 1007735) (lf 1007735))) (node (node (lf 84023517438318590189256710) (lf 98966515908636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 981883682867068980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 139652204789844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 1044923084546768918) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 1008892086491807772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6778626117) (lf 8412697182392592056374) (lf 6778626117) (lf 6778626117)) (node (lf 123709622460577) (lf 1080992561483350122) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522875) (lf 7969786161343779700768) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 8265123222106065813544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713499443340) (lf 1080966173204283450) (lf 112713499443340) (lf 112713499443340)) (node (lf 109412288176133265261412394) (lf 7969786148149640167432) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408241) (lf 7969885249331675054128) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1695919) (lf 123155503644696) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 139649520435244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 8634085144969901506636) (lf 135804250415255) (lf 135804250415255)) (node (lf 991349) (lf 1044953870201716748) (lf 991349) (lf 991349))) (node (node (lf 48930482233367) (lf 8264961085922410414108) (lf 48930482233367) (lf 48930482233367)) (node (lf 94905178124558541550665754) (lf 1144042960293019700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321693) (lf 1144040763551432790) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 8781442895090918227990) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 7527046293573482151976) (lf 2080595991) (lf 2080595991)) (node (lf 126458200178887) (lf 1144046258962169910) (lf 126458200178887) (lf 126458200178887)) (node (lf 13134604257418382426180) (lf 127554489901094) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244363) (lf 8781541979780278698016) (lf 3244363) (lf 3244363))) (node (node (lf 11879653543) (lf 100067101294636) (lf 11879653543) (lf 11879653543)) (node (lf 16040730831) (lf 125358553464916) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 1044946173351772168) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 7969885257028256448574) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 73735) (lf 12214255623) (lf 1044957172494745668) (lf 73735)) (node (lf 128654538801323) (lf 126455380754476) (lf 128654538801323) (lf 128654538801323)) (node (lf 1008921229322190992) (lf 17047437402) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773485231) (lf 1044916486805815308) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879587985) (lf 8855401009271242670104) (lf 11879587985) (lf 11879587985)) (node (lf 12282405043) (lf 128654940913716) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 8855401042256591503444) (lf 8120901719) (lf 8120901719)) (node (lf 1007707) (lf 7305676346494193844244) (lf 1007707) (lf 1007707))) (node (node (lf 720660063086346376) (lf 8265060165114212745244) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732412989545260630046) (lf 128655075131446) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 140202699612375) (lf 1053962167626055770) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162407) (lf 1044949472826228758) (lf 3162407) (lf 3162407))) (node (node (lf 10625473221738958618640) (lf 8043618178033072422952) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12175328519692063694858) (lf 8265096210403906191418) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 135805324288167) (lf 5534689829625983565832) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490139) (lf 7674737338654227218470) (lf 3490139) (lf 3490139)))) (node (node (node (lf 614411) (lf 7822194189957278826520) (lf 8191327257303536304202) (lf 614411)) (node (lf 1433647) (lf 8634031084182186917932) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 131957099724906) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 7231844329804901122060) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516339658901) (lf 139648178257944) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 8855392017465150701620) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493337) (lf 8855464092651374805076) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310388927) (lf 7969930269934786052116) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119859250954395) (lf 963856090218020892) (lf 119859250954395) (lf 119859250954395)) (node (lf 1630405) (lf 8265096208204882935862) (lf 1630405) (lf 1630405)) (node (lf 53332287299617) (lf 1035953266674679908) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260721) (lf 8781541976481743814682) (lf 3260721) (lf 3260721))) (node (node (lf 2886000675) (lf 17047027752) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710733) (lf 1008908579166224442) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608659625) (lf 7969714090555602108424) (lf 128108608659625) (lf 128108608659625)) (node (lf 3408231) (lf 8781541985277836836906) (lf 3408231) (lf 3408231)))) (node (node (node (lf 647185) (lf 8412535036313332006936) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 1008900882584829996) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 8412679180088710447180) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007715) (lf 7969876222341210996748) (lf 1007715) (lf 1007715))) (node (node (lf 118209782161559) (lf 8412526031313100505116) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691323417) (lf 8855446060660679245876) (lf 3691323417) (lf 3691323417)) (node (lf 120410684874907) (lf 8412724221582542372950) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 7969741119849947774998) (lf 3227913) (lf 3227913))) (node (node (lf 86322065875085) (lf 1026906485001322524) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295867589) (lf 8634085132875273601078) (lf 14295867589) (lf 14295867589)) (node (lf 1859683) (lf 666609718516678668) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7674701306558673305632) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 1008898683561574440) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465223) (lf 117661435084876) (lf 5436465223) (lf 5436465223)) (node (lf 130857656139978) (lf 7674701293364533772296) (lf 130857656139978) (lf 130857656139978)) (node (lf 3506545) (lf 1044949474571059248) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2214731789) (lf 131951596797976) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 8855256909476329340980) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 8634103159368411021388) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 6493929535256949604372) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1144014371379658780) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276699) (lf 102266795671606) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 1080981566367072342) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7674701301061115166742) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 774711502937882664) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 117660227125306) (lf 5973352519) (lf 5973352519)) (node (lf 15638241477) (lf 972874284387729456) (lf 15638241477) (lf 15638241477)) (node (lf 3457357) (lf 1044949473497317408) (lf 3457357) (lf 3457357))) (node (node (lf 128104984289447) (lf 8412535047308448284716) (lf 128104984289447) (lf 128104984289447)) (node (lf 14966972615) (lf 14228062292) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 1044953869933281288) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375485) (lf 8781587032269226901566) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 7969885260326791331908) (lf 155653)) (node (lf 128104984289417) (lf 102266124582956) (lf 128104984289417) (lf 128104984289417)) (node (lf 6510223437) (lf 126458199326806) (lf 6510223437) (lf 6510223437)) (node (lf 13503516619794991923246) (lf 5903624713299868942348) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957257) (lf 8265060162915189489688) (lf 5435957257) (lf 5435957257)) (node (lf 132503030800529) (lf 8412553066105004310580) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076770979996205891734) (lf 8855473095452583051340) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 1044917586854330388) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893705) (lf 116558702215196) (lf 5972893705) (lf 5972893705)) (node (lf 104466155389082) (lf 8412553067204515938358) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690001951) (lf 8855446081551400173658) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 7453367393773962166294) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 100066832859176) (lf 10671579287) (lf 10671579287)) (node (lf 5973254153) (lf 128655343566906) (lf 5973254153) (lf 5973254153)) (node (lf 61029808136231) (lf 972891876573773904) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 1071984265401319456) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2751668233) (lf 1080976068271767563) (lf 7969930297422576746566) (lf 2751668233)) (node (lf 33538393350187) (lf 7822338316140471222316) (lf 33538393350187) (lf 33538393350187)) (node (lf 5839167571) (lf 15033368672) (lf 5839167571) (lf 5839167571)) (node (lf 8855513644349823500462) (lf 7305586270103599759372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 8412724187497681911832) (lf 1812111379) (lf 1812111379)) (node (lf 4094074901) (lf 8043699249423435006004) (lf 4094074901) (lf 4094074901)) (node (lf 53332287332377) (lf 8486484175180238897236) (lf 53332287332377) (lf 53332287332377)) (node (lf 958525) (lf 7305703368091958116372) (lf 958525) (lf 958525))) (node (node (lf 972865490711117960) (lf 1144026466007744540) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911309471) (lf 7896125297933001785398) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699579551) (lf 8855464099248444571744) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326247) (lf 1071984264730230806) (lf 3326247) (lf 3326247))) (node (node (lf 123705863954589) (lf 837761897721184296) (lf 123705863954589) (lf 123705863954589)) (node (lf 15772262603) (lf 8265105217603160948794) (lf 15772262603) (lf 15772262603)) (node (lf 135805726941383) (lf 5903633718300100444168) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 1044953871946547238) (lf 3375457) (lf 3375457)))) (node (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 1044957173300052048) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 8855401020266358947884) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 2080888) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175145169) (lf 6494001588452941152268) (lf 16175145169) (lf 16175145169))) (node (node (lf 116558702772373) (lf 8264898035527627112476) (lf 116558702772373) (lf 116558702772373)) (node (lf 135802505322647) (lf 963869284357554228) (lf 135802505322647) (lf 135802505322647)) (node (lf 123159866687640) (lf 1035944470581657684) (lf 123159866687640) (lf 123159866687640)) (node (lf 2089185) (lf 8781623037976501747732) (lf 2089185) (lf 2089185))) (node (node (lf 33537319477275) (lf 8855419025868775440412) (lf 33537319477275) (lf 33537319477275)) (node (lf 1728711) (lf 1144030865799151670) (lf 1728711) (lf 1728711)) (node (lf 123710025179345) (lf 1080989262948466788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506485) (lf 1044926383752790048) (lf 3506485) (lf 3506485))) (node (node (lf 12081004712) (lf 7896161319033439420456) (lf 12081004712) (lf 12081004712)) (node (lf 100344827939109294114897932) (lf 1144039662160740410) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542568) (lf 7969741112153366380552) (lf 128108541542568) (lf 128108541542568)) (node (lf 3441003) (lf 7305766433879904206896) (lf 3441003) (lf 3441003)))) (node (node (node (lf 647215) (lf 1144014371111223320) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 1144039661221216300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 8412697194487219961932) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 8781541968785162420236) (lf 2023651) (lf 2023651))) (node (node (lf 963870386419859607) (lf 1144013271868014620) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120606745) (lf 1026919679140855860) (lf 8120606745) (lf 8120606745)) (node (lf 999919527894007962) (lf 8486529212276024311894) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244301) (lf 7969759134248457289750) (lf 3244301) (lf 3244301))) (node (node (lf 86321998758028) (lf 1144040759659118620) (lf 86321998758028) (lf 86321998758028)) (node (lf 1630279) (lf 8634103147273783115830) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 127552745070604) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 8191237162221244547104) (lf 3260743) (lf 3260743))) (node (node (lf 1035927981531660455) (lf 1144046258022645800) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7449731147) (lf 128656551526476) (lf 7449731147) (lf 7449731147)) (node (lf 7584194667) (lf 7674728314962298044424) (lf 7584194667) (lf 7584194667)) (node (lf 3506547) (lf 1044957171152568368) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 1008889885857349643) (lf 1044946177378304068) (lf 286739)) (node (lf 90068884478223274941366282) (lf 837764096744439852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 17047404630) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 7010429357724455305228) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 112162266251316) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 1053954471044661324) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783927) (lf 1044919785877618708) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954929289) (lf 125354795368476) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124061) (lf 112162400469046) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195735) (lf 8855464095949909688410) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473693) (lf 8781532967083465801750) (lf 3473693) (lf 3473693))) (node (node (lf 14966579351) (lf 8486322021404397453352) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061658427400) (lf 7822338323837052616762) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 13208400242012120989734) (lf 127557845344344) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359063) (lf 7453340380972290916390) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10201727113) (lf 6715317487938654404632) (lf 8191327255104513048646) (lf 10201727113)) (node (lf 59926672416781) (lf 8855355984270085161004) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 131956697071716) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 1044917586317459468) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1026904285978066968) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 1144026467618357300) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 8412724220483030745172) (lf 8120967257) (lf 8120967257)) (node (lf 14020074998952721350716) (lf 7305793440084505690132) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85231410240267290920763402) (lf 8486457122796149047324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551833775) (lf 8486421108292781178934) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 1144040764222521440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 7969714100451206758426) (lf 3375405) (lf 3375405))) (node (node (lf 123705863938193) (lf 119858042454056) (lf 123705863938193) (lf 123705863938193)) (node (lf 15772377291) (lf 1144031965579231290) (lf 15772377291) (lf 15772377291)) (node (lf 9076870068535266394310) (lf 7969669054559328321544) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 7674638261661448142890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552868493) (lf 8264952076524132401176) (lf 1071984269159415896) (lf 112711552868493)) (node (lf 7449468967) (lf 8412697176895033917484) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708308) (lf 8412670172889455689804) (lf 118761551708308) (lf 118761551708308)) (node (lf 1085498367650955440) (lf 7010555458514021908492) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 30238650343447) (lf 8412490002516081475612) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161174) (lf 8486484157588052852788) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961290) (lf 1144042962440503380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477269) (lf 8486511165991677591580) (lf 33537319477269) (lf 33537319477269)) (node (lf 1017928978064261316) (lf 963870383869182006) (lf 1017928978064261316) (lf 1017928978064261316)) (node (lf 123710025113761) (lf 1144042963648462950) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 7010555469509138186272) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 1144030864859627560) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 8855491099955487916090) (lf 114362968260804) (lf 114362968260804)) (node (lf 61030076604459) (lf 7231916385199915925512) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 7674728336952530599984) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1695889) (lf 116558433779736) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 1144042959756148780) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 1144034165810479180) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 1044949472155140108) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 7822239228152575868956) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 1144040761269731380) (lf 1531963) (lf 1531963)) (node (lf 6241869853) (lf 1144039664039788630) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 7305703369191469744150) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1144046257217339420) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 1144040761403949110) (lf 15503843527) (lf 15503843527)) (node (lf 1892579) (lf 127554087198752) (lf 1892579) (lf 1892579)) (node (lf 3457353) (lf 7969885240535582031904) (lf 3457353) (lf 3457353))) (node (node (lf 26940786663433) (lf 8855247897879028072492) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448523) (lf 117661971955796) (lf 14027448523) (lf 14027448523)) (node (lf 7584194661) (lf 7969885227341442498568) (lf 7584194661) (lf 7584194661)) (node (lf 3424633) (lf 7969876249829001691198) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 4630585349) (lf 12080021515) (lf 8191327254005001420868) (lf 4630585349)) (node (lf 129205167038635) (lf 119858310889516) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085556881) (lf 128657491050586) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994831) (lf 7674512144379207122956) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715081) (lf 8265105198911463276568) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 6510288983) (lf 8265105231896812109908) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 7969714097152671875092) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119307817394325) (lf 10469965852) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564735) (lf 123157516910646) (lf 1564735) (lf 1564735)) (node (lf 140202833862871) (lf 1035947769116541018) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 8781541974282720559126) (lf 3244321) (lf 3244321))) (node (node (lf 53328528793629) (lf 7527109343968265453608) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979623499) (lf 1144026468021010490) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407277777095) (lf 7231754255613330292744) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 7305793449980110340134) (lf 3391835) (lf 3391835)))) (node (node (node (lf 106507) (lf 92369177608216) (lf 1071984267951456326) (lf 106507)) (node (lf 11611234445) (lf 8265096202707324796972) (lf 11611234445) (lf 11611234445)) (node (lf 1794259) (lf 131956831289446) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510795824) (lf 7674539165976971395084) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46732801122309) (lf 8855491081263790243864) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307680279) (lf 8412670159695316156468) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509781) (lf 1008922872817385556) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114718399) (lf 1044943975133790228) (lf 17114718399) (lf 17114718399))) (node (node (lf 120409073901723) (lf 1144030864054321180) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019321196298398) (lf 1144026467752575030) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 53332690018385) (lf 1080987063925211232) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178801) (lf 7969876230037792391194) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837821505680) (lf 128654135607336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388921869) (lf 981886981401952314) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 7231844327605877866504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457381) (lf 7674737340853250474026) (lf 3457381) (lf 3457381)))) (node (node (node (lf 112161729937549) (lf 100065759117336) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819243183) (lf 1144034163662995500) (lf 12819243183) (lf 12819243183)) (node (lf 1761367) (lf 954875279242330188) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 8781442889593360089100) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279848181766) (lf 7822230220953321111580) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421737) (lf 1144034164199866420) (lf 3691421737) (lf 3691421737)) (node (lf 122610245066955) (lf 8265123247394833252438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 8781370837496880168982) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 1144037461124186140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6778691653) (lf 981884782378696758) (lf 6778691653) (lf 6778691653)) (node (lf 15101272225) (lf 1144046262451830890) (lf 15101272225) (lf 15101272225)) (node (lf 3244351) (lf 8781442900588476366880) (lf 3244351) (lf 3244351))) (node (node (lf 88859811120685952419553286) (lf 981877085797302312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968211596) (lf 1144046259230605370) (lf 114362968211596) (lf 114362968211596)) (node (lf 109412288167125515646877738) (lf 1044931879700398088) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3441009) (lf 8781541988576371720240) (lf 3441009) (lf 3441009)))) (node (node (node (lf 113261375897744) (lf 125354526933016) (lf 113261375897744) (lf 113261375897744)) (node (lf 11216124826914795126800) (lf 100067638165556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976631447) (lf 1008918474770874444) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 8781623033578455236620) (lf 958565) (lf 958565))) (node (node (lf 1677910025) (lf 8412535038512355262492) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558541550600218) (lf 1080962874669400116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 8855491115348650704982) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 7231979443291280621590) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 7822194198753371848744) (lf 4228112411) (lf 4228112411)) (node (lf 5436399685) (lf 139650191523894) (lf 5436399685) (lf 5436399685)) (node (lf 1603345246266892386) (lf 936842189236469802) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3293515) (lf 1044946174962384928) (lf 3293515) (lf 3293515))) (node (node (lf 11342766217) (lf 7527091331768779194412) (lf 11342766217) (lf 11342766217)) (node (lf 13893198023) (lf 126458065109076) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 7969930263337716285448) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 1044943977952362558) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 188423) (lf 12214255627) (lf 1071984267817238596) (lf 188423)) (node (lf 1053944579064430763) (lf 128654404042796) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1080978823360118928) (lf 125359358771296) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773452495) (lf 8781316788803793485836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071633) (lf 963853891194765336) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 131953475846196) (lf 12550840499) (lf 12550840499)) (node (lf 5973401625) (lf 963886876543598676) (lf 5973401625) (lf 5973401625)) (node (lf 1007675) (lf 7969759133148945661972) (lf 1007675) (lf 1007675))) (node (node (lf 7969714099905612644488) (lf 8412634117704157593628) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1432179320012849182) (lf 131953610063926) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 122610245099679) (lf 1144042962843156570) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211559) (lf 8781587010278994346006) (lf 3211559) (lf 3211559))) (node (node (lf 87046200935750735069642768) (lf 8264979106917989695528) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13893214411) (lf 8486457139288823463994) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 5682263782215928414216) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539291) (lf 7969885243834116915238) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1155085) (lf 7895981166252251250712) (lf 1044953874362466378) (lf 1155085)) (node (lf 3288719403) (lf 8855392013067104190508) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632900) (lf 15704457322) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192074417) (lf 7305631306099873546252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108525703317) (lf 6862945485923151052828) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642841239) (lf 954862085102796852) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866687700) (lf 1026937271326900308) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310257855) (lf 1044949472692011028) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119859250970779) (lf 8265123215508996046876) (lf 119859250970779) (lf 119859250970779)) (node (lf 1663173) (lf 8412670160794827784246) (lf 1663173) (lf 1663173)) (node (lf 12986944728738600517712) (lf 1144040764490956900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 7969930273233320935450) (lf 3309873) (lf 3309873))) (node (node (lf 12148121769) (lf 7822338313941447966760) (lf 12148121769) (lf 12148121769)) (node (lf 44535388872717) (lf 8486529196882861523002) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404841) (lf 1044923083607244808) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424615) (lf 1044949474168406058) (lf 3424615) (lf 3424615)))) (node (node (node (lf 253963) (lf 8486322012608304431128) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 1144037462197927980) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 8855401037858544992332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007699) (lf 8781532961585907662860) (lf 1007699) (lf 1007699))) (node (node (lf 118209782210711) (lf 8486313007608072929308) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120623145) (lf 1008905280631341108) (lf 8120623145) (lf 8120623145)) (node (lf 122060489244874) (lf 8486511197877514797142) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260681) (lf 1044926383081701398) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 1144039660147474460) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609413) (lf 8855446061760190873654) (lf 15369609413) (lf 15369609413)) (node (lf 6913040483) (lf 666609718919331852) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 1044939577892519968) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 1026913082071089192) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 119860458373196) (lf 6376005711) (lf 6376005711)) (node (lf 130857656139946) (lf 7969849198544423469064) (lf 130857656139946) (lf 130857656139946)) (node (lf 3359091) (lf 8781587024572645507120) (lf 3359091) (lf 3359091)))) (node (node (node (lf 3288473613) (lf 10201530392) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849705) (lf 1144014372990271540) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804116066455) (lf 8855464088253328293964) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 7231799298206673846292) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677893641) (lf 102265050841116) (lf 1677893641) (lf 1677893641)) (node (lf 105015911211163) (lf 7822257256844736544822) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 1144046261109653590) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7969849206241004863510) (lf 3211543) (lf 3211543))) (node (node (lf 10805829787) (lf 1144008874626744360) (lf 10805829787) (lf 10805829787)) (node (lf 5436399625) (lf 119859250413626) (lf 5436399625) (lf 5436399625)) (node (lf 127558718603460) (lf 972885279906660420) (lf 127558718603460) (lf 127558718603460)) (node (lf 3490125) (lf 8781587015776552484896) (lf 3490125) (lf 3490125))) (node (node (lf 128104447402121) (lf 8633895976193365557292) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714439) (lf 17047388244) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897103) (lf 1044957168468213768) (lf 62129856897103) (lf 62129856897103)) (node (lf 3391869) (lf 1044953873557159998) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 1044943978355015748) (lf 286725)) (node (lf 1044931881915957384) (lf 8412553061706957799468) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583965261) (lf 128657222615126) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090855) (lf 6124985642184786214924) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 8855355973274968883224) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 8633913994989921583156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061472918) (lf 1035940072535146572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 8781325800401094754324) (lf 7986667575) (lf 7986667575))) (node (node (lf 88520954929301) (lf 117658213859356) (lf 88520954929301) (lf 88520954929301)) (node (lf 102816283967642) (lf 8855274924974350483510) (lf 102816283967642) (lf 102816283967642)) (node (lf 52232909938719) (lf 1008926171352268890) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162395) (lf 7674728322658879438870) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 7822239234749645635624) (lf 12819095707) (lf 12819095707)) (node (lf 5973352457) (lf 131953878499386) (lf 5973352457) (lf 5973352457)) (node (lf 13208400242012121219142) (lf 972891876976427088) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 7010528451209908797478) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79790579942186610048679940) (lf 125352379449351) (lf 8191291226307494019142) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 8265060173910305767468) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 17047486560) (lf 6107603027) (lf 6107603027)) (node (lf 9372026984762365821102) (lf 7453160222693544607756) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812127763) (lf 8855446045267516456984) (lf 1812127763) (lf 1812127763)) (node (lf 11363716799950764785684) (lf 8633995059783214399540) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120901717) (lf 8634058127770183745620) (lf 8120901717) (lf 8120901717)) (node (lf 893021) (lf 7674638249566820237332) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 8043735265026314502172) (lf 1269787) (lf 1269787)) (node (lf 140200551866551) (lf 8043699250522946633782) (lf 140200551866551) (lf 140200551866551)) (node (lf 9371954918371161194702) (lf 1026943868396666976) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162411) (lf 7231844337501482516506) (lf 3162411) (lf 3162411))) (node (node (lf 123705863954585) (lf 112161460944936) (lf 123705863954585) (lf 123705863954585)) (node (lf 129207314784459) (lf 8412679170193105797178) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805726941351) (lf 7231799291609604079624) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 7010555475006696325162) (lf 3408225) (lf 3408225)))) (node (node (node (lf 81000834017453136398098442) (lf 7822230218754297856024) (lf 1071984268622544976) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 963864886311043116) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 7896161338824648720460) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175145137) (lf 6494019602851450667020) (lf 16175145137) (lf 16175145137))) (node (node (lf 116560313385109) (lf 756690507358601244) (lf 116560313385109) (lf 116560313385109)) (node (lf 135801968320663) (lf 1144031965176578100) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671256) (lf 1144040763417215060) (lf 123159866671256) (lf 123159866671256)) (node (lf 1974497) (lf 6272586621870053474326) (lf 1974497) (lf 1974497))) (node (node (lf 15944730714125) (lf 981870488727535644) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859783) (lf 8265105215404137693238) (lf 1859783) (lf 1859783)) (node (lf 15101321433) (lf 1144046262049177700) (lf 15101321433) (lf 15101321433)) (node (lf 3522869) (lf 6494019613846566944800) (lf 3522869) (lf 3522869))) (node (node (lf 15302230184) (lf 8043735271623384268840) (lf 15302230184) (lf 15302230184)) (node (lf 114912724082885) (lf 8634112156672061128762) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957033582760) (lf 1044926382142177288) (lf 131957033582760) (lf 131957033582760)) (node (lf 3457387) (lf 7674701315354766327856) (lf 3457387) (lf 3457387)))) (node (node (node (lf 81605370723245044590002182) (lf 102264782405656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1035922480349102124) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 8486484170782192386124) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 7674755338759085572108) (lf 2023635) (lf 2023635))) (node (node (lf 117659959279767) (lf 6863008536317934354460) (lf 117659959279767) (lf 117659959279767)) (node (lf 8120508441) (lf 1144039661758087220) (lf 8120508441) (lf 8120508441)) (node (lf 6510321755) (lf 8634103164865969160278) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 8781415873493153955862) (lf 3260685) (lf 3260685))) (node (node (lf 87971467526284) (lf 8855491083462813499420) (lf 87971467526284) (lf 87971467526284)) (node (lf 6912925767) (lf 1026920778652483638) (lf 6912925767) (lf 6912925767)) (node (lf 15772459235) (lf 936830094608564244) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 1044942876427452448) (lf 3293511) (lf 3293511))) (node (node (lf 126456052433063) (lf 98967589650476) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989319) (lf 131955086458956) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 7969876220142187741192) (lf 7315742821) (lf 7315742821)) (node (lf 3252619) (lf 1071984266475061296) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 9518673074317735018500) (lf 11274616843) (lf 7969930296323065118788) (lf 9518673074317735018500)) (node (lf 90068884532267569981440010) (lf 112161729380396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 123159932829786) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 7231790286609372577804) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715085) (lf 8412670144302153367576) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026295952) (lf 116560312827956) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973401685) (lf 1144042961903632460) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 7231844334202947633172) (lf 16577781975) (lf 16577781975))) (node (node (lf 119307817394327) (lf 126454307012636) (lf 119307817394327) (lf 119307817394327)) (node (lf 4094074925) (lf 116560447045686) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195727) (lf 1026940569861783642) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 7674737329858134196246) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 8633895973994342301736) (lf 14966841503) (lf 14966841503)) (node (lf 1477229061658411016) (lf 8043699252721969889338) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 131407277777123) (lf 5460866824533992112136) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424599) (lf 7969849215037097885734) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11275468937) (lf 85772107743256) (lf 1044953874094030918) (lf 11275468937)) (node (lf 11068532865974057410602) (lf 918828890037256236) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1745107) (lf 15301804132) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 8781325796003048243212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 1144039659879039000) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309031) (lf 7896161325630509187124) (lf 4228309031) (lf 4228309031)) (node (lf 6510288921) (lf 8486511196778003169364) (lf 6510288921) (lf 6510288921)) (node (lf 17114783983) (lf 8781532965983954173972) (lf 17114783983) (lf 17114783983))) (node (node (lf 102815008792731) (lf 8634031075386093895708) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551833759) (lf 8633995060882726027318) (lf 140200551833759) (lf 140200551833759)) (node (lf 9371954918370892693662) (lf 8855491120846208843872) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3391789) (lf 6494019610548032061466) (lf 3391789) (lf 3391789))) (node (node (lf 123705863905425) (lf 123156577386536) (lf 123705863905425) (lf 123705863905425)) (node (lf 1053962173398221003) (lf 8265123232001670463546) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9076870068535266394278) (lf 1044917586049024008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375461) (lf 7969786166841337839658) (lf 3375461) (lf 3375461)))) (node (node (node (lf 112711552966797) (lf 8855247886883911794712) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 8634058105779951190060) (lf 7449600047) (lf 7449600047)) (node (lf 972894631594852500) (lf 8486457149184428113996) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958563) (lf 7231916387398939181068) (lf 958563) (lf 958563))) (node (node (lf 47832447000599) (lf 8855211860285916020764) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 8634058110177997701172) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357961242) (lf 1080980466855444564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 7674566193072293806102) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 8634085118581622439964) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 1144031965310795830) (lf 1613893) (lf 1613893)) (node (lf 15101321377) (lf 1080990362460094566) (lf 15101321377) (lf 15101321377)) (node (lf 3440955) (lf 7231916398394055458848) (lf 3440955) (lf 3440955))) (node (node (lf 56628540153895) (lf 8265105207707556298792) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 1053944575440011322) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 109412288176133265261609034) (lf 7305703361494888349704) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342703) (lf 7969876242132420296752) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1433759) (lf 117657945423896) (lf 1433759) (lf 1433759)) (node (lf 62125695672337) (lf 1080958476622889004) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 8412724216084984234060) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 8781587004781436207116) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 7896026204447548293148) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 8855491096656953032756) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 8634112172065223917654) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7674638250666331865110) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 139648446693404) (lf 4228128799) (lf 4228128799)) (node (lf 15503909063) (lf 1144042960427237430) (lf 15503909063) (lf 15503909063)) (node (lf 1925347) (lf 792724801734443046) (lf 1925347) (lf 1925347)) (node (lf 3490121) (lf 8191246169420499304480) (lf 3490121) (lf 3490121))) (node (node (lf 2751782921) (lf 810742498980167724) (lf 2751782921) (lf 2751782921)) (node (lf 14027448519) (lf 119860995244116) (lf 14027448519) (lf 14027448519)) (node (lf 7584194637) (lf 1044943974328483848) (lf 7584194637) (lf 7584194637)) (node (lf 3449251) (lf 1044942878440718398) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1409392645) (lf 1080962874132037643) (lf 1044953873959813188) (lf 1409392645)) (node (lf 129205167055019) (lf 123156845821996) (lf 129205167055019) (lf 129205167055019)) (node (lf 132505178579089) (lf 131956025983066) (lf 132505178579089) (lf 132505178579089)) (node (lf 131407411994799) (lf 7969660049559096819724) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456905) (lf 8412679151501408124952) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 8412679184486756958292) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 1044923084412551188) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119307280490633) (lf 17046929436) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576148527) (lf 125356540198966) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162911) (lf 1144040763819868250) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277089) (lf 7674755344256643710998) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777241) (lf 7822257249148155150376) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175328513094859710474) (lf 7896161328929044070458) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407277777063) (lf 7453115184498247565320) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 7674728331454972461094) (lf 3440987) (lf 3440987)))) (node (node (node (lf 221195) (lf 6715389545532692463640) (lf 7969930299621600002122) (lf 221195)) (node (lf 11879686285) (lf 8412670155297269645356) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 15436021862) (lf 1744981) (lf 1744981)) (node (lf 1657386792527724592) (lf 7969687071156861091852) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 83417800140907063963435012) (lf 1080947481506611224) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 8486457135990288580660) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441764505) (lf 1144037464882282580) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114587327) (lf 8781541973183208931348) (lf 17114587327) (lf 17114587327))) (node (node (lf 102265185861787) (lf 8265105201110486532124) (lf 102265185861787) (lf 102265185861787)) (node (lf 1144019321196232862) (lf 7896161326730020814902) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690018337) (lf 139653010096224) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211569) (lf 7674737332057157451802) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837821472912) (lf 131952670539816) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 1144034164602519610) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870067985174806694) (lf 7305631303900850290696) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 7969885246033140170794) (lf 3506533) (lf 3506533)))) (node (node (node (lf 112161730035853) (lf 7527091320773662916632) (lf 112161730035853) (lf 112161730035853)) (node (lf 16040468655) (lf 8634085127377715462188) (lf 16040468655) (lf 16040468655)) (node (lf 52232775720983) (lf 1144030867275546700) (lf 52232775720983) (lf 52232775720983)) (node (lf 974931) (lf 1044939576550342668) (lf 974931) (lf 974931))) (node (node (lf 100615985504407) (lf 8043591149838238384156) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421721) (lf 8412724202890844700724) (lf 3691421721) (lf 3691421721)) (node (lf 122610245066907) (lf 981902374564741206) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 6272640665065582018582) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397525) (lf 8486529180390187106332) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 1144034164334084150) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101206689) (lf 139653681184874) (lf 15101206689) (lf 15101206689)) (node (lf 3277119) (lf 7231979448788838760480) (lf 3277119) (lf 3277119))) (node (node (lf 100617059377319) (lf 1144034163394560040) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 139650459959354) (lf 1695823) (lf 1695823)) (node (lf 131407411962027) (lf 7231979435594699227144) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457393) (lf 7969903263730184568880) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 7896026217641687826484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068487) (lf 1144037464345411660) (lf 135804653068487) (lf 135804653068487)) (node (lf 958549) (lf 1044957168736649228) (lf 958549) (lf 958549))) (node (node (lf 5972893719) (lf 8855256896282189807644) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 1144046258827952180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820701) (lf 1053959968602800214) (lf 6241820701) (lf 6241820701)) (node (lf 3195157) (lf 7305766419586253045782) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 7895981175048344272936) (lf 4228112407) (lf 4228112407)) (node (lf 5973270597) (lf 112162668904506) (lf 5973270597) (lf 5973270597)) (node (lf 1603345245797105732) (lf 936845487368699952) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391821) (lf 7969930276531855818784) (lf 3391821) (lf 3391821))) (node (node (lf 15637749927) (lf 8043600165833586163756) (lf 15637749927) (lf 15637749927)) (node (lf 14966972619) (lf 128657088397396) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 1044949471886704648) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 7969930293024530235454) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 319495) (lf 15033171975) (lf 7674755370644922777670) (lf 319495)) (node (lf 128655344107691) (lf 131952938975276) (lf 128655344107691) (lf 128655344107691)) (node (lf 1080987069898670224) (lf 126458870415456) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773452463) (lf 5903633720499123699724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14027202705) (lf 1144031963297529880) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 12080578612) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 1144031967324061780) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007725) (lf 8781415872393642328084) (lf 1007725) (lf 1007725))) (node (node (lf 972865490711134356) (lf 8486421093999130017820) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1432179319744348190) (lf 12214796342) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 140202699612367) (lf 1080983765390327898) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 8191327228716233981974) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 8412553059507934543912) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410416455883) (lf 8634031091878768312378) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526599) (lf 5903624711100845686792) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211615) (lf 1044943976341749798) (lf 3211615) (lf 3211615)))) (node (node (node (lf 42334217805837) (lf 8633850929201975492632) (lf 8191327260602071187536) (lf 42334217805837)) (node (lf 3288719399) (lf 954857687056285740) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632852) (lf 17047568490) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194321) (lf 7674566187574735667212) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136316053) (lf 92369446043676) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 1144030865664933940) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905638552) (lf 1144039663905570900) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140203773386943) (lf 8781587009179482718228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1286173) (lf 8412697168098940895260) (lf 1286173) (lf 1286173)) (node (lf 1728709) (lf 8486457137089800208438) (lf 1728709) (lf 1728709)) (node (lf 12986944728738600517664) (lf 8855491123045232099428) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375413) (lf 8191327230915257237530) (lf 3375413) (lf 3375413))) (node (node (lf 15369347241) (lf 8265060171711282511912) (lf 15369347241) (lf 15369347241)) (node (lf 100344827939109294114947140) (lf 8634103149472806371386) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789388457) (lf 7231871349203642138632) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457383) (lf 8781587021274110623786) (lf 3457383) (lf 3457383)))) (node (node (node (lf 385031) (lf 8633895965198249279512) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 8634103141776224976940) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 963882478497087564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 7674737324360576057356) (lf 811091) (lf 811091))) (node (node (lf 100066162573463) (lf 8633886960198017777692) (lf 100066162573463) (lf 100066162573463)) (node (lf 8120623129) (lf 1144037462734798900) (lf 8120623129) (lf 8120623129)) (node (lf 122060489244826) (lf 8855446079352376918102) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293449) (lf 8781397859094644441110) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 8634112140179386712092) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15369674949) (lf 1008906380142968886) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 720652914045222924) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7305793446681575456800) (lf 3162439) (lf 3162439))) (node (node (lf 100067236446375) (lf 1035920281325846568) (lf 100067236446375) (lf 100067236446375)) (node (lf 7449747535) (lf 123158993305676) (lf 7449747535) (lf 7449747535)) (node (lf 130857655943338) (lf 1044939576281907208) (lf 130857655943338) (lf 130857655943338)) (node (lf 3391859) (lf 8191327243009885143088) (lf 3391859) (lf 3391859)))) (node (node (node (lf 5435957261) (lf 17046896664) (lf 5435957261) (lf 5435957261)) (node (lf 97318390276241) (lf 102266661453876) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571270) (lf 1026932873280389196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 7305586274501646270484) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893717) (lf 8633913981795782049820) (lf 5972893717) (lf 5972893717)) (node (lf 102816351084699) (lf 7896044233139708969014) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034767) (lf 139652339007574) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 1044939577221431318) (lf 3227927) (lf 3227927))) (node (node (lf 10805829783) (lf 98967321215016) (lf 10805829783) (lf 10805829783)) (node (lf 5973270537) (lf 123157785346106) (lf 5973270537) (lf 5973270537)) (node (lf 1892455) (lf 127556503167044) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 1044953871543894048) (lf 3342673) (lf 3342673))) (node (node (lf 11879653513) (lf 8855256905078282829868) (lf 11879653513) (lf 11879653513)) (node (lf 16040845519) (lf 119861129461846) (lf 16040845519) (lf 16040845519)) (node (lf 62129856897071) (lf 1071984263790706696) (lf 62129856897071) (lf 62129856897071)) (node (lf 3416479) (lf 8781623061066245931070) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p40481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f643bd476d8fb21db23dac7d90f691f2e40487dc8f8320243e047b990121ee23adc75b0f9d1e8e3ad87a28f431e843e6474b8f421d2a3a4c7cb0e911c5e3e587168d5b201c3564803900a1ab23fec7fd0d591fee3fd86ac9003200c35647e590021ab2331c7e50cc51f8e3f186628fbb1f7433151318102006c8985167803e459a885c0a7003a442a8c4c08d0055451e1f79146a29f1a6c8a75085813a42128c3c0990a554616361852ea30702340165131a262009a393c727041946060bf810701bd1cc63ec8730a2ff159c2f05149810e09c23abd14903350c863ab8320a1df07b4877517d8a5a14bc8bdc43109c5456e04e841c8eb31e843ac50ef8106456a0bac24b003e05d238fc2b3001905d60ba82ef21de0c8438f87e70ea93b6615782b11db11c1e3fb870681d7028c07580d0a2f305fc03a517787f616da82bd05715fd1bc604a802c80cf1bc4033517585ba2e228b9c3ef00e945c62129072a2df0fc403a516d88b63162892d12500890816102802e8deb006c37a516ba292067a8b4c01b020207bc013800703a144468888066a2cf091487747f9813e45923b0c7610ee31fe43b8516584a201d2141c28300e9444e033911301a5458e1298074a2c30adc006515f80da0a3a8aec01100891bd60f68277212a43ba15cc6f500cd0ad615c82b520e5452e077914a8dd71bac03350f1a1e2074a8adc0f500191d5e3ab80668fbf1ffc3ef8662a2b31b6c39c50fd81de02040f6823f00191c8e034806f0c0618b4147400d8036447c3d0872303a2003400390fca23f006c36f8703223d444688881d4a1ff019c18f87578de21bb63e587568517192414546cd80ce43fc0cf428784460a1a007c00f00ce1bb43665157831a455623680e08ed31d6c3b451538c7a0a3a892d12500cd1c260338709025944c6898819aa2a31b6c372514f89ce10a427e84cea29b0c245c2514b803602040b6819b01a2452688b8714a28f16741b9477f812208dc02846d38da61dfa8a2c6ad0fd61ffc3fe514380d200aa8a0c5f90b6d1b5e36b8788a127094c0ef47958ffe1e523f6c7ef0fd91bce37980668f071ffc3c147278e4e424c138513f83ae0b2a89ec18b059d43e604790f8a2770fcc03a513987fe14b289bc08d00a144d60348050a2671f9c38f51318e2a1b6e3f386daa25f03bc0cd512d8e6a09da3a6c8090e991cde04e8553036d1ca619e83d484e71ca439b82728dc71fe437150738cc61ab483987dca25715d487bc66321ee1eba894c71d224f1fe43945111a2221c7a890c01f2241449637587f70dc11b4e03386d30de91bbe37780668ec71f9c3b151238e461e843b351218376074a37fc45b06d11b3e053910e8d97007404181f101ea019c37586ef0d961b3c36c86ff223f009c00280d0a21b4434033511d8dc61cde3fc8736a2370fb403a5119a226019a887d10f00cd445e3f386fea22b021c87651138dfe44463f386eea21f1bc438080d0a21b1bcc39ec2750da31b4439e50f982ba014237dc7f70df543ae013806721d61b6238dd0f90e35442e0b980d0a2131fdc38d475f8fee1d7a384c7090ddb1fe43765107807208f4882c0872201440e00f81eb03a2066c38d87f70e2144060cd806721ff43ac38850fd81a2009c87dc6fb21f31fdc36c46f78ff21bda87bc8090fb943d63688722a1e70d0c24447c38ffe1f0a878c72300ce1b44379421d84b60872877c1bb03a143b613880670e6a43ae3fb86eaa1d3097c0ef47d784be078236ac6d50fad20f624d883c866b10041e64333866a01bc19950e7895a102c85046d78dae1fca872c0db059d438e02583d4a1c30d3c1ea50df8cfa1a5a0a8c12902a143760d481668e831ffc3a050db8176435286cc09d0369435e341836708b9435614d82aaa1931ab42a090c90ff9434e29f8677084a1ea43c2843ea1a302ec86650cf81821132866c29d0555432e29e878321931ffc3d350c78352431605e8160a18710ac25b90c1817a113285fc29d217b02fc15550bb892a0d9c81847e18fc2198a385c70b0f0b1fbc3c250b98f361eb43a850b78f021e4e4048792a16b1e4c40487e8a167133c858c6630f2e1fbc3f0478d90121e32857c21b06091d0e3f78742a15b097410d50ab8d0e1264067845ea153096c10c50a784b2086a852c3610799428e1d383cca1431a5c29e84218fda1fbc3d44419883201b4210509f8cee123c212843ca13b0c0c183909b84b6086a84cc2030061425e08380c2a12b1c6c849c7f70e6942461bd8dee8e031f2c380508f8cea15e4846c6ad0f661fbc400508b87fe01d2844cd370d163382843c33f0682032415486708373025408c802c836706e403481b2a10b1534841c3f1083d4206147907f80de06d283ec09703fe00ba295c203005d121e34485c08903121c33384808a4f14ac0388526a0f702640175079813200b283bc4cd20eb1ab43c9907390121fea838c7eb0f631ffc3d8506f8d5a1cc43ec8802a0db19bc3338185030e0b32835c69b09d60e54269506989ce133a66fd0691966124466f5069892e128c64d506792260c345c350658626287a831c25903cd4186273869b09fa10a4266505f892a1014827505d8bde13c41df505b893612b46005055a0aa0b7482ccb1120af125c58a50559356125c4d750539816125461246978ce61a5a828c407081631d2827c3670711) (ReplayFast.packedGroup 6 0x1e2e3a3878aa56710b427152b18022009a2c7c58f0ce14abe40086d50c614ab640087b50ae547d68fa85d0a52b1a741859294a55710c428d84e4a5531e2421f52a78dae10fa8fdd1fb0fc94a96919843ca54719cc34b87eb25431ec43bb865b0ae939060a38e40a53f09640f050fba1f6034294ec25303e6078294dc6550cbe117294cc0db0856112c94bc33b09094a562f5820b25271fec3a682f0a523418424b84fd0f2a1e9c29f476183ee07821cdc3e106d21d841cd528f87ca16141b4528d814e444a945c03b07c61baa944c24b02f61bba943d2870a6a14ec7b25287a02a14e47b15285830e0bf409b528381364a060c08074a4ff060c03a527d87fa0dca93dc64907de10727c5c251046608626ead25d085e03126e3cdc71baa07bc7c54dc783d607c46e352798bda492293bc43308ee0d1c3385275886247fa939c4b5219f10ac86752718abe15ca937c6d50fe149b63c287c4a4d702740478e14a4d30e1c1c18f08a4cf16a40f35265a2a20102931c7ab1005498612d8074a4bf028c0538e02a2270074889525d8ada496e3488670a4b318bc13b5257830a039a92ac46924a70fec1b9511982da446406a5251830e0bf412d8330a49f0bf4854524d89f20c4c01f83c50e1b1c340a9429181220152144c29100d60a22925c04f02cd1f7e2b087dea1a71aac24690d29db70ac476d52498aba15d2923c425091a10fa922c7b90f5d44ae2ae912aa48702ec15552418862137a91fc25b067148f6216844aa4771eb43e25239813a06da91bc8010daa18da91ac09300a948ce3c48802a46310b4226522f8f061ec4916c5730cbe10f2915c42d08a148a6216922786c21142912c7fb0f82174a911c0db24431a4c244521f8536483290ec6930599486e215844ea433200490bc7c70ba948563359213867e15f2908c42b0899483e1d384e2a41b1a4c06d82cca417085418352098ace176a903c3a709b948163878802a4071e9c29e52018d26036c25b8482a3ff04cc26f51fda3ae109c3cb91fb8f0a10fa8fcc4090bde0f028fbc34f0ae547d63e087faa3e7128c21f843d01520d3c0b383d5032610042a151f1885a1372141c27b0505475e27491d6a3df06b40d28074a3db08542ee51eba3ce1fea8f4c7fb052e479e3a682f6a28b451434b51e5842a0c028f1c77b0f31478614e8300a3bf0a5c17b4f8d807600d47c651dd8baa1a5c8edc7ed0f893e3620483c09df31af41814ed99df23b641598f8ca3b3157c2ea51d7884e134a386c77b0e19475634586c08ecf007c3b3876321ea1bbc00581d2a3a7023c03a47e38f7e1f8a394c729075d468e04e91a29c9b090c1278e4c9ff73f741208ffaa3a3060c04e916ea39f005c00e807b239a03ac370c6fb0dc147360a580408637090418d51cb8ad6176a190c2410641472603e83b70032202277cced91df1146628c91c7886213728e2c185026d470e26b81388517080414551c1856203420cec041233206728dfc29d026d081604b8204a37b15a40e551bb82de44c28dcc4310a1a1372395c0df01ce11b409242ef848a06ec17782b70e55167e2cf85a50ce146de0c081b0a36b0d1c1a28670a36710ac22551b18f7a1e5c266472b8e56083a8cbc16b232d46be21384cca35b0f7437551ab831a037a8d4c5670af9469e27387e4a34b060c0da51a38a9a06d28d0c339053e0c1a373c0410dce467e38b819a8df3063c37c519d8c1601d28cdc6d50fc546663718712a32f00440a19130a1170b1415e86708df3098c84540b7808202dc37c86e4a24b44948b351958566442a8c9c29705e146461de8042a31f0fbc20d518d84c618a28c5c2ad066145a635f83368e574174395515d8316037a892c7210e920ba2139c23d04e60832888c2630d6a0cda881c6bf04c60ce2393c1bb00721c9a3c8c7910cc51c1e046802e825b029c0b586e50dc2445c38380d1025a0ab41768330a1fb0d0419f8670a1e3009c87d910aa123098c35a833880570254089802aa103200c3d5853ca0d3027420d50658efa200a82ed13322cd0b46077910a85930b2433482d08e470fac3915053810e440a393c23d0e4d202601a9124900f007c8784805803e44423ffc08122d11bd611f86f48ffb090413b46ff87c61bfa3fbc09b21011fbe82d905281d705b407547e782da43f23f0c03522b91f761c39090804f006c01345d38d32174a2eac6990ba9174634c85d08b9f1a642e744d18d361342266c69b099915de33a8576825b00dc09641d1803e0742022c0350089083601c820c808300d4020439780760e5a1b4c02106d1074e00f81d283ab007c0ea40d3803a034a06ac01d01a9034600e80d0873300ec1cc4043806a010a023c035008d1f66204905c854f19e415344418cee1102222c6770889110e33b8442887f19dc21f420f8072083a1cdc03b07350bc634e82f089a71a6c26944cf8d36133a3e7c69b20d10bde34e82f685eb1a7417a42f38d3a0bca21ec67708791f3683289128af319d42bc45738cea15ca2bac6750ae91ef63f787e08f671fbc3de478f8fde1e3a3d6c7ef0f651dde3ff87fc8ebb1ffc3bb472f8ffe1cba37cc7e70df11bae3fb86ea8ea71d743a947478eba1d1a399c75d0e651eae3d687aa8f371eb43cd47918f5a1e423c4c7ad0f111df63d6877c8edf1eb43b7470f8f5a1c3a3e3c7d90f8d1efe3ec87be8ef7)) (q (ReplayFast.packedGroup 6 0x1d4c3e39384a7eb4f1465f53f38ca61dda9f8c5d527df48ec2ba53ed8bca35129f5c2e3117d4fa661e93e785c626d29f2c311122d4f8e1888910a7c3097411053df8fd61a5a9eec19710e94f6e53f830d11a54f66547831112092ad655a8ab927af19d49e253d5a78a30c274ac0b31d294f4e61793d185b22c5a9e7c25904414f362f28c2ca79717942f38958a7932fdc760c6991d822fca9e3cab511aa2a0455c92250cea179c2af830d24314f1634c8ec18bce4f1274ace951d7614e476051e9861247a29e2c55f243147a634e91e8a7870c2418888fca78330f49dfc2d916354ef66a985ed1a814eee3618aa0a70b1754330855f05ee2a129a6ca9b0bce2a5a912c69d0d322a1a577c69924492b8e34c8af295c32bbc57085e515c52bbe2f685e715dd4bde0be81b4833b01ec0ce472b831a1caa38fc1ef0e3d49661a992f68117022c92c5289803e4a22926c5f724994a6625b9298a1df08fc87746f581061bd29a5c5e72709118633f8460a69310049a44151861a0542983d34b26994aee27492baa323179c983407f80fe464293dc09f24f54a0e12a92828517027c14551cd802e47328e0c17723813e362f78f8c8ffb021c3fe46ff80421bfa9dcc1f503894db60c4936ca6bb06249ae4db9802e36e298cc17f26314ede2f39270a5cf1794973526784c2499a881c18f2205491e2779246a347060c8d140eb803a03aa3f0c0790fc1135e0c484d6a38706248e153b58bae42b29d9c25904314e969d28054a7630ebc21693af867a11429d6c65f09a54eae09984e0a75304cc9d3c4df0cde0c1a9d2c06b04354e8e1ff825d00e94e86204853ca73f19e434e830910014e760999376a7370a7c16552b781624ada9ccc5f524914e5e2f68572a37719b42d9471b83aa1c6c01340f98cde0b3a009c0f9002646ea9cac29d0605424e0f99092a7270fe412e85d90c494e461ff818f0d7e14b29c7c68b0862146c23f538d8a3649029c5c30910894e265bc830d12094e1e1868906a70b0d5c9384f2d9e5a4e142f785ed18f54e167968d3f0be6322a796c5e50bd2179c63e4461892210942304e4186220c4c4f74e379c6e39047964da19cf236b40768da0a7071a0c33f8d509b3739e407b80ff81fe366a9a9d1b50d261a44929534986fa4d4a9a1c6910aca16b23eed3431bee1f746fd5343a6924d0a9c0c35319114dfe1a98c82a6fb33141ab8c86a4cb0044932475781e2029c0a1807b0ead4dee08480c4a6f30804119857b038d4dde21684dea6eb062409b415189da05429b9c4ef09464a8a9b8c86510a60b6445d526580f24994013536f82020204013475782da1d5c8e0536d87ee1364296536b8ade0e942ed5369858e0afc98d46238c462fc42488c248c47123424b8bfa8c43188403986229d07368407a8e82a6cf124c24c849f19694d962f98572a6c70564029536189d2109c21e53598fd613a42139358a4c7498c2a1535f899214a29aec4d902714d6e15692508dcf01ec37353598f0610f271bc14b028238da9abc1930a854d560bc845b01a54d4e8038383205136e60a5807b008536de21584509b5736d46dc83751b6d1b4e1ba8daa881b1b4c20647a38dae1a5a284c7050f4614229a8c66909114d3e36b843ca227020c0f6823f0dd6444c36c8005004d4d368038385205d4d2e1bc837f202d4d261bf837d20814d1e0dd8806a243091489052998d264a629a2cdef06ee37a26f8c0f302da067a6cccdf1076e3662992c13326494ae627492b8a68740a41c3902ea6831f2c3f447658eca1d8c38086ef0012034a99fc55f0bce15d299ec66b0cca12128b0c55d0ae516d612591608b6316d433285b0a67738140b68e009c6738cc79481471c7938ce0a581411c654a3637d80d09b6310ac9134d9f874e176a6cec04f07a9364e0b9928c9b2336446cf8d8f028636726c8cd911b26051c6d84d91829605046c853398bea15e286bc42521ad4cde212843c9b4b03dc6d2533581e2366a999cda501da367a73cc10101fa03d473c5331856e3d72997c5650b654cb697f92028f231a0c3c890d6a657109486b853d0f1a1e9218dc16f06354ca611f88068e3f03d438f532784424c9614f8302a64710bc22753218b3a1d82880c16f2201135e26b813ca63f05dc05180ed23814c76219931b869619c298cc10701c14c5e1cf8518a62b04f40b15313986a184c61d53118f8e1e6241bc3910b9d20b641b803f10594c3e3f587b10ae542ce276869b053204a4859530d8bee0efa985c42b26131a4c33853018be64c02983c35524e14c1606d8693260710c487984dca6030d4c2b952ff8bda13bc25092fd86aa48ba21cc65f087215ca97dc7d30c6d4be61d383d2a5ef15742f98573077e4bd63be87b6a5e70cf42be52f190021dec1e252ef8d2611fa976c3a107a14bae1ea855108954ba627890650fb14b9e2fd85610b9d4b9608081050a854b8e0278238a5c312ec91852df8f5a1f522a0c4fb0a813c063c0878d08bd3b7e78082af1dbd4b7634292db8ac241ca96cc4070c614b5e2ae867520e54b5696a8e290766388a96ac3b5076e3c1a969c40921014b46931853ea59f48cc92352cd8cc64b2e3c4843ca5930e5483052c782520bca962c0a902c94b0e25a9210a583157c2ba52bf872a173a95ec39509994aee25292b9884e10fa95bc425092610fa95ac69d2465) (q (ReplayFast.packedGroup 6 0x29ec4884a838d1a1b0253dd3e1279e0d0c104839114f604a48ef874f0ea21fb43cd91d709a6332c21186570852326434593f70d2d29ee34d8679179a2e7c5e78427016629ec21f87890fe6200c86f85ed178e2efc540c6890aca16da53dc4a30d8a2ee2470c3a31829237e33c82090722485c36188df278a32fc90b86c311be0e441048679278a30444ae8391041219e49e288dd1701237e3618ccd182a08244888391170a237609491d72172477a3e3c4430f3b1e243db42f58cc20e8c1048391244a1f1c90b82f515022ac446a8ab9157604a42f286518f3a193c32885d52622134a3cec7fb24321e4c9d642f58746198455087c70cee485c91293cf068608241c888df159a0bd447085e515de4864a0a85fb0ab62a1c46e42f58cee08248fe82f50bca1ddc3fd92190fd61e4c32a91d70d2e04a425186c515050bd6544812923ae1e743a982f505ee0c54149829914f61a3416551fd8cee2a2c57a81290bca41d48eb4acd84120e4456885e515de4864a0a85fb0ab62b34543c6890b6d237e5438af1159e237c8fe81290f2e1e7436287ed0ea62b6417b84a324db196434b5217950a0cf4a154a8586964bca3e3c20907224f1c33b87c715c21b0ca0148db8d220b2a3e3c677244a1fec3c991fd278a1f1c5428acb0252236a8feca87159e237c09491d68cc30e8c8fe921724da1984a37d3e515414fc69f892e68cc347f41d1921724da19845fe546b897211fa330d46b0cf247f41d1921724da08241c88661188630fc34c946e8cc319e410483911ab2355c34c85e50fca48644b787430cc202cc15354738cd6199423f546b874647f490b926d157e0e4410491fd0746485c93693fb15f22b8ca35947195ee51be2f2877724321fac32a946d894e1a5aa35d26d15e5519e2b285bb0b5951961669433830a04e2936c3910d8a50cc34c926d0cf2519418893f927b22454484842728ce51ac36091d50cf61a34344890711d2243c83082950ac242c2a35c3272809519e25186a904120e442fc93f10ba551969368679286608441a18209072251945fc85e515de48642fc85fb0ab651445fa5465a4da19e4a198211068608241c894651226179457792190bf217ec2ad9451121d5196936867928661a6410483910166519493694670d8a084405983911846305c2518427087e1e043c9906123ae3024093946b23aa0c9ca34546b8d6a4c9ca34c2d91639519e1c8820906860844a19926d28bb19e4a2e54658bca518e3f2921928c31d0c33082a6a8bf027420f545d9882179457792190bf217ec2ad9451186d49b6a198211068608241c893fb153e49b455d93d90bca2bbc90c85f928b717ec2ad9451156d49b63628211068608241c8945b153a234c3548a951526128c93692e70ba6175454c85f90ab65142936c4270f8a1f243c2879b24d9516e1c8820928b31b1434c8a9d152a179425194578eee48643f594558caa1a5aa29caeb28a31a242d685b70d8216ec19381dea8672fdc48886c515360e4461e80b3184230542518427087e1e043c991d7024e50cc19393bea867084499393bea42f47f41d182090722485ca19540f862224529fbc48b08fd4fc63e293cb8f0a0a9421f526da3ae052421f52178d8a08241c8921724da4fdc9e593d91d814f2ea0793cb121a157c9f8544f8f5a15d2a21c679278a2432a07c67906224f140598699185a17943f292190f0a197ca21526d97ee4f8c4888c21016619e461d8c3d182a30ac251869b084e17b48fd521787222a54570942d1536234c9fd940f153e2a5c54992170946157c21381490baa49b421f5407a80e2a820aad20502a951362ae85ed2559512e2059262a8931f0ca23c7d30c6151162b09218a887128421f5441813e0a3aa1fc325059950f61888912a87726dc16a8b1ca3fb0e748fe541b8bce157ca0d9190a873109c8eb90b7087950de11a83d4a86b0d5491787eaa8672a84a038c3ea3fb0cf41a591fd286315f4a15c235285d47f68fe8235067a08441c8942b082e0f52a15c075041250c41958325285550c61088209264e1b0ca15caa12782245c33c8311278a4f4a85ad0b50d2d508e16e89b4a3fb0e8c093833d069608d4a119427286247f274ac11b1d2947f633c942b04120e4436193f723fa2fcc9ec93c4a3fb128448b8679062202cc9e291fd18213a5626287ef1b4221b44178e9510e550c62be942f8c8a0f52a14c7930f49508e093833d069608241c8942907aa1b0ca1186450af9508e9fd9422a85b4f6455a5217a69a485c547542b88261ca2a14c6c315e5509e3618c3ea84b1e4c8eb5423a8061aa49ec921795262a5c8eb855f242e1e625ded3c528462f042fd8bbca8474f1457785e5178150860738122a83f0c248ef541d80de06daa0dd23b0ba950662f28aef282f17ec663541584120e442fc93fb15dd504e1b38586a82317942fd8aeea81f4f1454b540d86aa427aa05c0cb08bd50265c28c3b180e30ac61e86230d3a17b433f9144a5272e1461d8c2b0d3a0a5c2f69292a1c319dc40192630f121004870843ca80f4f949eac67927a9501616c88e89d8319e47605403a70a2bca8eeca97153e2a442af867f23b9500616c82c916354ffe3628aa0a7fb0a543de87c4a7f719cc33b8abca7ef4fdc9fcc31112154fde60e86792789446600e9118a4331a6490c5385a78a2b9a3e3c6ad1002) (ReplayFast.packedGroup 6 0x29ec9e68650a3e70cf422546618d322b8454286510cc14536574914d23bf1b1461f514d85fe1b241a586710d1a4f0454d50e1982a41846034ae984122abc5744ec1a7c62a6a64dc17d02712ba636194270722501a557c361069650c2542c6730cea2b924e6c41f286d237685c82f68f4b036424042f587460d0c104839105ea013c46e91df182604f40b281630326031c0d58115020e12043d28ae9155e19e47608cab21c22a146698c9b229a273418485bb2831438633c93d49d8319e49f093cf068608241c890e117de3b045408c9b0bca45341848aef0bf62fd28a6cb9b25222e5a64dcc9b252232ca760cec106122de2870c679174232a4667935706122a049fa4aaf87222acc5588aaf25222af2574c3911962329c64c929119951e9657487a5187e013c609813d02ca02a41048391188617945ea90b78d3219dca314c1380de0882573c187066d25b63ca92028f4b4f849e7804f068608241c886c50f4a45345738a811826109c85b830912da2dfc5c184a327e142de34c867712da17943bb87e515de1e9c3c285fb23e6307a4b6cc3512da308a609d2930cee304ca088c1695cf19dc9ed8ae70612506c5c04ae78cee4f142138699009e2b9c61684a30bca438485b53db94f64a4e1848b7ca29b1e949f086c5279e013c1a18209229a2a0460a8427184225b4619514da29a1b1433b9292a1c3064c8705293a8124f6c94947a5a7c21b1433b93cf068608241c887a518324d5c5408c4127ea4fde1848b88a7eb179434c8aef0ff617ec3c9874d179234ac830919327b633c29abcc41171217941848aef24324f142fd855b150e34ea3d2d3e10d8a08241c88d1b179e34c46a993f50f4a12842059357216d4fd618487930e9a41848c98cf727b70c548ea4ae9a7fe1b245748a9f27c24f3c027834315022a4c2138a95153225b6251896c95d32b84104839115362ba454953d596f20c249fa51df91ba1b0ca1393bb177a477c54285bf242d4f1e17189aca42f0b8c4dd51df84120e448ef4ae7983a2b9c5bf51dfa7aa2f561848b8a977b1b0c6224ae786124f1246fd0df15d9237617a83a315ce237c46e8bfc95c70b9443648dd91be485c46e8ae31506238616c8b0e91bf485c8ef88dd042208245de8bd511c2237c9e1c2e510fd4eb6172887097ab0e445ea8c1a977b485c8ef88dd042208241c88ae315061b144709385177a2bcc9e8538585b22c4a4e6c2e31399485e5fd921711c248963628c44a42f477c1088209072230645de8c410bca17548fec55f185d42de213804f2496058c0548127087e42dc8eb51df97ee30fc60a8427187a013c5718a830d8a3084251895723b31a5c685c6811635237e02781ab11be15445dcc33d1b39237e0b188df0ab12386108834306ba1b244708bb895cf0e8c17a88dd0422082456586c3284e2b9c5fe839117ab2ef49ea86a90baa157c6184af38bce4762573cacb18322fbc1a186c704120e4457386a9181e3044251855f0baa1f149e58423084a0b641728bff1626488c4384ae78cf208241c893c518212b5e09391d691bb084410488dd0d522b9c5798ad5157e013c1c88427177a175432a8af9094e2b5c34b48df87da105446f4ae795ce2b2c108834311c20d745dcc34b28a215f40df85c695cf2374354821104120e445dc8af3157e2b545de85d50abe2b9a5dec427009e0e443e287c90f0a1e6c8eb812702ca02a4221834f1b3a0fb456c4bb991ba1aa4104839115362a4c3628a8f15d3013c5748427152e157c2ea87c50f921e143d591f315292ba6213804f15ca157c2ea87c50f921e143cd91d7024e0594054835508852b8e108804f07f24e4c344834906960cf46ce8ad905fe19c256cc16502c6031c04e8ab5834601d246ec2090722237455a8ae315962bcc9fd8af928e22afa56bc7eb0f061e5421f91d70152049c0b24acb86ba013ca17834b0af92ad646e8211068608241c886c327f6238455a8acb15761794577945b24312b2e361945915952a0e1938a8295972bd42f28aef243217ec2ad9452956b1b140278343159e2ae45788ad9084e128c1a5945115d225b686f89578fd61fcc3c187ab23e5238636186c5009e0fe435793930aca0d2419e86711b3a0bfc20f809d02c523761048391156a19dc46e93850722082433b88dd278a1984213869b009e2b943618ae10eee1f943d3878523e61b1456b48dd91ba2bca46fc12f00e923761c882090cee1984213869b009e2bc43618ae10eee1f943d3878523e61b1456c4661959e4f1456542f58cc20bd43a8d3c327b50bd61d1866127c24f3c1a1820907220bd433c88df11c21a645dc88dd0ea225b42f28777243224d43f5865528da25ba3a8c6990cf21d442f2865115de486409485fb0ab62f2c2db869117ae0b64585475197aa04a48ef87510f36475c66848dd977219e49f093cf068608241c888dd12ae2a0448985e515de17ec48749578d3219e44ab85e50ca22bbc90c81290bf6156c5438b8292af2e1c09491df0ea21e6c8eb8bf891bb19e49e2869911ba17943288aef243217ec2ad8a87177a04a44ab48dd9976256446e8bc097732df45f78909052e1a6433c80b3182e1794566c7e515131d0c1534a7ba78a34342f28aef243217ec2ad8a871a1523861d1866105ea237c4708a7b12d2237c53d820907222f4409491df0ea21e6c8eb8ccc94f7)))) (q (q (ReplayFast.packedGroup 6 0x17ac2f489e8a7ff0c4c4f353fd861e28429fac295054d4fc6348939a98f731ec2fa85f3145531ee52f85f718f54fae2f585e9145141be8378230a7c70d2c19e891b8afa16fc0e2491992322fc20a7c3a3029d246627989048feb1fd448d891909e224a248dc4f309f2312a3fac4f509de13dc48d414f8fea053c9eed3dd27c54fa649984f918a94f8e5ec84f912094f7627a84f71205053e361814ea7b72fec9ebc8e1151d053e5fe86c30d8e053a3a2c5e717c1053e3a2814f152a30940df93d585c626ba3a2c533029e1d140df93cda7d22a6a3a2c7f50a66053c0df8745122a4fac46947458d32053c0df86770e8a0d0c9e68be9153e26e42f480b30622200c3c49247181610c49ea848b25de0b5458f53d586a211129e6c699037e19dc2518aa101660c4469185e910060b8c17282d90f12261441a9247087e26ac2119222829f1d143fa814f1842242c9ea86990cee2a5460e93cd17bd4f562f485e718dd053e61f87450fea053c48a93c50d3219dc6178be9153e4f36188880127931ed49a553c58bd2179c63f43c38126014a0a7c14f0e8a1fd455083c3122d4f062f485e712394ebe3c48444a69b19fc60643c3a74e136c1a583c324330b6459043c3853e19c4349831101661a6433b8beb07863032870c47f243212220a7c6c3029d2b8616c8b0c956f29d416e897e829f1d140a78ae104121fd47608bf727b20e4455b86790722315c9a88bf4956f4fec5519351156d2b8657090e11879496691092ef2433036c26350e1829e2b8454d82e3037e26d2570c14f0e8a2a8436382090fea0e447608beb0bd242dc48a890f0bd219dc9a8856127f217542518ae0a16f0c4405990b69d8315942dc92f29a470b8c4d34af3880a49620a7c6c304121fd41c8814f0cf24ebc0a782090e8a1fd41c88d231d820c44486890315e61f143d6934a9a4708241c8934d21c210c40a782090e8a0d0c3fa83912432122c23f868f0d8e4f049e28d410946348a9e2c67926a230a29e0cc7f094631ba90ccbe1185619e434c85e92432200c32f8789087e02cca2150e1829e19e410487f5072243849d7d3d9279143860a787f527ca43829a8c5e928894386104839121c24d369eb8c3ea46748cc22250e1829e1d143fa83910d8e438461551dd9a4e123467550e18cf2082434c94430166300c60e8be10787491c2f49232829f1b1c1c887450fea082454f942d0cee2a3454b8a9511a62a6c9a6835715e6128c9e287c50f921e143be8445029e0f0a74ac29f24b91fd6099834909bd1d1617a93a904f7477417a834321c21b1c36193c104f601a4993818b069203249a881bf005e4eba13dd3bb2782477436182f5074609ec3a291a117f60c8c470427b8d861b1c8708e95053e0ce407380c900d609ec0da87f504713a5609c83068feb06fc3838e948e8b4f941a18139060e19bc149866908fe122c48b80b3054e1d143a387890fea10fc32b84270d2e30629e0d1dd0d861b1c17a90e107460d0c18083050cde04e464d80c9030a4d4419e83d5037e1c1c9d7ce951541468609c91a0a3bb1b0c8ee8bfca6a34ebc0c3818b26a20c1a9d7c301060a19a40c28488a3bb4eec8ee9426a64f05f40c08304a3bb1b0c9f291dca3fb0a7c1928300a3bb19dc5a78c30a3b30c1c1808187027143861e4864b04712d3e34c855f0bce2bbe8468574955f10bc22548538d1619c2352c7eb0f2a4182330c3ed083d174e1728872832310bc0c883610ba608d497545d3874606443528211068608241c88aaf0d92214c2e98aef0cc24fe41888913120e242433f92928cc30e441048343042206441b0842f0896122c3308aaf0d92214c2e98aef14f617941088343069615f40df85c728a21ad4993943a95df503ca2e45d38d92174c54e4ae9a5ce2b868ed90de8ba717941b0821104120e441a5857d046a06fc1ea85c7080251442fc94490ba529ee339869928ad214e108819106c210bc22586a5155e2a6c2288343187a1314085834b0afa06fc2e394510d6a165ca00473f8d022d3a352c42f06c22ba4225419184120e443528a7b0d4a47641d1842f04120e440c886c926ae122c39f885315c24fe4188890d120e2424579931120c12b8633c93d7279a2bbc2fc8a8327a1214e8fe88528e7f2b848ee46a5a3be509c8ec866107464d5c3648ec1153630842458c3d0e7e0c9c352473f885e0e441818293067a114405482a70e7e1e4c8705357885e47ca8ecc42f15d247ca429ca9f0cf231042f2940f24311a9660a869b187630ac33c85ed0eee1fac8ec428390a60b7c53e41918cc20e8c361942723e62ba49ab84c523e62ba43528699042208241c8834b067a0e7422881150216045c1418191064a0be4338867b15420c44486890711d224242af8af308524ff29abc661284e47cc574839104124f5c54b8211098a0cf41ce8451022a042c08b828303220c949e952918f5a4eda8a6d3dd12190a0e03a8283009a105c0504ae9896e030c9d749cd80e20ce2210c4210d2d198621783a315d247cc330836108a204e4061806900e212ec4e6466184120e448a6866114f71b14a034661874645348f9848b15d20bf417f812704220d0c10483910d924a4436091d50cf6198453d93f9062224244898907122a4a4e27e90e694f71aa48ee46618cc219e453d52918d5e4c6a53dd3d70d322a0c360868903ce) (q (ReplayFast.packedGroup 6 0x222a6a6c6c91a321a64a7393e5159231b46a6949f861e288a6a6c6790fca1fb4a52949f08a534661af8d1d09ce537433c8a6d061e200c3d587e50fda539c68c8c8f29ea355420484e7095a437c29e8d4d09fa1a5c2b28cf918c6532a68ccac90d9128ae51585e90bd6179451646cf803a1b3a527ca4f1a3217ac5284a4f8bca17c452750aba15617ac2f28a6ea9f353e42f485eb145d53e653585f7191953de34881db0aca16ec2d74ac9a14a0f4c322857d0cd619b4564909ca9eb4f9c2df94f38ad215f2a78d4430af953be09382090ca129662f285eb14b153b661294eb85b22c52a73d4e707ee4db429694e980de063c85754e78546064436454e58b760712a71cb731ab233f416f90c3117153865a884eb1651537e09384d2a8230a7ca0854dd8d363472962c6790fca20043a18731054e08c401e92c4a9b70a7c1938302a9b30a7c193830084f71a6c13d54d7853e5356193868d2821534e204803f0781534661d85f1143942ae6a985f114d5329e8558d54991713bc2738ca694d31a2487e4a2b9456322c2fb8a68a99f13cc2788920a15717c4536478f8f2e1e3c8554a2b8bde17c451554cd88ba531e3c7879694bf531c2f885ed14bd532e3408b6ea993090c87654c79a7e17d453454c58cfa29eaa61c15702711cbe39787eaa983037c24454bf85ca21e2a13c4f309ce250a0c8c191284d52f61878a1aa9770c3c50b549d861e527270fc0cf1c3d52e6a5c84eb09ce31d2a5ccd0709e231aaa5bc30f11a106463618190a96b02f42625411a8220c02a59c30f144152c669084e71a6d52be19c90ae81230244028419183223112a56d4ad1a0e13b44a954ad89ce13cc4a341918d860642a2ed0a706012b260ad84508323064455048d791ae23642768ac891af139c27988d698db517427384f118d92d4e5ac84e716a552ae33e8d3c83231b0c0c854a985b20b9442a4191867a0d240c8814f122e1144a52c0bd2785517663b84eb1a11516e202853ca8af515c5ef84eb181d515e27384f117b946862568575228b41c434b4ec19212139c4854c63853e4c2a53dc6732289064636381911d820c4433994a3169d0646760814f03220ebc361813f00e201cc8d0833d0692082463183110722112c245945714f5318e27684f909e61b1c6314191827e053ca2e86c729460644a52945b27a1529e3368300a94b04fc0df82d905c6516c4c254a389da13cc607545d8d865172a4ec7e5291f1d0c3d682a7291e15caa4dc42d23e53b067608bbca91b52346124ec19d820e8c0a7939d0d8e5222760c3a31d814f962b285b90af93b060a7939d2936053c9f293bb293a3b02a50cbeb007e288a760c311085a3b0436191f30d3219cc3f287ed293f122c86f8c38a93b17a43618beaa9371b0c48b549985ca21d2a4bc68f0ce152563618c30a8b3179ca2c549383b650eaa48c2df14e9523e1a780a908a152362798914a7cb0e8c9f2548ba916248c2788952a91713e42798c74a7cb4eec9f2814ea90f521c27884f312395226a448bdf09f2242aa44c4f109e6240a9f2d39d0d8619e45f593e5122e30c427c8b4ea90f31bc27c894aa90b122c2264955a90a31dc27c8954a90b13c42798924a90734a42788c80967332942758c4e946b32ac2758c5694672ce42738b3a925328cc2738a34829f1b0c0a74927924e139c2768928924f32842798926829f2ff4361814ea90317d43bb547f86aa51f69659270a8f70d548c892cba5961edaa3cc42728db109466b53ffa7fe234aa18c3112861239627b88e48d4b1a9434b53cb89d213d4632534f89d213d45525343816210fa576c4e909de340a0a7c14f187d2b2e2f98357254924f625083550879239627484ef1279053e363814e85eb13a427a8c6c829f0bd49f182f511ca053c622427b884e4a920a7c14f28da309c13d934315d909ee565827aa687109c251869907222fac2f490b706a210143bcd3cb0ef20efa85bc35125492bb60a78c1a91cb053ca3690b70686239456a8af915be109c2518acb075e2ab41f683f926862bb41a8934f21bd51de16c89f893ef0b644fb547586ae48ba9f8c1db27e10bd617a814f0cee51b45508a23186251c61878b4ea79313a427a84ef18c50bd60a78aa1279251b417a8c44a8db13a42778d0885eb09ec17a92e30502485a9e4cc45184e30c425184ef18362fac2138357087a4f243c350b7a16e30faa31c08f00a142de27b8aa1062242dc09f827b280651769f18c30a8b70a7c18391fd027151662f58a18a16f053c550813f075e01c403991a1041213dc1c890b728af17a45f551a18272468418253afa75e1eda0a7c6c3029d514e16c89f2a8a313bc47954458f721fa2977c7f10f7e161a3e5c2950d0a1f2a0a7cbfd029e426c9778916a88719b484e52ef8d8e4bbaa1dc29f286f1a4416752efa5de3112967c67716362c442f592cea5df053c27b8aa1062202cc33b8c3f1446309c34c85eb10060b643c48b21248e3034a1b843106864bba26dc4db0ce150de263930509794ea603781b0a54b19dc95252b78cee4adc401509b82664ea426f866f21360c0aa18c30f119550be277890aa85b10c4a15c69301b6120a95bc789256d506620b8074a82b0a1413e8074a823429c9cd540985b22d1298dc34926354d0e2dc85b10c9a4d0c849540785b227d2a01c677169d4fae2f393eaa803) (ReplayFast.packedGroup 6 0x2b3a399d519029e1344a1c92db06ba1b0c85594b30cee4e34a7e90f90d5a1ccc3f2874310061e6ca6d9443213a0a4c153940905ae02a41c8839d02c205940d1803d23a60ca4182820904ba08c48ea8a5309f646ba96dd519029e1344a1c92db06ba5396a7294f0a5b74e34a6d86c3213a0a4c96d551983222a3c0c88bfb0322053ca1c94db11c150e61ae9438aa2b23845fd54e7a9662a7a254c4a916d942968528a9ea96b4d8421e84ef16a150e60998127029e1b0c2688191038a15a4219885305260a7ca0483910afa16ec56790ab29fa2fec87c8a9f0cee52cc3fd879323ae3062a04c43307a60f341a6804b06d6107a567d40925b62b3c56e8a9b153250e42138a92a87319cc33e85612682437a96dc67329f653ac27782d9277e2c7458989f316321794213830f0cfa4b6aa04ca8f27fa43cca0454298d0219f459f5409a9f62fe45878bf117ee2fbc2f2951aa6e309b491b5367895a32da993c4a116bd4a4ea048cd2a37b0b6425190c6829f1b241ae814ea1f313bc2748d06a1e712b45f850e39a0e109c65a4adda1c62b742508abca1c712b42538ab2a18f129c59d50af89de13a460750a59b422c7c16a89b89b430b8c16c89849b370b8c41a4b6d91521284448414f829e53c432293e30799053e0c88133025e053c296936d07e20f320a7c14f079a19148de857c89a31344099909b16da1adc181866f1a330e8c2714b6d89a2426c09994e90a5e0d745b64c9585c6437c4d94b6d87e20e7c1e64ad985c626a2555c3f70a5d211e42384a1095a2aaa1e0cccf1952327420583c0958b13a4a1c4a79a0823dfc29c904891bf211c25084ad11224d9c64e4847908e129c562484f89ce32a2425c4ef09ce32aa424c16124ae047a423cc95093632d2268c35d15b2064425e84d10d8629e42b4950b018e15f407181c504062db44238d9b11be2142423c4bd152a36844278851109621244238a7709d24a4a5b6caf5036e01bc10d932695eb027487143c189ce0f0256cc4d1032212f453c950b05ad2b162478ce094f31b0c0c894d70ad215f40e28203158a2b64090812321f206a453c951507a92b6692b80e700de42ba562c3290656039c090812302ae43e41e983d5073a2b62555c495193929e61e983cd02b2107c03990ae90bf1a0433e8b6c89a3149c3648191029e0f3432294f283230d7c0c84499817a431c02a81648783453c27e896c84570e5420284d08323318c0c8822b085a4e7428d8a7c84570644361885f1a32429424c842b2186112c2458a79153e2a945678a2b153a29d43408a930d2e29ec3f587f115361d7436a8a8d08120e5431b83c10456279a24cc85f09322aaa53ccadd14f20b7c42644998916114c05e88df15ba2b1424c885095570644361885f214a34645558a9495e315842fd85d095572a948798af115a62bd455594e7158943ce53b8aa5153a54648734acf8d361a645674a778d0219fc53b50a58322346436194b521e6430c345842b214a0f4c025841f00e2148c1f794c0a1e752d4215819110be346454a8db121860d0c87984fb153e064468c86c310be2a7454984e726e229d2268c4e70a7a50a4268551b89ce1a0453d50f38d16122487980df00de0cac8575519952213f454954b5885e29f622594b508a1064642f8191085a4e74099845109f6138c060909d0cda0a7c48d83a314fa2b7aa8bc5b30b5a07643134a7d95ee2be45568a7d09e24dc2631c29d15ab0304155428395aa13f4563419190be064421590c308a2030457c82830ad2318aa8ac39d083d237e46f884d093e2b0a46fc4b1092e21220c8c6c90a4e06449f2885f2a2a13142258453084619bc060909d024e1fbc46f55158a4e06449f2885f017a114c228848b084619bc84e8127217e237e57c88df15921faa553c5f7154d2b263ca8a9b151a41ac5494aa589e2139c552419195920644060834908a1544e21681332a230cf4271485f86be217aa87c42b10a55436259849b1129542ea6d8d4d025e0382a84c06d0a5141968328d06aa03294c8a78a4690bf217ca80842d0266114405e94db05ad541e340867f16215416857830500d64e940db8162aa0702f416b550190be10bc22880bd1a320b5ea5482d7163d43ce097815b01be43cc1e954ff82c2059404781b6a9fb1a6c34c8d1aa9f71a6c34c8c14a9cf102c1ca94e2a8bb13c42738b2685af0b5c43e4d19853e0c9ca6d8301025e086c193829f06023534039825d15063464294846d08954ed6128821a9a3310ac68c530d8cfe1a045a34d4d853e0c9c346945d05a53466337909d0602062410d80730a51329e14f8a83064e1a3418093b50ce129c63fd879320d5222e19382cc90bf0a8c68c842d273a04cc27d84e307ee53a4297845521860cf4225848b213a19b414f891b261a217c6a688ba90bf329c1c883a310be1a6444586ab061e29c450193718d02439a445c88b09e24dc2969c4f125a5217e16c82e510bd4c3645582e51a6d419633c94b91a6a31d452d8395061e101c832930c9a33539c68c8ca729ea0d8456454f5a9ea17a42f58a30a9eb29b42fb8c8e994f329c2f585e514e134666138d191889353616b8b749a3334646a6834f06c231b4a4f8beb18361a6433c88010ef60e5420283bea9c713f44b69060a6e319e4400877b0546538c20492630782064c01e8167017a0b949b8488b85ca))) (q (ReplayFast.packedGroup 6 0xefa52cc7b70ede0e3a52bc4a128fd294e33a9470949f4fac63d478f961e21b45f6842909fa1e3c8a749b58cea2d3a1fdc483090a0fec29648e186a2403c80583b51cb50f0620383be866b031c0b0422b84c2077a0a7c06d0a5d00960a78025032304cc6834025832208ac5fb822b182a08ac55186c3247e34bc52b85f1004908ae0c88335078208ac5f743c1866a294a115c335154608ac0c883c121960cd40c890f287830a7447085690d864274093909b0781238614e8569213a049c84d8bed0cfe42d48a74335954608ac19a8c0f142a12843618c17053a15a42778a4f03822cbc84d8bff084a2ae43ea840b0c6d0cd655186c3247e296450b8025954608ac14e8569004a26d46124025954600941158ca1053a1b0c611909d024e13a421381c10af6238455c87970faa475c19a8636a57717942f58a1ea52713a42138c8f229d48fe25080250456328414e909d09d2109c14e8127055615ec054815b087e0f4c3c0839128492286038841a804b2a8c361814f03820094450829d135e0b9c8ded24310e526d6248909b1801228601288a1053a46f40e089b4a37b0b9c921887891430094450829d038226b4173924310e1228601288a1053a06440e089a905ce438e921886c9a3b0b744f948a1804a22840e089a705ba2c3486d82e710d52b2616e8854914300942518427053a0644399909d024e3472012cc25004a0a740c881c1248622846358ca91a3e129420488a113aa1064263803121c5009656480248fb71f6c29e4025a1a2070461d802508122f92012c879051228744da826d136a106401880251ba1438e0128df495932b24865c19117f52b260c8873314562b245f4509b8866214a19ac39106693476a048c8f95721e5a624c78921352cbe13689ac92db139c4b684cc95af2cbc95d4acf886619c2551cc27159e2a8c364822b1836109c277829d188a128c65085b90c8a30e486f8ab90fd61e5c3c19361069e0f3484e839115ad2ae63c2909a9547309c0c88bfd03221ccc5518d1d084e53d46478c491572132c5704aa39836064439994f51545426e597843ea0d70d241e9506581524352683c29d213932861ae94f2992b1e4c2674c4986a212845628395187d2cbe05482aa95c30d4420284a121964d823edc7ab0fb52a8e5648bea8c6b102431a4a27860e48fc18147d18b121ee63dc87d091c309b44d7477984a20c020a7c779153e06441158133029e23843bc8a2715c24e345518a8f0946426c27d8a9d151a102429e8a910f4e10943c1843f01525372551c4f109de2a8a513ca950ef319e40c8814f04562384099877929f252cc5138ae1271a2fec2778c41187a2fa46058699081212343bb87a70266498c29e819309f6058c9d293a695c308ac47086c895631a646ab4a278ef23092470c133213a19bc9f184e28ef308ac099814f0322289c9c686c329b61de44708ab1061e514a558c4a309de28ac33c946915c2102416c93bf0d32498c0c9816113e602a496747798456289c0998778954f19fc3d1909e954b0d4484f4a278456053c5678c270d9204cca218a270b7216fc5528d230bd24f9a552c4a3192a1fac2778679293e30fc34c877694a706445f84a27a5e6485427149f78fe21efc2c449eb880213ec29e4779a9b653aa399d3c9189108ae115814f03222a5456e873315262a944f58a8d084e2ac41ca8a9a8e6708ac0c88a8e845708ac0a781910ef22a9c9e48733144e1aa418789f714a629ac5178ac9884e0e5455cc4a115630d442028a5b087927de18789f709460c3c35493c9280e0b6421389fd06a210141ca94b514b70efc3bd8786944f06443bc8aa70e664f245138c1929f22cbc5f44a27a7924e145708ab909462b22399ca5b1942289c3998c751a620d4436190648e6732845138732954f0644a8a477983224a4c9e48aa715620c3c539830f13ee128c18786a9084e341c5368351080a0e543bc4d07861e501a558d2750cf22ac4a7c88030f12341c63584a106a21014222926325e202a40c9803d02cd341e6498b2f89422b261a8827a95632ac455cc2d9157217dc2f489fc95732cbc2f589f495630b645ab84a305b209ec1a88b34954f06449498a27154e296e187947714b52a9e69b92750e6746f49e4867910061e2416c8b2916a20d449b0422b829e1ccc0c88add154e536ca6c81270d8641ac27d822b152a2a4c9a7842715921e9c29e840b153908ae5518ab1157208ac5594aa78e662a824f5d401154e27aa399c14f0e660644a1c94fd297253e433c94d529b6536409394b310061e6c3d58d0720d613ec8568c6b080a128429e50ad884e1f3a835d0ad1505341e63a90e31a0e41ac69854d5832250e4a5c94f90cf20a7ca5994d5213953760b08165011e0152a6ad4fd10061e6c0938d2123ae324c1ca8d56a87353f4a5c94f91952332c51f8c55061e0e5466994db29de5362a04c42720d51cce14f94d50e6534261a88ac499431a6c34c8d02989711d43384c49989613c42738c489897312c2758ca08e67053c399834f159e527c9e494f51a12306c251827aa5b7195c952525b8aca496a93ac69929b934269e48d091236129c13d4a27a4ea17a42f58a26a4eb31cc2fb8a56959f06445fe47338e661b2248dc35118ed1cce2b4891a89a3146c93a414f8e662a7c1ae814f09a250e49c694db0d860644a72909d0526) (q (ReplayFast.packedGroup 6 0xf2e0128c2f020f0f2c0838623053e53b21e5c623053a041c54a42d789d22d42083c623020e0b5c1e5829f277d0f2e0838c3c85af041c311829d1535041e08388710c460a7c1e590c305ae0a7c14e8a7521860a7416f8844820f0f2c08388710abe179c34c8623053e0a74149866f14ee438c27394530cea527253bc10710e2188c14f829d14ee438a1e5c19110e2188c14f829d1891041e311866f2566188c14e81070cde04cc8ff851f09c60f2c05e8521284a1adca82487190e251a48618623053e0b5c6a6547780aa058aa34cd4d296621c42af85e70d32188c149866f0cea523c3f284e71832188c3378871053e4e7409992b309c6147ca8183cb88a205941e593b09a9b188c14e8a9e94e31a642758a708c47188c6138d4d0c46535ca7654478ada19c29f3c13306054e1624d8ac29a9b35343118ad515294b061ad84509a9b188c0c88c2690971a3c87e46239a9a212c31182d91636535c61f4d4d90964e1431184e714a6514ca6b8a22994f4f9c8a7484b8c4612b49608a9b1a9a212c31192c1288e329c5505447a1864fbea4888449a9b4e1431192c11a9a535c2f384e70d362b1c99693a58cfe29ea6a6d3850c464b0453bcaa114ee139c54884fd0d86439c54e4ca788561a4c6a68ca708da43f422553859a5e4e14a6b8c1aa70b188c9608d2f21c5188e31193850d2650441938c44a70b21c431190c325824b1616b8a9e8c474e1431192c1258a049c54f94b309ce1a6c3cb86750ff61e4c8a794d719fd4b16a6d8c448c474e1443892c1153e188c09392c48c47139c26493a50f2e197c2af862319ed4e96273869b29661e5c33a87e5163e4fbc60552c5a5824e141838209153e139c34d94b30f2e28849628295163d4e166978c18a6e734bc69052c195aa212a90cc5e725252b5e84e81570555212e0c888711a5e49d44258bfd15ae30fc339932d0bce20043da9190989348645504ad797fa212c9608c49187e436c93a86730bce1f943c28c1b15ae21fa624cc3f17fa306c42584270d52128c62452c1987e157c2f38b210d024682083c133032219bc334829f256647fc271851d295e01ac19a83a30686537402a8163022a041a8dec69321c941d6219900b8ada525a535c357275e4d2a438c19118891f3e219925c8f2f17d42f38a6a83231e5c01281910f9e2a5c16c94d7162d1f3e01294d7053a2c5c16f924310e91e5e0c88025185d134687b924883231f3c50b87cf10e21e5c0c884d10cea30846078a9509d251c2438c87103221f3c83a868b2822402a83ac32720170a7458a82df237921c661287cf83221e5c3e7907510e2402c4f3868b2822514a805c3271a17514c4f348718f2e41d40c8900b0d1621c4a0885f51a1521c634594110f9e2a6c2518a750d0221c2805c79709de41d4193900b05b2294c58d500b8f2e064426887cf004a17d480550e3a70a2a4a83aca2103221e5c3e784d129fa13bc54f8c3d061e157c2fa8675182b1f943d683550ae5295e3c990ac8f9f41d452b8c1509a21f3c50a4c15a0ea295c60a84d10f9e4e9260ac7cf09a2438c60a47cfa72a049c8f084a3053a13bc213821b04ba1f3c8ea50e389de2d3c2fc91d509f6432a52bca5721c61b0c50f4c49a58231243db50e38bda0c9c251937321c627ca52bca57288e1b0c61d544794ae17d419384a325261a043618b1ca74b1b0c60b47cf89f61f3a52bc32709a2295c9b9c32709462c6c340869725fe1faa52bc5f509de295c25185f51626438e3409292a0eb288461e85f509a213bc60c8a57884e295a5a7c5f50cea41d45a74a018d8631023cbc19117f61e5c5005075a74a341c3e94a0194021a2ca0893d694030c9c9eb479797f606443458797053a2c3c16f90e28f2f0c9ca084623a9fa19d4311855f14d6346c18790748c471e5c18795010c4628023cbc7e510064fac3cd914f16a9188e9f58796832306446128a171842188c6004191804a06442fa945914390646a2394690322535c9b98d0b28a54dce2518a9b14ee4a4a9a0d3410d2d342e2778675061e4dcca388d0aa8d3511c27781910cea302c61e8a21153e109434c85e70abe0c3c40187e50f364fac58f829f29b634bc093914f183128ee2fa85e71475511e5fd8bed14222fdc311c6230cfe21c62fa929283231b0c0c8802514be21c46108c010c4619fc949c6970fd6341e3d892c090e30644612478f90da0b7c587445f8f1a1fa20c8c29d24861e3c0c8829d2a16341c093845f094621c4949445f824e117c58f529396264a4c588487189460b7c438929310dd117e2778c1910fa302c27e8427094a1a1c22f478f853a490ca8581911a0e049c3c7445f819e117aa21c42908bf117c26754398f3a4eda8f1d1e3077d5096099842d1a31501e20083d0a80352ec54a4335836e0cd29f7c2950cea4fac211948ea7d70a5434387bca7cf049c0b050cb8942432a9e4c76f0f6d4e9e2049262a74b157c319822527de4b3a52fca5f0bca17ac2f38a60a69f1ec49db532da93e2a8283ad075229d4c462778928a59f157c2e84107820e1212959c13323fe138ca748aaaa47f1a648469270a197102c99650b5a5fe511a805ca9b15262a5c54784a106aa139c213947c8f1f1e3c5f74d2f82664272647c5610d0a17ec0e7858888bf531c22f4c7b87ee14a2597d3110b9d1f3e64787ce957304cc9594aa3872a) (ReplayFast.packedGroup 6 0x1a4c5674845a70651f2170c84505c15656622959529dd566e5649599930a565e16f883495930b9c564559593760b9c16e887f21b62c82ac9c48f1815348e6918a8ca78f4f1c549525d85364972117c20b045d53a625394e8ab231434920558f89d213ac5ec558d817a4b825e8c69d0d322f42a71c4e729c52ede34d869d176d562e1af9589885e1142ac3c6070bb956162fb85eb17c9480e3bb84fb2405560e9d99574ab03560465a84f118a9560627784f518e954ce52e864c996f10d426e4c77aa6632dc27a8c76a1bb02ec86e557f8a5a4db4abec18f060555ee90a93e309b955e61f8852e96db309c5f5953316d955de05d81b6aaeb0d0c2d8530988624c22128c25104ae1772ab9c5670c8e19049799208aae3082c17848a180d22282ab7c18501c13a0e097815e80ff006403f40fd9d0603f40768dacaadb0c2c53d556b830a037aab4c1890279559e0398218a3270c248c9556584b60882ab1c5cd04195586060955f88a2557633782aaaab70b3c165818b01c1431e25690c6aa5710cca9553fb8cde19b41a653d180d24f426cdc67927f525fe06d91bd0fae4872422cd9b108a0b9c4bf4aab9556138aaa3d4f51a6e2be45eb95472a6647a2aa3d54714e5364e22d8d92aab3159caa29208aaaf0e8c1e65555875a4822a95c29b26114d66a959358a8db37447e683791fa121c6438946d1951147628e95538262137aaa8c6072411553e1858b8aaa9b1f042e8550d895a5432aa5ca9105c626aa56ccad9151d55260358069066d2b1e55f8adf158e13bc84f55479aae082c5eb55458bc2183410c446788e6119c3384a5d80d601b43154a55907612a2524ca5d14aa13f452450e18d260cec870554387e2106aaa0c62b0c9945f60ad917caa7f09840f0553d8a4e138c098953b8a5e0ffc1f8864caa7305640ad8124a227007c8895537885a138c0ad9230aa0b5414a7f4b6d880a150a254c4a916da12bc65a55358a4e54c429753d5a7aa2a52a99c4ef09e2315aa98c13103460582249d425092553bea778aa0aa5f059c0b281a302795476a8e9367894e4d9aa96c433285554ae5f5835117f954a602783d0aa4f036c16455258cde0b2aa91c87f188a0b945505521898e488c25e51e98cf247a2993d3271685547e8798bfb09423092879c4a721e5547666984a11a6d546e0d58558aa03217c34b5359988a30e45fe8c1b26b2437a451d501184d227e45184fd113d488634a867085c32a7c4dc82e110f90b6e58f89b905b621f25d6c0dd24412e8e5d6909f174554660368071036d2ad60d48ab4aa17060419b550583060582a81c163022a059290bd217154144f6165913d066d54066068beb18362ff427e8ae09b370b946cd54f185c626da9ead3d5184936862028da0a9df485c62254a98bde29eaa3ec67d19e5429651a90a49b430d44250900e956f159c10a85dd0bc20fe41a4833d0afa2adc0e181bf1b424292a29c567042a47f61d285e09b43159c10a85dd0bc20fe419e83490afa06fc0e18a35156f085414f94d923fa49741808323231a01d431e8049047128d66d08ab685eb0bd451a5425a8a61244a2984ab10dd305601286c70a22122c60a93ef020e4dcca1253ef88564f0e1ad844aa6e7126c6064c158a2230549b984a717ed4dce61e8c158a223054253947c982b2fec28893ef14be4f0c2af810728fe49d414f867529ce4dcc2748c14a8a72fb424f886ca787009486d829f09261a4c1559411213a0c94191815b28a5124e24993c2a8ff0a7c69747298e520f42249cc0b092621f2394c39d0e514fbe288942529de318c012848b2952122ca3f93eea9df53bca128511094e4f5a41dc4a7096620eaa77c29d284a1444083924329d7129c25988929933129c24d8c98a9d3126c5f654e586aa48faa6ac42709d23252a63c68f0b5d4f0e64e849d11214ce610d91e09b4f3c1c6d3837d1e0549c624291ab08fd144601286c70a21342e2af93008a23509428893c3020e297c685921108a60d3ca5287eb0f6249c499c8a6ca94b4d3434b4d0b8a22509408394a51a1533f633f8cfc96e71a045b954a9a95251fe86180bd035651fca5dd25702c1342e6858107154152d6a5493eea78752eca128511004a12ec25a94b52a164f0aa5dc0250a22342c25a84bb296a542c55054b5804a144425d94252952144401284bb284a342c9f754b38266138aa29c19128a552be0d28157144d51fe05e811ea8e301ac0348338a683157c2e74d19805a081a685cc630a235094a3f829d053e4efca57947f053e0a7414994251a1634642884d0b9a1619d487184e9084e51c42af86990cea29d43409340a95f5094a3f829d053e4f5a9dfd3bf153551fea3f949f8d8e0092a4ec699199951fe52f8d2f28fa041ca3f949189d2306aa3fcc3f1836109ca3f548f884e10945ff547d820e2ff2288c0250d8a0a7c337813323fe14442a78163295e01ac02a4d198cde04cc68c54698bf6504aa1cd43926c1514e98e83d0a84b041c6224c95992a1fea9e8c06d0a614ace95984e909d63152959cca909ea31aa8b8d0f724f13536195812f06052d3e93c8c3695ab1ed493c4a778d0e45c2438c427085232721e5c5fb169d064620a840f00e9041e3628025804a041c6188191004a041c1e5829f053a188e9e88a968323535c0c883cb004a041c9e84191820e009454b8ad50321))))) (q (q (q (ReplayFast.packedGroup 6 0x1f82838d0710aed593e1d085daac9b16dc2e0564ba0e249e28acd15904ed43de87b8572ac931b6401356478aba4ab291fc5e7247d591665e84a11a4d590e25384ad195902c649980b111c52b6e0598adaac8309f40eb8206a5ef4bdc181489f913e22aaa63c5c9298d58fe2b585dcac7b08540e3563b8ad6184c2ee5639880e48dab1bc5b721d20aec3385635865e0382b19c2cb059e062c98580e0ac630c9c9f8562f885a58b62719375a6ea1372117c30b045d58ae91793deac5317e495756278c2616b2b12c3831f9d588e1b0844aaafb0624abe56218d12184c2d7561f943630cc1058b82ac3b10acb0dc69301b61212850c67f09fa4282b0cc4bb08a548062159200ac2f46442539144ac2b10a495e561381b6048226dc4db060d561e2b59586ac23181c8e5560f84ba5542a92c6672a49583634795deac1707d416090e8ac130fbc1b951998cee13dc3bb4e319c62051c0a08e3a9c6338c40a58f269d17384474881431d1536e603d814b1b7206868cc81a0ac0f098c313560581e204040818dac9d7b3af41be8eb4ac07165c0f056018d7e2a1aaffc09f083957f60348071083957ee1c884dc85e70a6417940e5831a039299ac0fb032639e499a55f987be0fa472f55f7854243f27c9c16d1f2545ae0b680f11f2745ac0684f879f0e17347c955f58afa0722af9c25903bd57c6129828eabdf53fc0bf8160abdb02540db55eb90de065c48355e9984e21fc0cb8916abcf0fac1ef853c8c0b0fac30255e584c20792af1cb0d05b22a32af0c0db0245577e2b6836f0b65577614d897eabb717b4aecc675254619543298aeeabaf030486a55d58cde19a424155d386aa129cae8d1450af11f8e3f18586ab9f15ac2d755cd875a1372ae5c30d0eed57262af95358f6a15d2a24d4490b9d471e05e90c32a6942e628d91c68e1342e42674001806e00040028708ab8f3504ae2c5f31919570e10b821100491bf60e290cd21511bde0fa81de81734c7c05186fd0dee02e2ae0c099031e45ba370cdb90dc203aaadfc0990a8a550aadec5670bb956ee30485dca16b102c2f690b4ab7315ac8f652e98bde4ba28ffc079002243c277cc6690cce04cc77c91feab6f0e442ed55af841617529d0c4f1274156b6094914eab530a5c18482f2ab3f0de4808559589ee1112ac9c66d0cca0b3aac7d24920e2437aabdc425254f4a9c34b5431a1aa07229ffd40f153d022e121808aa1df0acc87750e18b7a43829a0c04f07a54b3e2f39340924f179c96748e591ca249a96ed43127fd473603d91cc9f1b13c47c64a858cf22a12947c69925b91c8e1278722a21f0074887432182de0c82829c23f20a51d9600e8764a2471614947912303a955ce39086dd004e001c0e954818cea5202950c675254155a627587e4954b13d45525551813a44eaaa3c4bb089954f61cf84dc8e1713b421380af087e1c2c0a85503aa06354c2f78c8caa0717942f48c90a9eb01ac0368626a83b01bc0388626a7c717749d985b6826356540e08130a64f4c1c6fd4131ab2a16fca79835d0261438613e86110c993a0e1b0857c826356540df95950b7e212c09848a3811a0152425c56906be15f219ac1b902cd04c6aca85bf242a0cd49f285652b5e4bccaa886c706760094150884b1146138c26e81312a7a14bc0f9860f0b61228e39988a2891f33fc2478cd296db564c5fd43358d8e0cd21fdd58f17ba13d45f74335ab2a16fc90a8e8321c2009419a95b7283a2db499383fb108e4d62993d3e3242a55eca9e869301b6121498ac569227b0cec2be4ba380d206a498a43fb8d2650ac06d956907f6068c0b14b6da1c256542df921527c60094a8f935909c6049c2b482a10afa43f433d932d18ee53d45e88a7b2a8d2b1ea768a94866b548caca85bf242a3a0c8708025050a09f4993913d067a0cec19a8847069e07fc6cd932d18ee53d45e887770d5a1f943d387470f0a2e8c5638297054e02a4092819316d90cd6ad4869324b21214ab480db01ba0cd2993d5950b7e09f414290e1004a4854a8f935929e60cf415090fd2b521a52870ce832b2a16fc2b395590afa4bcc90485e10c161834ab99327053e43f4a918ab521c2048c1638206a64f418c10390e1258b52d496250e18052015420d93269d0756542df94f31d0656542df959f2b6e131ca818127004a12f424592151b360cecad6922321c213ec0d48029014210049968c7729ea2f44aa387770f4e1fac29e90df1a5956b6aca85bf1d06009425e848b054243f4235957b26b1567eaca85bf29e6565413e8e83004a12f424585bf242a0cf419d81f32b5a0a8487e846b09ba4d62741c4bd098e56542df85672ab24bcc90485e10c161834ab98e832b3a418a741cab5040e56c401480551d0601d213dc4e904f544f62be81f322795506336866505995076a0e959f00d65502adbc055246a54caadac01702de1b9aad9c5a70ce156c608b8206a1c34384aa1864d0df20ffca9381d70c555076acf941d2a8155662b392f32ab156be2df856503b60cecad255ad898e12f4a9095272b57063c19b55a989ba138c28c95a7831201d2ad2c6910b654c9e55a8163025e01d401480a0a18f431c99355a3ab4608e289ec66d0cca44f2ad1c6070c220882325c64b07a156860be813cab3f031c0b35541aa3241a4aa0559d853e2b3aa3ec43306994e0e14f91bc959f) (q (ReplayFast.packedGroup 6 0x5b4e70296c71b1d00ce01996b383ee386a885d6cd1c1d43ee0bf817d1c02442c70146f786e63842019c0332dc6363a019c6f702fe3814080806f03be1bdc01980d710691bdeb7186f68e4716740f046f79c02363cb7086f71c0a060470681831c3205f4701806f03c2077cb72857f055a387488583eb049e1c0cb6a87a101061c8a37bc6f72dca387237bcd8f01de02040b490532dba1bdc0018005221e090c12496b31c165b4c70446f781de00ccb6e808102d21bdc013800921f51bdeb70801b006605a404096dd21e243ac701824f030e3832019c06f03d25bb4b6c86f703d25bb4b6c96eb1c0201a406b8032addb07a403480e92dda00cc6c756edadbe5bae0f496e91b1e03d4b6c56e983d25b8ab6dc06f03c15b660378e1b0ec2386c6c7806f0b3a166c70896d91c020de470796d103bd5b6670d85971c3a167470883e92db65ba470c818f03065b6470256e99c22116c2bf8169055a5b9e06a87050ed20da2b72c06f03c2165c70d56e380d200bab70c1011c0a05fc07a8e00adbf38040bf81011c091c8e3918e0aadbb0ab4b6dc06f03bd5b660f496b39c36363c03796d9264238441bc96b31c1d5b660c980cb1c1a046cb6bc2b110a95b56053803702d20ac488756d3a1260c947c541f9812e07e401756d1857e43f204ac095005d5b3e0dc96ccad8f5b1c70d56cd86763842b65d07d1c15454e12b9152ad930cec70756c7812a14aab4bc62f2d2e0ae2829c3e907ca414ab62c36f09095b0e70082c11c195b0616080e6ad7f03a407796bd81be3802b53c45508b65a9a18ec2ad05da0c9c18e8e0cad770df41bf8e150a8a385a0e8c57b06c5002e375800b03a15ade17696b5827e04dab59c57b28614ca604f8e150fff0e0c70747559c1607c40c980230142049403b806b26de001c35e857b2652381c0fb943103bd091e01c82470ddd05d6b508e1a821b04346c787551c2e05d41ebc37f1c2105d606d83d706e604343aa81252d6638546c787ff1c3a0f941f58e131c3205d48e881dd1c0d1ffe2ca8e1a8eab5adc0868d8f00b601941eb80db01ae03a438d8e1107ce0fa470c8e1d0a8a1acc297471b855a0cecb048e0f0afe1a448da8015057e381c0f7871a821b04440864175ad6a3864b4a806300ca0ab40ba8e0d2d76381418f87550db644cc3ff56bba2ae5ae61bf8e16ad6b0f9cb4a55c187ce0f8c82947f9847e091470587f91c110af61f986bf0a8a14ba0bac0db01ae0f5c1f383e91c32387435f86f90a5e1514b5a410d821a5acc70a81751c1a0af416291b51c220fa4ae082631c395ad6b5a812501325adeb598e14ad6b49acb59c3db07b2414eb498e1082eb05d404c812482eb381406d80d701d20ab403183d71c2e4c8c70883e107ce0fa47098e191c3a01d4130825d04ae381c7048e0b037607ac8298175027e4d74701532386764c8c5b6d4e916d9455e0879156ad63009c00a96afa1fa383ab55c02107b200ec044837506f65aac7078e171c320814705960322aa1bac388873521325aa4205827704ea07ac1118e070af65a328aac16902da38040889154ad5b385c0889156ad5700ec70d82051c16580c0dc8e0501120f6c01081710dd65aaab01c23b047e090c7038e1d03fa580ab55c1b91c0a14e40b88e1b01121c4484c96a981d2067ab53c0e71c015a960fa81e0ab830f9cae08e18ad470c7c70656a18b2e1d820dcc37d06f6363c0dc8e168c5709741fc85d90c561b0c9c9569f81ae0b329a3c039268d1af60b4817102de05b40b58e191c1a380470183f10a8a11b429792570d7a0af487e5573820255cc38b819b027e59241578e0d2d3e00e401b8e09250a380ab4fc6eb100e1b64003936eac93075440291090006592284ac1ed1c36363c84a969da30e385284ac1eb1c360df46c78203049a16141bd80311c2e044470082b3011642540ea569b867a383aae0c3db2b823852b4cc3c71c1d5a5e3ad8602ad2b0d0c70856938686384a877d0ef1c015a460c9816b2d1f380c0b3935cad1b07d40e3568b8d8a548a2c7c5930b1d37d602481669bcf37d46f3837d201d37d61ba83791be92ece34c8bb2895312a4446c4a7096612b44465689818a43525eacbd515415a1e4358a8d05ca2fa2b42c5f50be628c2b41c4ab096232b2b40d679061629fab3fc46f08ca19c26d2cda51b7603d47684da5820a3692b3ec55d0b1544be040912eacf72fec48a80b3153d59e6187830914092ece34d869d17654e2e9c58866a6fb4df469d567782da116406a56758146443ab39c0db097959c61f586eaacdf04d49ca55cf8c0e573ab36c307030e0c02b35c1a70ab14cce9998834a6633b4c9988f44acd319c417c85e0a66b13bc27988c0a66726bc0cb88be9cf339e499a9332accf0df41ba8de8accb4bcc1b1566389ee13e46274a718bd229c2a4bc42b292d4e9e27893a6acc310242a14b2f884a124421f44cd872a17a459784ccaa9b19a433685ac8e5b08bc105954d0e593a2e21484ce9c6738cc74551bb8cd246eab13c6890ad6589ab2fc5650b5a16dc2dd95f28b9f17a434c867908520e549f587c50b9d597634c85e909f21ddab2dc67f2cad596621a962cacaf45149db5655926613bc4a954a389e613bc4954ec1a9463b02b29c35b07460f4aa13c39f0a1e1372681d427129e13b46815651862613cc3bb51518b6e0d0c2ed47e1a2a2) (ReplayFast.packedGroup 6 0x497c8e08e0c80175b1c702816b1c02461c70a808520fa382cb0183db02da1d940059119055a0da4017857f00d6079487a400ba0fa382cb01816b1c02461c70a83db2d8e38140b680850eca0dec70b808b1c3a5aac70983f90072002470480d306d209742ec91170afe189438a800b0062386429c96a88117022c708918705d23852045d1871c2a0f7c83e8e0b2c060214b638e0502d638040b6801d01e205a470c8539040a1c6438886d10dd6022c01c800903d638247c98e07055a57ca0b5c16b2d390816b6a819e82d705acb638e05040a05c470c84791c225aacb488e1282d700cc07091871c2a5b1c18d8e111c0a5aac70982051c0a05c40b5968f1c310c6e08893231c2d081618d82051c150c6e18d96032d8e3814042840105d2384418e80e9022205a40cf8e190ab21c441a18e13103e4a2a18ece05010a100401980e108e211e470b8e190ab2040c1ee880d10161b3218dd6c71c0a14e429d96ad1c310ba6b638e052d56384c19e83751c1d0af60b88e0484ef05e40bd96c2848f386c2cb929c84530bb418d4225a512382c70d863b07e61004019824700d649ac04c8e051b1e442c70383d70fce38041128e09045209dc0b8816f1c32383423682bc84ef0ab411f81f102025b542fc8d5b1aba0c74707801526de44c436e86df0e2e1d24368819f05d209c413b84f3062217c4957431d847e0404b6a82ad03e2006c19e8e13067600ec70883e12c9243b4379857f04461d64314831d043108a67058e051b1e381c3f38e01047e07c400d96d500661cac0738e1908e257040b88e112ae615fc1bc8228844b4a2470584011c36091c9358e050132363c31d910b1c0e1f9c70083d7047e07c400d81012daa00e411282ad0e563864ae0817121d655cc00a857f0453383c2bd85c0844b4a24705823f03e20404b6a85f90802356c6ae91670dea1c8489991090e2e1ce436c8271004e08a41128015255e383c35e819b09e6067a3f3c2b30fcd0f5e12380991c2e18ec6c795630b2a0f5aab1ce171b1e17042bd83851c1d442e03596a0848f091c70b918720bb363c2a2c38506fe442a123c63b07e6107c70596d5006615142a98e191c0a57040b895631c0e007c0f5807504c609747068e09055e417412350efa1de363aab1c2612d414a260198174a32b15c40e451578ae2072a8aad15506f238428aac25303be0aec0f0869123690a2e09e8e0282eb027c145405b9b1e016c0ba8e0680b7016c03180650e3d42562c290950ecf1d9c1b4513b8d7e4f42896c1ef1c0d43ee70692611c1143d61598e068ffb07bc6c745a38b4616ac33845a98b4256ca0bac26102e907e60bb801d010a1b6400486eb049609047038e0b03f2363c94e85a90e6b0df4708470187065aba31ec177003a0214001800501a2445c94e837d1c2216a470e83df049e1bba295c01f007202140f782af22ce44cc94482471c3205bc0bb8e051c02455c201c3871c2d0a2e12b913a812f0924ab1400bad8e3814b558e1307ee00cc0058e0b012e458c31e8e070b0a3872005c57f001614ac035876103d6381a005d6030c5a5b1c70291550afe0f6c04280210a56426403581110ec23804703827705661ce439a9133001505a6b63833b0686386c1f1907902d2047c1458e1687c7081470583431c2600ec19d8e0f1c2a0f641f183811c2d0f8eb0196c71c0a021c92a91550b2a167470e8e070c5e007c37581eb22590a2e23c932282d30f4cadf403382d200cc703828b1c2a021487a8d8f2d8e38141f18e19031a063c0c48e011c1a380c92f824b056e00dc380910f08063e4a380d0f51b1e01a43fe43e3a1ea363c03487fd0516385487a8d8f2d8e381429c83dd010a00cc703801f02d20f8c700818b030a3834701824b006e1b321f1c28b1c2a0f7487a8d8f2d8e381404283e31c2200cc703807121f6061c706824b056e1c042bf837306861154709803b223143ee0198e0721ea363c87d823f2d9543ee701803724be0a2c70a83dd010a00cc70381690566443a87ac28b1c2a0f8c7088d9387065b223fec0e900591c060198e0705163854042870102d2092c15b96e910091c061f18e1100765a4a042c08501125b4a2dac37d1b1d0f8e1458e1506fa363c034852b1c350a2e70d828b230e363a145c0331c0e16d4706818b030e5b747008e0305161c048ca428b9c3616d4706818f1c32061c0c08e0501020a2c70883e31c0600dc0198e07003e05a403380331c0e01bc122823f2dc90a2e2da8e0d030e380c01b81811c0a02040c78e1903163804b6e8e1b0066381c0b4806f07ce116c8898d931c1609141458e088b6b386c0198e0702d201c4034824b0b6a38040c2818d02fe380c70c8e05006e020487a87fd1c16192487d8711033e14cc20f50fb8066381c00f816921f51ff687a85b51c0205fc7028081030a380c01b818d1c32386c0198e0702d201c403481ed2dbe067c299841f0066381c125801f02d218b431d87fd1c3a59c439a56df8b6a38040bf8e05010206147018037031a38640198e070496007c0b4871121f7570437550f5adbe16d6b7080331c0e0adc12581690b6a43ec70280810e3d16d60198e070e0643d40f780331c0e0adc70d816900de16d48b380832dcb3824705828b84660a2ab71c643083d5b760c0818b1c0a03bc70043e387c65a4ab6cc07100d2107ab6ac0870106))) (q (ReplayFast.packedGroup 6 0x386423696b8819b08fc0058d8f03da018c1f380cd02e20432066c06300ee002c6c780cd0ecd05a6705809700c601dc0058d8f006605ec06f8693057e07c40dc8e1102d21b64b588101021b04347024169837238440bd8e1b0066037c15f80970d2611540f2857f0b2205a433884751c310796031806b0ec106e6019817b01be0afc04b8693236905ee04b80db02d7018c03596b303bd05a61f3875f06d104360dc926a812f002c6c7803301ce025c708810d1c0e0b1c15f90fd0bb1043604b8e110016363c08680cd84760332086c1691c1608fc0058d8f03da025c708803301ce038408680e9055a018c03b837903aa5924707837d2212017470d926b0db21d547024169812e3844031800b1b1e027c066c37d1c29025e01980630016363c04b82770676033499480a0819b00cc07080e901ce018c03b806d0016363c04f871b1c161fe412081691c0d025e01980e100c6002c04b926b0249025e00584031b1d020624b84a317d9018e0408e1500c608a2040c22500c638441f7800b1b1e020404b8e0703da5b54019816b02f64984704833b1c1e00540f287730db644cc01380cd22cd07960318e1107de083c2bf960903f6384c70e803302d605ec9308e090b9a07941cb83b1231e096470c8171078d096623c854d2675083e0fd8e131c3a018c70883ef006605ac0bd92611c12173404b8e0703760794040823f0016363c0f691210e3a1c9489387710eb6083c30082ed0c5a10741d88399099204ac145416b83f6384c01d80631c220fbc0f28081012e381c11f800b1b1e07b4b6a803304b24d1c0b590fa84b3020404b8e07047e5b540fd8e130076002c6c7801b03ca018c70881ed006615fc19d96090a8a383c70b801508e243ac70080e901de1cdc702416b83ca020404b8e07047e002c6c781ed2daa006c0198807100a001c15682b721d605ac700417b9c1a0fbc019817702f605bc7008e191c0a11e4842854d230907ee031969483cb414c70e81e51c02002c02d41e580c6384401981fb03ca03820fdc0631c2200cc08680e703cb11e4ae08e1880c700cc12c806303ca07ec22a80e1021a039a12cc00b1b1e00cc1bf8e1704b20a1c15682e91c02039c06f846d021e0af470c42e9850e025c87a40cd855a00cc07480cd2d790a1e04b8e0707c6385411d800b1b1e02040f6823f03aa1c943ad876904b2089470e83791c1e0dfc70b80330d7a0da4702845504ee38040bc8e19210a18b43014277821e038212cc0971c0e0f8c70a823b010208fc0058d8f03da5b5401981e503f6115407380e1055a03a4b24423b8b0a08120fdc23b07c20f9c70981fb1c3108ee1f18e150102025c703823f2daa4254102c2251c3907ee1f18e1507e2002c6c783792d765a6420d41e58102025c703800b21dd025e0f28e15012e07941028e1483cb386c0f282591c1200e412f8e0d04c2387411d80810016363c0fd8e110b3a451c1a183471c260f940fb81e3055a2b3c15f8e0102ee1b2a0fdc1f704ee07ec2bd943103c509de00585d91b1d07ee0f2826104b2097c706823b0102002c6c7859b0b2207640ee81fb1c260cf42ec41fb9c3a0fa470480390016363c1c885cd0bc607ec4c783791c1e5b540058d8f003615ec87e81c9038e0a7411189a1063243b20fdc00b03e2363a0f2c03303ca385488d8e1304ee07ec708427783ca3854019917283f7079470a803303f645bc70c41fb83ca3854040800b1b1e00cc1bf8e1b044a385c70e81fb04ee05c40bc8e051c02043c06f41fb84860f8401d96d50016363c00d80330dde1bcc3b1875903f61bfc1b48e012d4e0b0415696a283f715fc3b041e59c364c8404bc3e31c2102067058e1b0102025c0fd8e06812f002c6c781ef063a385470581e50016363c01985391c12448438e9127012e01d412b82551c3a38341ef852a812f06ec1748e0b010201cc1fa83fd1c26387414380968a730c7470a8e0b1c36002c6c793790ffd0ba61748e0a863b382c70d820106390f1e2ab8e04863b00cc70d808107de07ec70391651c1206ec32482251c3a07941448223063a1c7489380972d250c7600585b51b1d07ee0fd82530e45020670d85390c92020470381fb2be1020670d85390c920c74708800b1b1e020470983c70bb30de470743c7878e1072040ce110a72386c324831d0016363c2ec80811c0a002c6c7837f083e154c70b45d9807614e41128e1d049a38441f48e1b0c920c740f2800b1b1e00cc1eb837f083e385cb5d85531c3238140b888050ece0ab4b5345b583de448229cce111c2a0f8e00585b487af002c3fe431d85d201cc18e8e1a85d3080470d41e59c3608040f28e071c36454c70e85851c220d0c1748e1524f60c7e19d83d2863b191c147431bad7e3812174ce1b22a638740f28e070b0a08a670882058016364c6c741e58afe4a720b5c0e901bd05a6b608e0c81a75a94035802e81170abc18f400b8016386a042c229026d002e10191871c2a0214b638e0502d638040b6801d20fa382cb01800b1c220d0c1f18e130062386494585390e225aa2005d6c71c0a05ac70080f1230e3854b638e052d56384c0b58e010016116c70c808b006e5a3a045d09920fa382cb01816b1c020074b638e0502da461c70a808507b61bbc88b86eb0e22002c22d8e1908aa022c70e96ab1c260fe401996a90a6614a429784d90d7e) (q (ReplayFast.packedGroup 6 0x12ec8604af1a8660c0a4d0c68d29b60a7c1939464931f13b40948c948c4f0ffc31348fd89ea51d2168c67705a1232e18985f10fc9213e33a855d0be64234980481f8aba161a406c1cf1f3d08a611490248e3f1c7c8318300901702ccaca4807953a201658e82d918811ffe6248c448ffb35446ac85fb1aad1fe61d1835d07a51f9e1f996e28ee31a3c24247678bce17d450e476597fa02cc48b4761874e1d823b1c90d0bda244a3b0c5e10bbe19ac35984dc8ebf184c8e547598d1a1d561659635059d1d2609994dc8e6f17842ed825d0c51154e2a990688e6b0cf48dc472d852e0c241534725859a1f5c167471f84be079a19cc187067105363cd879510061e9c0a6853e8e3b146ca16471b8a364c122a0c5f90c5e150436047198a361c5621892068e0313bc250835524591bfe24b92928dfb082ca0f46fb891a043237bc34f2cb51bd62b785e08ddf0d541a98c528dbf13c4a2d46dd88920d32072c46d01c91b6627384950d9713f484046bd8bce5392049c56701ee4be411a80928c93165caf2464791960c2c47e46438626285a31ec313061a2832300c6772465176609b813b031213722dacde5076a378a2cdd2d51e09163603593a88a9b1a74ae543e787ce116c1b44545810645649b743318316097c1984513841605ea1f7c5130ab20fbc240453989360d9c97790de8a5702fc217844c88f34dd48bd4151861a48140a843b79c860edc7b344758d1e076c87280db0cde5b12201c5f70be629321fec5ed2ba50fd610c821f04ba4daa1f1c4a314f50f5e17e84d68793102431843c781ae0a7ca1f43998c1a4672190c35726c90c762b6836f0b590c6e14d91bc8633306c3628c0e85d317bc85b42d189ee02bc8fd42bd8a4a2eb215bc4e712da14f432b842085170fdc93f4287831231ea13bc29f02790966333866f0599091e1b3858c847713e453d42299bce0e0c6f642258ade2b3a0aacd5f1ac20552107c5ed0aba18c496f8572840b13ac2f4839523c658520fdc3410bb507e6b028da483db0d3cb2b41e58d8604c20e9c42b2c4506e625b921082fb0c4c2fb803f09f241ba0bdc5e515e105ae1a7857882d31314226410d884a0d5c27a843c820b52ec08d40ff842a178207ec35b25f103de1d385e08127014403580932146086a077d65509ee13cc65a40d1885e4b02066caf5013a0cf41e8409ba1f2213c65a4097879a0f4c044c09300a102160be821929864332031c69b0cee535202ec66d0cca0b2a02dc5f10bf61584396403381fa03dc08280fe804f098c9404015899645b2006c2570c860a32005c3c92469002604491ac800f188431483f90bc1000e00182ad001205ac7034003801600cc0018063000e382c05082430409001e0048e070006002c6c7929d000e383400a8e090492387484981f30b4e0aec0064015800e38340048e0703e608cc37e400780c6027c70a80091c0e001c04b8e010016363c0198e0501de000c032806100ee093c31e8e1d004e1b640fc928c801300cc001824b048a383470480091c06059c9424009812e38041598003048a3824031823f1c16001c0058d8f00663814077807721e2005470793791c35001e0058d8f225a000c0038e0d0482093c70582471c39001e00380088067026c0314003800600cc709805b2d2900ce04b8e0100160f94019405b812e380400583e90067016c70e400780c601ac0f481e10d22002c6c782bb0065000e0058d8f010a001c703800303d2002415d82c3006707c4705800da1fa4554707400983d243a2001c0971c02002c6c780f5019a02140038e070006025c700806300ee002c6c7801b21d6001488782ad02d5000e04b8e0100c601dc035800b1b1e00cc01c803700ba000c0048e091c06009c17e86d90df6462c06840078016363c04b8e0101ea0f5c042800d000e033603180971c0205b4702809ba4d6002c6c783832d9e383a003c09b1c160f5c04b8e0100c601dc036800b1b1e006c37790eb222644cc003845503a60d9c2bf86f6801b025c700806300ee002c6c78039006e01747048e0326b6003204dc0971c02018c03b800b1b1e026c702816d0e3d0216031800b1b1e0214705809f02d23852042c08502f6018c03b800b1b1e006c04b8e011c1a05dc0f286ef222e1bac38886d9010a033470781ed1c0e0adc08681b883db02140b540cd8016363c00a80cc83cb021470680971c02002c6c7803b00060024709833d1c1e05ec06686d90df603d48e0417b80c601ac0058d8f03d207b40ef8e06819b018c03b800b1b1e00cc1c1802724d60c6a042ce0d019a381c0bd803b1c265a6c031800b1b1e0214705809f07063852042c17b006e380c00482ad012e38040bb80630016363c01981e524d6381407780d122961c0c09f87590109079600583831b1d05ee15680971c0205dc03180770016363c00d86eb0dde1c4488b817b0373025c700817700c601dc0058d8f003600cc70a926b013e381470582d10642380cb5b912e82f7025c70081770016363c156817b0d96382a0bdc06300ee002c6c7801b012e38040bb86ef222e0ab4019809b253a381434880ef05a21c04701829f2d6a44020b4c3831c1e04361be96cc819b025c0e682c8812f018c066809f1c2a025c0058d8f070e385c2388734819b025c0668e1108e2385c005905c819b002c6c78e0b02d2381c04b8455019a) (ReplayFast.packedGroup 6 0xaec83e8707022e0aac1a48fd7064e53ba710c243049e39347a68fc9239e045c750419d83ea00c4111806120fa38bc12782431c960674b0581111f9106760fa802f00d65a94018916d2046164434880e920fa02543838ef11dd23b247108117057658dc73d8acf085e005c0a584bd0a660672725ce2f048607d40178223013241f4725837b1ddd392e121824f00c207d401880e9005e026483e80950e0e582c0848e4d1f8e3d34750853b002e052c0ce4e2f83ea00bc018809920fa38bc7798fdd02220dec7f14e2f83ea00bc018822300c2026483e80950e0e09047178e4b1d0e582c1bd8ffa9d0f392c0fa802f01320dec78e4e2f81d2044408b8ed51c5e3a1c00b814b0dcd392e791960b1ffd017e111806500c2017c0fa802f006203a48b682ad00d241f404a87071faa392c7708ee72c16042408882bf06023b146fa8f811fc63f0c09b8e37220d392e725824904863d1c7238faf239e045c74c4e4b9caa08f47e18e4b1e96045c8e78e9e9cab3f8c72a8f55022e473c7554ee7a0fa3b847734fd583ea00bc03596a522da15fc01880e920fa3f5477092111dcf3b9c11e8ef2a423122c0fa802f00d65a942c8916d0d2202640368069012a00c415f80db240a19c47d3d1c1085e15644234ee1a0fa093c12482431dc2582c7d34fd580ca01847ddc2ad08b25b9a7d5cfbb1faa09247d54fbb847a090c7dd51c99e6258da7adc16d02ee3d6a367c0370d9d41b61a48670a0073f7c1bd9019077a39d27efd009077a39927ebc5db24213cc6836920502712b0e5619002802b3f4c7e78fdf1fae3f6479883b300292b0e00e8fd11cbe407c7b5824307ca05b48e4460387be090c3178602939f1a4c242933d0cde2b3a29ad0250c5e3f4a22bc4570a6a2b0c67082e3139d0ede1db8f74a4f719d433b8cbc8e7f19fc39f526b9622302c16e89aaa4bf1a4491fc29b059948d62148beea38347042945233827e4d7237fc67f0dfd018e1868062a4234f3c11c5205886a19c28bac30d15f645d44c951f9962e30bc16e89b0a3c722fc47482dd12293c5e0e485652be9389e1a4925c8b374b542cd8e27077a3c5a8edd1cf1d4947063628530a37f124425189cea0471a442b685ac87b30f6c1ef83d920451dc616e8b1c84b309643b851438212450c07051ad82964402384c5670e121cda8cec4f50922384a8c5c0ff07f247b28c3ca8d0622240a8c2c5ef06a60f028bdc029035e028244dc4b30936226a8b9c87b05ca2a725ebc69d17ad403666f8d3519f612346674245898a526a106c1bb048a083210ec215047107f69d9821d0595034e0fe859d01a531e6627835518f127ae85189eb240d05ee86f91db02f53ece80e8fb30b9a40328b7c01d003e3b728b6c02f00d6077a8b2c43109053a760018e9d044e3aa28acd0cd21aa0cca7edd3e909ee13d449141478ade0eb42f140b79f7a39b41138fda814b005c03e8227014a051c05b50dd855606f43838031005e01a486e91be9c930724af9898b853643f24c3c98b1322128c4c34039807200d4724515589ea0d5c9d78320a2a701441e8514ba29631fc2fb8a62a29717d42f98a2e8f2f1e5c53185eb1a81451e2b08e10a2631574980512fa36a16da3c8c495085213f43c8512d872225b2893c55d06aa3842385c5ed25ad12960cb84a50e15153633a85ed0a99448e33a923e82a30d3ca264063884e04a434e806323f614dc0a85121962e17cc5865113881218da885c33b089544261c8875ea1f719cc91f4e018be6380287cd3ad152502c60588900957b098c19b48338d2620ca428cb2105ba26ea384c61723950bce38482f29067121412fc25904be03e2058c0b3174101e603c92b0815b20cc05880af015a2af2419c891106602cc42850f589e61532878d1990f4e19dc1a88405094218042a1814b25e1236627788d89233246427b942ea1df234c41782e5122943962f685e51855432e218851b271a1a2c8e28482a16f30b42f38c3aa133578c5f44e079c0e308284ad06303ce0984ade506f894234c23c5c78b054d4176981846d88da47149205053985e4016a4c8a9688bf19fc21484fd0d2e117c22e420589fa101410248fd8be623f2079c0f32ced24f6277893c9f3f0e8cb2c422f8bd608ba782c67d2cf930562b88c148a2315c428847e7813e1f9a198c53306310b061608330863b1a3c18e4e1d84465a02006c09f0019386e08480c29c3315acb104e17896e587264dc157193538560c2813c9c2719f4a544e118cee4b32328c69b0ca1383e1fb957e9c1b13cca69424d849a448a56bc29d15ad29ae27a8a6a9c1719e49f54ae189de2b82704c4f123f137ae299931095e713c45794de786760d142284de5a1c630626f0c08f26c50a1e26c828686ff46ac8ea80e2833f05b4078819e81f3199c07c42298452379c1bf837b06ee3792114c2291bc20e141c08dea9bc3400c1c38de0845308a48024e0790f2065c4884e0589e20d5c251962a9c0702fc0dc4e018ce61f9453d87ad0caa4c0236fc4ad0dbe1e9c3d487b10fda51549804ded89de4b6c1f14de38f6219cc27893010be6196c3bb4da58a364e3c1a191f09b2713c4b304d8fa792417a6b0c55d0df61e741904d5f8cfa17d453d4a59a6020d4c52c4d5d94f61a5c32d930e9ab7108ca058258879317bc1e44c9589de432a63dc67723f5312605e8124975b)))) (q (q (ReplayFast.packedGroup 6 0x26483e80950e0e3f4472f90251ed6045c75891cf0446089c02f8fb480c307d4017806b2d4a00c48b690230e0e025403b8099055a1a442c8801500fe008403080a50afe03a40328e3f1cde000c0b683e9014603ac367910f1f261c1471a803b0a661da4733836907ce11541438e6a80cb07d4017806b2d4a00c48b690230e0e025403b8099055a1a442c8801500fe008403080a501d200d40328e931efa028c1f4910f02e605e47ad8f2b1ef204b615d963707ae4814567819c80cb00d40fa803101d245b4156802f013201dc83e816d00ca3f7475383e92ce9019601a80cb03ea00c404a811f01d245b4156802f013201dc383812d07d20194111822700be3efa096c16d003a446437584550e22067c29995890979029600e80e9022e410c7bb8e6907d205b401a86eb0d9e44643888f3d08b6066c81f813f26ba470c1a6407f8af6262c0e4406186ea02940fa870722da00c404a907d005e01dc03596a50afe0054010806107b603a41568e5b1cba38ec03f81170c5e4f94096882b10220b8c86a8816814b07d4383916d0062025483e802f00ee01acb52857f002a008403083db2046164434880e9055a00d41ba80a5022e04b474780a3221e05cc0bb81791e4e3d5c7b282bb2c6e0f5c2319205033b135ca6c93d0825b0f6c00e816d0572443c3ad80a30c063aba052c3db003a40647b1816d2d2d01fe01080cb002a07d4017806b2d4a00c48b690230b221a4407482ad00ee02540e494310536436c92f811723923d8c79a816d0d9d0186030811706ea3f3a030c0e9055a01841ba8e4e80c30f6c01a83751e9e3a8c0b69674804300540fa802f00d65a94018916d2046026483e806100fe00847778ef1022e50c42bd83751dd500860fa802f00d65a94018916d20460054030807f0132029408b94310af6008478e83751e1900860fa802f00d65a94018916d2046005403080a5022e50c42bd807f0042164434880e9013201dc04a870707d204b47678e291d0200d40a591011df60aecb1b8acf085e12f42998db90692166a096c06107d207d4017806b2d4a00c48b69023002a029408b94310af601fc01080e900ee0254383862f025a0dd471180351d96388c77a91ad1cf904b60fa802f00d65a94018916d2046045ca18857b27ca0054030807f00421644348809900ee1c1c15d9637240a2b3c211842f097a14cc1ea83490b3632446298c69104a103462e867f06ea4d842838f00814b01fc01081f5005e01acb52916d0d22026403b80950e0e38ac7918f191da200d41f4862f014a0aec87e83751e11029692f8efd038a05bc111910c80ff00840fa802f00d65a942c8916d0d2200c4074809900ee01b4034907d012a1c1cb05810902220afc06d9431240a15ec9f291c10ab201fc0ce823d025a39a40528e74847b156476280a51d7506762ac8f77014a3e02096c0350042052c096904b1ffe410c1ee9100825b156401083e9014a44047fb40a58c5e308c1ba928680ff3f8c7a98e531fb23f2475483df006a46b2030d07d03ea00c40308eed02223f4a030c1f5005e01acb52803122da408c2c8869101d21c1c03082232772017c151829b21b6481403f8109022250cc7598e611f6e029479c407f9c4a089c7714061802a07d4017809900ee0254018870700c23c4478a8ecd1c4a3c3c08b862f1cfe473439e86e880c307d401880e9012a1c1cb05810902223acc7308ff31eda052cada401583ea00bc03596a5006245b48118591055a41f404a8707002a3eac02f822300c201fc0ce960b02223fcc1208fd280ff01fc1218e6520623dcc8e781171d6d01fe7e98f511ca2045c8ed4061a0fa00547d581f5005e01acb52916d2046164402f8691013201b403480950e0e122c03080cb139e08f40e1807f279e3f5c09683ad23821564124824f04863f12124d02b08ae40ca11ecfab04461a440e48e491c4e08f48158381201108f61218ac307023f2a0cecf1504863bb2030d07d002a3eac0fa802f00d65a948b690230b22017c348809900da01a404a870700fe3f5c0968061057e3c541278ef680c3122c030412d83ea45b4017806b2d4a1a4415d906c80ff122c0368069053e01869028671159e3e9a00ac1f5005e01acb52916d2046164400a807f00be3f5483e81f500623b84773811100c101fe0fa802f00d65a94018916d20461644348801527720a6c90290db2d1a15ec074809900d241f404a87070196497c09c805f1faa067412482431e5e391c7d68f471f52050c096807e833b018408b90d480c33f8c11e8fc280bf07d4017916d27720a6cb46806b2d4a1a44853906d241100560fa802f00d65a94018916d204615fc156809920fa02543838223033a005402f824100c2019417e8f81022e50c42bd83751ed10bf60fa870700620254017809922da0ab4111806500d65a9434882fd022e3ffc15d90fd06ea406217ec2ad286215ec17e91cf06ea397217ec3751d5d01968218f7d1cde045c8e78ebe80c3019403080e91f75017e7ee837b1ca900560fa802f00d65a948b6902300be1a4404c907d048600541bd83771f9a15ec7244015848606740fa802f00d65a94018916d2046017c11185910d220ab404c806d00d241f404a87071c420aecb1b9205159e38bc836833f1fae0f3c19382fd0a620052717c1f5005e01acb52803122da408c2c886912c6e) (q (ReplayFast.packedGroup 6 0x1eea412c56f2135205eab782cc90230a7c193920c901315bc8f646e58dca4a9a3dec68b20ba432a3cec55d0d0645c23c0c3a70ebd1da635583570e7a195432b92cb272d1d6e32a8a7a8eaf13d41ab82870caa195c96593648e7b23f49ef471380962e8a381c55f0e050b46027934102ca0e44a6f414d8ad64f8a0a4c4ab05a1051627e81492572434c3c0814514ad05260a4814d21591c462f695c88e0b076c70c470385321a043de405f872a017a375cad510011ba62b780a68dcf0854a5380fe8dcb02a486646e18a361b4621a95cc8d9f1a7c32d930f21bd180e2b786708b6b0a7406145a1896e48c229dc6132b7114de2b792048a6b012410e450781520f6a26cc04f067e41aa26bd5a102cd132634d907688b31a5c937806088af027c8b1440d8b6a36521f5c3791f2d0fa62b0946887cf36bc0808ed287cb12b427995da87bf03d40788dbc87b7194c32e92a687b3109463d40eb81d60aaa1ebc5e9257d0ed627e830d131d0e6e1aa855d281a0da63ce939685fb15742128e10857f179483942b98d3655a2143c5f31c09068627b81a085070a749f3427581e236d212cd63d23c1093e2ae89f68493179c683423d8bca17ec318422b9b3e19ac90341a189224cda0cfc435075a52ca0cec675289905de2798a7a82e70c2c18688d0825b029c527407f80fe37dcacf902881e719b433485b304565532075c66f0899034e0fb964c814f176c2f0825d043102961a995d081472c1416e899e80ff4d24b338dee80cb1044a0c402186220082030c5ef25b1017e9db923b259d010e25c966a80331b0ca77401585062b7a002c1f5005e45b403596a5000a034c19d86911e2e002614d91b4800b07d48b6802f00d65a943488031013200242cb8019000a0a6c00a8043219a43f408b8038808b46a4b1e4043805e497c03491108073405c8178375208100560fa916d000a00540184021901602cc3c5400583ea45b4017806b2d4a00240e485971e2e0d7c3488005053e43f2002c1f50e0e41f4017809900d65a9400481c50b2e3c5cad1916d0d221684b688223055a025400280211cda3c6c8e78f7a80430714111803101d200bc03b806900d6025438380211da63dc472180a3002e00e402286e5222e4d5498f8f8322d23d7201cc3b1076a59947ba4021838a088c0e4803101d200bc03b8707055a0084205840506ba2f9a010c021014645aa010ce2d029606848e6400583ea00bc03596a50012165c78b916d00621a44b6882ad00ee025400280210072045c25e85331d2e3a14053916a807307d48b6802f00d65a9434880090b2e3c5cb688019012a1c1c7908f7f1ce643f43ab82bb1ff900860fa870720fa00bc03596a5001207142cb8f1722da00c434885a100da5b442bf806908aa273c5678117097219bc19e82392a4208842e596270a5a132475a839b1d7100160fa870720fa00bc03596a5001207142cb8f172b4645b401886912da2006487e82bb000a096425c82390442589c36440058e0e41f40e280052c4e4f8411c4005805e552401880e9055a026403b806d00d202543838021023e032409f80050a6614bc53c400584463c847fe8f7f1ce63e4c0bb80048043045c0b381371d1900660fa802f001201acb5285a10b2e45b434880950062122c00c81c91e2e5b444e7884b108e007636294ee800b0014373401989161a4404c829b240a2b3c338842f108e156489d925f002b042486a400983ea45b4017806b2d4a1a4404c8095204601fc010921100120dec00a83771ec100562bf82ad002a116407987050ed200641f4836880330ddc809401586ee3c1a004c1f522da00bc010848b00d65a948119211139e1a4403f809900da01a404a80091ed600542998537204e14a491e8846802b07d40178099001240ac04a8f6b00d65a94018916d204600849088f0f0916273c07482ad00ee01b4034801507d60f94813901f238213647c980a71e6d00560fa802f00d65a948b690230042484404c80091e1e02547b5816d0e0e397c01a801d002a01dc01c400983ea00bc03596a522da408c01087070d2201fc00483811cb100260fa802f00d65a948b6902300424844348807f00120e047814009804207d48b6802f00d65a94348902300fe025400483811ebd002600e80350042122c0fa870722da00bc03596a50d22408c03f8015055a01dc0b6853b00be400c804801922d637c405387130e223cec37186eb0012010c1ec92332065017e0fa802f00ee0054010853b02da007401a83df00731bac3888df0804300540fa802f00d65a94018916d2046164404c807720fa02543838021003a01840328039022e39847e98f6d206200d40b6853507be4434111822700be3eda01cc06500c200840fa870722da00c483e802f00d65a948118591002a03a4156809900ee02540528e3d1cca3944001816d2bf218bc05180eb221e1c0c01c86d100be088c13a40a580ca0184010801503ea00bc03596a5006245b481185910d2203a41568077012a00d40528e911ee6028c1ef910f02e605dc0bc8f291eb204b47b740a580ca0184010801d03ea1c1c8b6803120fa00bc03596a50d22408c2c8807f002a03a4156807702da029475b8ead1d4a0f7c1de80191012088c113805f1d3502960b6803501461b8488783df1fbd0196030802103ea00bc03596a5006245b48118591055a) (ReplayFast.packedGroup 6 0x1a2490249bd9d46272427889bc9ed71a247b54fa7817e4b0a7c9c50d0a390a4611b829098cb50840c5812293131a044c447718ee226da49fc93f09f231927b5c61f0b5d28167b58a0516753dae2518497166d34fe34c8d3e925b24b427784f7129924b665784f31259247e7b59663123d24867c9892f09ea24827c9c4f709f231427c0c0b3165d2d765ac84f311e92d2e5ae8497169524e649c895109da341249cc49709e624e2674cd25092e33a2498cf81126213cc6594f8189de13dc4a84f7d997612446744f798cfe1a045a5490f95320c444874e6b9cd624320c3c1872121336695c8b2f19b13dd69ca91e1025e570c03a4a0589222d1a0c2c18502b6046a09ac13514093dce09a84e29edf079c10349839e72260a651d3cb189a13ac651492b983a13bc5f9491d923a24aa5b1c32b26712cb632b86810cfa50a45968acb16c52d2633e8b489edb109c95e4eab998e12ac459487797ea12ac43b492b9d5624aa7b5d66312593c5e78b890c9ed33cac58c4f6596320b6454c4f61921e0c4c50d488fad06223a7afc187026d3d6e1858b7e9eb32ff47abc4f517d53d5643f82df161e13d45864f53990213d465f4b5b9ea62ca427a8b3a96832d6c2778b409ea713c42778b229ea3309c2778bfc9e9f4f6c2778ac68a3b147421894c09e9b0d5c7084f4b886649c27a3c66f24e13c0e7818b209e7f553c5114f3d8c9a424c2d84f3795f60c2c4f94f0385be21fa70ed6791c3a279a5b2cf3709e613e4594492596ca24d427a892496cb13dc27c8c5691db3c0c59d84f311d9247627b84f5123927f616f88e8905b20b442b49fb96ca27ec2f389fc96cb17ac2fa8b6486730a7499c833921391de612a87788ecf1d9ca2c8c2a9e7703141554f3985ba264a79bc8eb09e223ca65cd4cf129d28ee51d8a370bd632e279acf2f164613e44764f2f89ee13d44754cad97c213e4486494ba946252c6564f099e124cd44e44bc78d3a1a645e34b498cfe1a045a44f15807e3c52795c2df10ed3ca614c820b02520bda0a9c12702a53c9e50f830f153921ee58e82df10f53c8e3628b729e3f15947414f1d896e4fba593c4f909da2c9a23cc42b08f124fe49f84eb12393c5e1898a1898cb13b46324f15815e000a788ca1f06162e1a5e6c69d0d322f32758c4f71d613c3632e843c9e1313dc27788c49e0f0c4c4b848dd853223723c5c3110f153c0e27b94509e030c2c10592a50cbe47d277dc2df10e93bde16c8a969deb0a7483a4ef389d23042294c56d0b5d06360c6852894131a7434c8a089bd7228c0b34a4b80da0a32494cdeb125213a45254eef81662fe212bc257040d2ace197969e91b32ad40b348d591b223542798ab29ddb1a7434c8b849dd719b43924ee98a364c0a773cbad14f93b8e5f385f7143d3b860ed8ed586764cba75ac1db265e159489e4841916a17ac4204c719d6a31c427a8cae9da7076cb064ed189f657ea738c57d00bb1994336872501c201bc0c5805c938b46fc4e24ae395c62a3a6fcc1f9113e39c46fc8f1f23fe3cfa02ec1e100b93b3e06b832505912e5e5cb849717353b360408c0109222fc23bfc0510efe54ca765c8a121b1014e02982389d9319b433287249d8b15a4a954d179a2e33cc27e8d2c812b048404a811e83a712dc0e94ebf80da01c40da4ebb90ee0b9454c4eb9884a2b2a48fc4f5123d3ade50c830b1701329627384ef19493ad627784f1189d3ace50d830b170520de2fc88369d630c440598c7a9d5f053c8a9488f914a128c4474a05886a1392323c647061a0c4c5024eadaade0b22755c4f918992efe34e8bbe9d5310ac244451d88621472753c2190bbd183e83d812286e3183c1b885ac9d4b10bc3384015913e0b9400a4ea389de13d44df414f80d2053a750c42d0ce127164e2849713913a7e06b82c89d370c8c19280749d333a6c1928e989d370a6c169956f27293a6607082ce9d2f012c03a4e93853e205c1814e8da1fa0f32743c4e909de2eba742c0bd01a1236627b88d8989306ac6244e818d8a33f2728c69d1ca139fe19393249cfb187c73dc61d00e939d62f793a69c5b1a341938e2d134139be2b692049cd70c4454b4e67886a4972732d1b52b49398634c8d42977f1a645df478b884a02cc3c5843e9297528c27b894a8827104c5dccbb92a51397e06290cc9cbb10bc9e14e5b874a025a295c4bb0a55396625a91b29cab0c4ca404e538a1a4592728c30b2901393e1c891b89c9b0eb42ed4e4981823922725c04f02c53926561844c9c8f06ac0b08e15023d390e30a861700e938fe0d5816702c21c1c70a811c91bb082c46e4155807e055271ec675255923761ca8429025223742694e3b898a48c2493c7af0f82249a258c4b12bb538d6215900a9c5f0d3c8474e2d8a6e5042714c689288d38962ad92049c4702fc86a4e218c264daa3dec51b0f79381613c827f00e937c633792c09b7b01ac83f4db98d12184c36041b180da01c40d84d998a4601d26cbd23109ad10362b785e28767166c07a840d1b320ecc1de8d9689af135c0b24db59bf603d47904daf89fa432255cc3a71571365627390a09a0f379c8dd4c69a93647c20d1c1250242068c0734c5d809e54ba5d1c18b09112c160348054820b080c0824adfaad657ba561c0c12ab9295e335866f225d27de212879c931701441e748d181660c44300482b8f86))) (q (ReplayFast.packedGroup 6 0x126c437423182921b0c781414984622cec0a48abd0a0e1b1438146f789361bda381d0db0eaa24c2283c149167608c455e9631179a0a6c0ed91bd14be141c740852b0eb629ea283cabd2c622f3414d869103b60b2c18a91bd0ce61fec3a6875519be29ec32c867f148a2ea4ab88cf484632cec0a482310a0e3de449c87030d2e1fac3d88c2d267e30ea381c70317f124e62958f7914be24e461686970fd61ec4585891302d705acab04b0b89e6308a49cc0bf091648c422689390cde490a283c2311676052470185071e461b145fc8c2d2c2e3552283ce03163908c652f8149167608c4283852b1ef21d6c34b8b0b0fd51d6e7be89b519311c0e2488c088a0f3de43818cdf14f61a645e68cc90a0e4332381cf790ce642fc05f8bcd0fca29ec2458b4b19d248c460b8c3b170e302421487028463052452f8ef5179a08c43ad8f230d8a29ec2538cd08eb708c40a48ef5179a297c3ad8c2309462fe2118c14916763bd45e68a5f096e02fc90d8fa7069e423c11884ad1a492cee59d829b0d22076c16582cf031603840d18b3b829221ea58ecc2309de2fe20b4c0c1158605a2585c6730eee4a8c69f475b94f61a0458e4231979a297c3ad823094d315b484d423194be19cc5e68aef185905260a4823114d22af614d869103b60b2c167818b21b649742b68f31068a427455e85b694d323bc118496986de16da477c29b0b5f1a440ed82cb059e062c0d180e08463052452f85af11de08c2497ccb109e624ba477c73f11de0a7485f924311ea1a5c63987eb0d421ec44b4933f12bb32fc27b895c91eb126c2538c9e91df1cfc47a8c3114d214ac4778b452c2e2dba534cb2111de02fc5e88a7b173e48ac1a79657187d23d624d84a720b614ac64f47cf997e13bc69445af8292297c2d787cf16763e9c77a8c3111ea23bc1aa8b6f1616280c13d8a689677129c47acfa717f91f3e2d781490f9e53ac47a4a6984162d5c727941a91eb30c459088ef8d021a5c3f58c3f0f6246445fe47cf8d1e12d4215836f24e116be0a486c885834d9c53d86570d02532c5a2947b16d108c678181498d8a08c40a4829b0d12076c1658327062a297c16090db20b61f3c2d788e51f3e1fd23e7c14903b608c471182c08eab10bc92e45af8ce6576c5df8a7b0cb219fc5d38a43252a339a160c29b0d121d52118c14903470a6c3e741498582297c0a486c5053a1a2401281a3217e433425e856d236a42749028b6324ae326c10181228347068c01284c504623f1448c84c5053a16bc534923c8b5f068c01284c504623b047e2423183661a647038d6a8347211c85f950c82931b1447a82c114be416c0d1814904622d045ac8b3b09de1bfc59b4231a0b61a2452f80bf046248ac1a785af248619b419e8de723e21acc069954c8b5f2d7458d965b168e13cc477423196a63b0405f9561085e0d3c96095d128ba4c320a4c9290fd605220d1d05b0d121a0434b87eb12523d2c25e8919248602ec33681a30462080c01481f52a623dac73d85ae9e971a0405f8b9f085a48ac1a792c12ba22f842788c1c9d0f24342798c1c973f3b04a2b8b9b86b65582494c7b10ce62e7c3bb80bf0cb62efc5d991f7245523d652f82c10d8a2e6c26289291dda23d47438c2109de2fda743ceed11ea3a1c5ac8b3b09de2c3a59dd30d2c2e2cea5accb3d09de2d62743c6810d2e1fac3d8892b23223f1a494cb9b1dda3f147248ec10e5f48f419e962e85833bd43628a5f0582380c34490f3173e246492180bb0cde19b41b782312172146c1d1938f067a12245ad8419022201fc34080d30d2e17e43f884590daa18c42058bde846328cca9782d7125200f434082310e5e1a5a5cfce870d3a194c34c8bbf0d2e50d45cf4e8794f6195c3408b17163651ec5874c8b853a43f2160c2c10d8a2b7e34484c706de3d2a41bc36f1e8d0b06160846d853a38d2160c6c514be20dc16080c115be1a242b6836f1916034a160c6c5173610ac3448eed05822c6c3408a7b1a064e34865851b08da3d7c244859523a90b063628b9b1dda3f3c71a866d1d0e3f241b786c50d121a0434b96570fd60d3c3e1947d07224b3c2fc85b705823aa428d8ec09f9f1b145cd8a7b0d020dfe4da8b1685830b041bf48378d8a20dc0608adf1f9d3f4659584f116b13f3e344836f063a322e3598ea8906f297c3628eed173610ac3448c8b106e340c865851b08da3f2e1b78488906f1b145cd8e350cda3a1c41b86811f932d947cf8ec0906f157c34b96570fd60d3c3e1836f063a20dca3e4e879df62d72645ca7b0d022c5c4da8b1a973712b4259887295db3f048928fa490f30b7c43c4a33925228cc576820b1d0d28ce645820b1732139c5cd42d7946613bc16b4fc785be21b2645cc8b196125a6666919912d12d8e14e909d0d1248142d681390c3e2d8a7e2d50714f53ef631890390b9a3ef27e1d23517d932e639f8ecd14f523d633987770fd6237c0a4d5070d2d02be33987e50f5a1ddc3f586970caa195c3408149161e0c848fd8857015e23aa0a4c6810cae2cf442d814911e931ceaed8e6114f52e46344842f288d2826a678cb909f231ca47fc69d0d3228246b288ff007e2e427dfd4bd15313eee9fe8a8e9f6b009470e4fa99f522e027d7cb8106122a5a313d41d0c4e53027d6cc03165e2fca7d5c0251d6d3ea6186890c9d47320427c895c9393) (q (ReplayFast.packedGroup 6 0x945e681c11c1939ee74086811d9a39ea761cf5b142d3a665528be09d2f2f6c47e8bec9d03416c0bb80bd1d020b7474b8ac7135e558470382ab217e06f406894dd069e30741498b7f142e049c9db820b23ce1eba74bc1770d0202f434b87eb0fe21db4ac587950f6205dc05e80d105b205dc05e8e97069e48acab08a9321324b245484e97a76e300c77b91f917c2052482f8c289d033a0470390a5037e2f32740c6811cf748647d58e619dee33560de91f882ef33547308177095a216436288649cc312cc0bb4cd585be3354362887e99ab0b7c7308176926f24dc2768cd480bf0d5c02f4e61895a21ca441c49b110520c624d883090f3381c0e3417790f2215443c817705ce261243cc17710f1393e2bd8d9c9c1b26bc4d4897113260c2c1f14e0786be55826f6c6990ce622fc4d78cc912e136664868767183a43d45c04c9fa1d257cc8f0487985ba565a0bbc177163605dc5ab887902ee327ca5a81490d3227cc58a88e916822c642f584f3298921e643c817716ad357e58a8b0f163219f41f14879a96a07040bb8c9f004a3cdc43c94b502921a644f98b15161e2c6458b84ef1abd21e60bb94b502920704ab0834f10f2437c58c48798fd61ec49db8b1682ef05dc43c4c51998244c46284d958bd635ae2f48a0e9aab17ac1f14d3f94222fe45fa851316f134a6205823c82ef05dc0e094b49a4b20e417289e699d32de41058a1082ef3bec34086970fd605dc3d89190893f283c1858b7682ef3f1ca5a81bd0d321a0424f876705be3bec6748c99168a05dc0f68e5882ef05dc4394ce983da5582607cc0f1e522dfa673cd0b230d31be2058c6e964f14946cc449f893e2c6c24f887891e317ac2f489f4893f541c34b87eb0f6252d424f88f1163206f40e089fb24922c5a478c7b11e560b7c0de8839038217ac9248efa91d72c9c47582b911e1337e5098907180233262f59650997348ac7604cb18bf6018264fc1bd296932664fe882e98e72a4454c83e9153931268a68c1c979b3ed496e4ba9897631223abc4a30ead117e24b845e974f125c6ca4b9f8bda4582021c51700852e3634c8a9a970f19cc93d46dd888e1b724abc4ef12ad263e34e898e96df128c6f646d98d361b625b1c6932bbd2d6600d90ea819b012c06643e389de0f8a2a2c5e52891092e0f885448117092c04544cd89d613325a5c49b2cb5162e33e858a8f9719e43e540b981da02e25a3cf65186d2cde2fb8e0c87d31a0c1f44b25964a13c45a34ac38b763c7a41dc30f13e505260a4883b1586122c0de8b370c8e490c33790c1094e2d7259bc83b15863bd485f94e8958720ec0a481bd1586191c3a481c121b63adc79b8b0b8d024862561c1bd10760524355829d1dea42fc8669243038215b405488811e2e4cfc90c87b70cae19ec33f86810f12481444c843f13422cda52ac6ab148b585c446c65728f520ee0a4849f037a20ec522848b111a191c8678a5516ba0c2c2518b7e911b11b44464a45907606f40a486ab161600943a48ac316ba29140e090d51d6e02a499f92190f6e195c9544a45829206f441d8b0b004a3cdc3408149037a20ec58580250e922b0c5ae961714892b0eaeb80c115863cdc2288681069e595c5224b0b837a127c0a481a3169520ee24f8b59107649cc436c4a7096621b241dcb59037a127c0a48647053a38d441d84a716152d660de849f02921aac5ac86470e9249cc5ae81c11d6e4cfc90c87b70cae1a043c4843f20ca3cda5aeca1106162de25accef5093d2d5e3628b2096a71b145fe4b4b96820b7c5a2c82f062620e25a0c8e9062627ca321c64312152cee5098313120d24e657d830d11d11b966108bf7248e301a24fc149037a1b943a48abd093e24e255ec6910536076caad4939927229160e08eb68e9328741858b848dcb1b94283c4b30a0d1b960a48abd037a1aac3a48b3b0382291460a950717e6300c21286e496771d245cd8a45838206f40a488811e2e2af449cd50724311d260a48abd037a24e452285111676541c34b87eb0f061e540e0829d0d562f845f98fad015242743a481272812304259dc1c1185529160a48abd148a2364a83873d163b2844585c31312092af614e869103b63a6249ccc63037a052446c8939148b070478b4939829206f4440950711df0d4cb2b48d992060c4c5074899922e0c4c5114881943a0c4c488449f8916127c7248492893f22041869387093e20ba440c867093e2dea437cb77061a240a21dc4b3093622621b8c68116e617b45b44149837a0522160c34d0cce16ca118c68f0cda25a20fad1ef02c106161aa8353110105260e08185029223bc3618abc830b08c40a485bd030a0a7477a9243213a07d419c806f00e618440ec81392aea10d426e86c70a5d07d62b6829d0d1246d45b1418582921b1c0a485bd04621b0c3b38eed10de061439f8cb9123202ec42384bd0d2e3b0c3f58c310f6215e490c843b17ed0616437814904621b0c2de87671dda1a3c49c82c11232490c05d866d06e258340ec81f5156a23640b081851d2d24e63b38eed1eb219cc40087770f6a1fac87986970caa1a046189301166921be11880bf01a221ba498cc310bea288a437c14904621b0c701873f1dda293c3ad905b2912380c39f86970fd61ec42178ee7069e15e4a41475ba0b629ea3aac363293a39841aa8d7e8e070d541a98b8c8a0f) (ReplayFast.packedGroup 6 0x43445a984b90356059c0058e3e96a71cd40bb817b023a07040f292bb011a434470186990d02337a08ec177011a05ec7018681023a2d4cb0b89298d8a30c208ec9290e6a1d9c0bb808d02f6380c08e86810c8e246434c951f14f504764948177011a04740bd8e0312321cd434090cd199230c44da8ce924313326345829d1c064c74843809692531cd40bd808d02ee02ec49484b90356059c00590d11c8d24a60bd81770d0202347018735004a1d9ca8f8697243224ac3f58fab12511cd60bd81c30e6914e627b85388e6b05ec66a8177011a05ec70187350d02585a39ac2dd1b3105ee08e808d02ee05ec39a8d9518e64b7495d86990d0233240e98919139229ea6cacc7302ee0234861817b0e6a4aec34c8681179a2b1c1f193da8e6b07b439a490b835237d239ac11d011a05dc39a890b18e71b143ff490b8d02242c7358f1d18e51f7e25b91b28e6b0234340817721861f7a0bdc11d011a05dc39a817b03a6365436392dd0d321a0416c8ac727b635544f34d9583ca05ea664d2dd1217242c34084b70856112c1a78cc88e6b3c7c0bdc6c70e6a05dc046817b12161a047358c73ac2e4f62485c6990d02242a39ac177011a05ec25b842b08960d3c39a86c70d023b0463990fb1ded1cd6215844b069e1a0439a8cc9958e332477b4c7398e639ac664c4ad2cad05ee86186c702f5242e56393db1dee179c1f1417b8d02272490c8ef6823b02340bd81771216332408e86c51b2a37b40e088509bdb22644da8c30823b12e40d580bb0d8a059c0b088a3023a002c70a805500d651c499c400b897246e4286800b2a3536560bb8fa727b9339e16e89a69993242c664817a921705ec362890a999306f4607c6c510a1242627c84eb1211242e16c8aa082f705eca8f8cc91b2a339ca448177011a05ec67484ad1216285c34c86730d5a2b1c3a980bf217e16846074ce98c8e4b7432184a3217e2c72673c17b02ee023486190f2999333a46738cc9011a05eca44951f091605dc05f81c3037a486c1a7912323f133a66738cc902f605dc67482dd1b32128c0de89ae9b3306f44d44ce9837a478c85f917499cf05ec2568ac6999305ec66481bd19ce128c16e89ae99cf05dc0de808d21860b744d44cc982ee0234861817b13932b1c25193da82f7023434c868102f627246ca8cc92912339c53d8647053a15a484d889899cf3324a4489c91b2a1a643408bcd14f533264e48d9502f6023434c868102ee00948618cc90382337e16e8e0c961729ec5858bd909e22fc2664c177011a430c4e48d950d022f3434c869727ae2c2c3f54c73a7f22a524e4c17b03862722585c6730eee0f8c27a8bde939305ec0f6c1bf146905ee34c868102f61d9c5858c1d17c213c453d8fab1e2d05ee0bd8b0b19a905ee0bd8681158e3bdc9ed82872bc505ee046868102ee430ca44817b0d3219cc34b8a7b0fd607b49e0417b82ee023486186810d2e1fac3d8817a8f97039c04a44d18aca2722124c0bf01a108ee21487ca811b1a64340808d0492332411d84d105ba31cc4db926b23c626a42f284f7092229ec0e18f0698e709240e0823a8a7313a448444d182ee02fcac5423b99920924046823b146a1a6434082d927b6201c4698a910bca13dc2488a7b037e4b7211dca3504760b64548423b82ee02342688249199212ec3ad853925764b7434c868105b2578c469849b04751d6e21796228a7306fc124c08d0d321a043ad8c730492300c8fc890d17e6124427b8cc9185a179453d81bd1e2d092616e8c730eb602343408cc919be14e412487eb0d2e12449358907142630240a484f70796301229cc55f05ba1a0429c4cdf99be09243f58697092206f49354cdf8abe14e65f68bf9135205245fa85fb0a71332636384d09973523c7e14c738eb613445a5c52b02ed1f7e77b961727b51d6e77b82d915221a0424d92188e8b1a642af90f689a3023434084d105ba1d143ad905b0d2e1fac0e181c11bd91d6e48c905b0d321a5c3f587b10fbe06f43b3875b1e2e464458e47dfa3f246444d4474589a2023434c868102ee02fc85f8b4b03861d143ef86470eb52d2e268905b011a1a040bb90bf017e1a6433986970fd62eb43b38d9919be191c5a58777069e32e25d6c1bd243247e23efcec1245252223a2c1c301a23652268c08d0d0219cc82d82d9158e429446986970fd613444f38745037e3bda3a2c6970fe24eec388880689a31a6466441ed8d321ddcb2e874482f7339c735408d8d321a040bb867309a206ac0f680bb055643340b381610cde0a4c3639257175a047c08d848b011a1c1c86e8055029207040bd8c73291e1b14a8096170fd61f7c6144c73874621262a384dc82f733a45fc817b17e907b616c817709a21a048528a91093621240f68ef70d8e1a5c3f887bf18e639ee2dd8ca083db126cb0b93db017a12ec0f6845290930b64548868109360b74af18e7b1dee212478187a3154939ee548849b11dd39862178bac909306ac05e84bb1091134634c86811d023b3416e82d909a21a5c3f587b11cf6398478183e30bd63ca40e081c312e13ca678f89e69e074f6c0e089a89cf71a0474082dd0d3239ec7818f2383863c7e0df90a489a31a640bb867317e2300456389af084a02ec1558149037a07041498c1f0ece30742b084d09cc31a643408f1f07c6179c73094589e3f4cfc5f94f038d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27641c283811bed27666f48387202127061e6834300fd26fe4df8405081627024dfc9d9080e26fa6d6cf1924d236b2080cdfb020236d498c8f7e9b8b39241b14dc38096107a6e0d253069936ae80b9041070637ea6d4cdd906ea376a453cf7f01e23c82443c527110a227c81f4885910e229c20388849ad30d0c6b44da7868649f49044b33913e3702324d5f30c9256f20f8c3cf1b4e0ecc76c82b303e10ece1e78b330766218a6d3c59b12462e4c5178c6b041604a47634b6585661b4e6d38b650da509d66d5827501e21b4e3698da896df0fac0f58b6f1b9e51b41ba8dcc9b83149c8244887880a102c4434b29aa1a2ca2126c2b3049936fe1b1833d26d615bc2f0825d1cbe08626ccc33d0bc1365620e83f3223610326b4d27d0bc51f9e20c87e726d51dd63a587749aab35546e183851f2d35561c383811b7d00d68248a791ce63f848208fa51efe05c41ee8035047e007c2e64d11a0a232446678da11a6934061a185952411001e0038ce98ade177235dc6bb0d29337eb128fd88d9b1b346e24cd58ce215a40e346cd9f320e0c7d045cd80f61b320f8cf8705623b7c2e68ed683df07c40f581ef1ba507c66e281f11f112eb65d682b3055e3bf25d6cedb1f1d2cae1598b2a87cf49f41a643df87be0f9a1f5c3eb175922d65a48a7a907f22d42f8883e9993405c6fd9327070658248204c2b99421062607c36d00e92d5e14e9204965b2d5c7d9837916592f7e6fd80791ce52f762b085fb0fc52f362cc91b4975b370c6df83751b812dbe0f783eb87d60e0c1be8f9487d70fac7cd40f581ea2d946d3427584ea369a5b2c38306f23c3a5abcdf31b9617346ff47db88161f6a5a9d30726892d464e8836713bd2cb681a90210b9a3ee2594cb29095e125444e4b29915212746704b25883208a2317d04d1fc218bc8204a59880e296258dc0ef1266224465a8ba1032e0c346b4944a94ab22ec69b819712dd28fe1058a3e93f713dc274894693a7101464847db8fb618da4e4c1c32155256633b88010f6a0d542b9865f2549255e2ae9154929f1a4c25c80db1ca525369e88558926b24d42768caa912f12cc24d88969213245c2768c1a920724245ee84ed1205230646184e91181241648284ed17dd23ce48b84f717f923c668884e9197d23be7798bf291db25640948d0c918b10b4a88483b929a13b46804731918a13b44e946f7853e3e7a35ec67d0cfe3012328c3a3217108be5ef835717e105de33f849714f5002e0058177163507b641d8a7482ef05dc0058b5682ef002c0bb865103da08bc35e88ed05ae079421a835d0ff20e8caab804b2106137235ec24903a60d8456384f3085e3b9c474422f83da002c11786bd06ff13bc58a422f845e19441248176845f07b400581771e9e2b1c31184f309ce23a487190c3017a2c4437b922a83db1944005817703da092486388ef03da0dfc0e1800b11e61a6433989f30bd6200453d87310cae19f45908c7b163202a40a486c3219a26143b88afb04da08ba477c1770ca207b40058249161d1af60058b0e86ff002c35e837f161e2c542518a55162d1af60f6800b0d3205dc3398e03181e416434b8bad0fd627ec3bb8957168107b6005869911de1af456389c927b623c40f6894f0bd627ca4a7d0a514f62dbc33e834f1eca15942dd857c8d7b23bc339862327b61af447793db1392295431148ef8ca2002c34c817711de074c4a78ac7162219fc24b8a7b0bd63c7c4f9494f93f2253a477cac7095a1944005817711de1fac34b867f1e3a2c42477c7b1267e2c5a328c00b02ee23bc3288b5b16ca27e605e958a8ca3002c58a8651164a002c5868b0f06a21a645868b0f0bd22dba479c8f303862d02479c1c312ad23c60f68bcc8ca323bc0058177164a2cb405f81c31c0e42fc4788b53091648c425688f3165227e45a88b03072a04a41058650981f19fc935814916912d4e592800b02ee23bc59681c311e21a6453d8e07017e19cc58a8b0d13e6541c474803f096e486c202834f25e12cb634c8ac72bc617a425686730fca1fb440086d5214a29ec86f867b0ffe3d943618807079217e4a33836f2a0d2c96477800b129e3c8c4ab494f9682070c53a831111d123be005817711de2d6c5b290c3017a2c9433f894f246248ac245834f2cae3f424a7d45d29c124be5968a7a91df002c0bb892f11de2d4c34c8673129e20043da8b0d1a162c5a5a9cb53217e24e25a9cb15161a2c5c5a5c757161d23be00588ef02ed255e0128f3691df2c344778b16929f179c2f48b2a925f002c0bb8b0d162e29d447788e906220d4c89148ef962a1d5c58790c31622541c24b88ee8ecf24bc27784f7129d002e005876712ae0704a1147678016477c0058c2b16a61d9c50e868118422d2c5fb84ef09461a5c3f58e51170a009444092a09697002c0bb8c2b12ae2d4c3b3824900162f944ab8b530d0205dc6078b4b17ee129c39e4c0f8d023084278828717ee42fc3a48eed095a29ea5a9c00b12ae06f4a11495780164efa39ac4090bde0f246c993a10c6e579c1218171220905ee248873c823b2fdc046c42512ad002e005811d0e6a05dc046817b1c0607045a98c0f2576070434c868105ba478c4d789a91e0e0f8a5a9c17702f604740e0800b0e6a023470186990d021b1c16e91e3135e26a44b88f071aa9002e08e873502f602340bb80bb0382) (q (ReplayFast.packedGroup 6 0x10bc2258341067a04b42c681f184321784432412d812204b40718e32825b024405b8e5906b638cc06f91ab0ab21b1cafe4091816e122c25a80910556557c0e0866f0cda0d3c19e835b025a58b43238c45176e1cfcae8893f1f89024605b8555016e12d422484470552221c10f85510016038c199824d06860d1cb1685d90ce2355c34a85a50b461664103809103e1221e15480b7096a038c22484470ade19c434a88a5110d22ae48192a2914b19c41a185a50b462f342f18f8b040d221e2a8824c910b57f420e80730432365241bc669106d02de05b88658016311242ec2a91e7521662e08f6e9087002c45d40b7837a02da076cdcf1bb902de076862b055602dc062462b853a0fd46f643878cea2bba126c0f510fd03b602b80b7098e12a412680ec85df16f4ac396110c0e560a076c1b3018a03b2126cf3b0cd219b414e80e31c1a3d1a076d15910fe433473c802d20fa00140358bad043203b44f940b7838210bc2b7824d08ce0bbc016907d0406001404c806b00d251c432680df0c0e02dc14e844f060219c431586d10d2a11dc235947d069e1a5422a867b02e60e1c0d995e926622192236c8ad095a22921c3c4b3095e42220b9cbad22422c5cae88b1e816f193430380df00ae15bc21786471ba611cc0fd8219176e0d0c225848b016e05cc42183751d8219d42fa88010f6a49244594375915a3bec42d4173836638c205bcbb70c8e30e46188a230cea17d405b924912021ed43d682b111d605ca177c24d08ce15bc21782ef053a19c41ba84c50d2a16f4b08860729360d0c79e88a1089d0dd614e84670ade11b41c3871f075a176c31c8641040d0bbe0d982ef01c60dd2233c35b1cb50e1e866829d089e44d42b7846d0e3e10340e088a108ce0d0cb3f833b036607e44558387095a22ea233c44f114255f4034840d03661204224856f069a0e4423383eb0da60acc42b885d10b22bcc42d42ef849a15bc21781b31ba604ec1778473067a0e941a18057000610bc1549075110a01ac142821901423dbc31d8ce8910b119c43f4473aa8a176a0fdc33d2a8a07ea233c56f03f259fc224834d01ea0eac1d2841a85df15bc0d980df00de01a4038821900a247f42f0834308360cf411480030552119a126c42f049a0bbc14e8473005a01a40a786d1089d11ce2b7842f08e60eb47b986d10a5e0ffc2ed4855975a2152239c1b3089e5b640718b29098a07e49e1888685df038c2e581e90666374c09d8473005a080c002806b04322ca426282ee8fcf39e443f447381c606cc1bac4c51c6509362b7842f038207a422a8375053a11b4338871f0cf6170420687e7005a460c04c806b00d201b4227862901fa0eb4555844b14520d3c19d824d110a11cc7158d650f9a101c46c4e2ba916521c25995d09acb28a44fe908f294235924fecc2d080e2f823f3c1c106ea0a74866846d085e170438f82070fce11e42278aab08960cec5b0447980de01a4146444f8272289a206d56b22ba0c0a1bac1b306ea0aac206844f10fe39e4016806b00d201b410c852d1c55113e1d68478881b034451480570c8e10bc06f956b235601a4016840d067611c4227440da6ee06cc206447393fa2452206c003069e2edc6188ec1211d000e001891686eb15bc21781b3055241d433885c108e621fc1ef802d2306001404c806b00da086431491fd081a0d0c19e837488e7037c239847d00d25b6401687dc9c6707e443f4e319dfe03c47ae4e2b8cda19a4754834306de18a42f14d6986e6559c6b44e0d8686029a6fbd33f24f2352a6fad47918f537ce1d6962e94cf2ed433a8a6710021ed49248cf11a5613f468a4bb58d361a745da4a6790024b4453387b524f2349a6f6c66d23f92ec634d869d176137a69da90a7040d378e6a989b51a89021604294330245376e14e83010606085c92b80850245373634b87eb0f621e0c2bc8dcc9baf08640034dd3875a58b2076ce9d01da38ac77882271dc92e8e0198862831f19a4337818f174531f629383df113e39dc6fe8f83232e3d0a555c53708d61b42530caab09bd29564b78a5519260c4c0aa4a2d86ae333a514ca2d0be217bc2f68a28945b28b453085f718f928b62f985f5145905ce3f888012a0205ca252c96b199e347c5e988b7094a34d26e8c5f10bea35126e6c445197d36b61ce834c912b34dc69084fd19fd116e7908f7f205e29e4824845b01e22252177cfa51f823c847a082ef1ff9299e6958bc914ce0c2c9684d559f4a07ac7f04375905a221448080f11ee20dd47b349019e160dd4789482d9e363e8c7bd8e6d056603c44164485a36a121231ec419166909368238f1b1f4640e4126902884eb19b4334866f28fa12249b6852d0746537207ac0f504e9105e2158cd4811f105c04783ce82e705cc31e890099bf0d6c03f4b69a1e234d2501ca0309112d8603f8dd70fb92cd61b1807e9407042c23f48fb8d1e15b42db46cd9aaa1b321d9d18f2a8612021c3cdad0d9a0acc1d995010fd623ec5018b6916c22cd41898de2870b337c6e68385070e3f326e6cdd10702373266fccdf1ba537662e391a89baf11240624dcf9fee0e0c7f64dcbacfe01fa6d4c7dd067627626c8cb53264d050e0a18da906f20e0c7f841439fd6375c1be8fe8800738cc6c883791c62000c6e581431d11372e74783791d2136d68c5918c9b5715aca4b49d99b56) (ReplayFast.packedGroup 6 0x10fc3c387b5110621bc5a092a50ca603d442d438d94520d8c58e88831e6a2cf41d48b4285673c5c46c835714b61112142d2b9165e100c62c4035800606c40e090bf0d9206f402b90cd01520a7407486110e3e0acc4178343236a19ec34a846f08fa11dc1b5828520fa044c1d98861006a54741b187f511c223641c6865b1afa246c64991a119010e365c387770c021fac1c690df18f100d68a584a7006921861b187f5163a1b4ca8e8d8d202e24bc2d54285840e048c142928325ed20be15981b10006070485f8363219a20bc08b83b32a3a00e21d9c1b1219a000c0848029022e1b2430881bd053a22841d9841b089e1a540398537067120be15981b100060a7436486110e3e070485f8363037a081c13e8285067236442b78363097a51f41d5841b00fd0ace0d88003053a1b2430881c1217e43340de820305660d1c1a191b50d2a11bc23e81231b7a0ce431c85da8da720bc2f985f514490ace1b182b30d9f191411442b38e3e0d8c3fa80a90916042c32286cf07d61b4c43782b3088a1e1c3c487b50fe654048a5857916cd1b3e1b18b1d07d61b4c43082b316462cf459f8b430d9e3802308d0bf037a3bd42de84bd0c0e18441a1836d2c220ce4035841b21c118462d88f3d000a3b2c45094208c0f181c30883388703101c808437787020ddc814488396ca0faa437c3eb0da60d541a88b2a90c30fac36982b316460d4c59e485d875a0d3242dc65b0ae6352242cccb5199e102462a485784062f3411448439bb6060463241b1837a06c21becddf1ff20df47fa483d8bda17cc64848318b821ff4310901c86e330c46228bfd0bb20d5422287870f121ed43f986970caa0dc42b945ab87160e3465e41b183621b1c2d5482f946e17dc62644b58fca4a4425a45ab8b560edc43247298e522192416c9fb195213b449945398a722412394c3a50ad6029a2d5c1c11862000c0d8852b27ba16aa381c6750fca26d484787ad06aa31422d5c003036214ac1b185ab1452191c2ec824d0d3a1c0c6be45d9988a129c5fe45ab8362000c25d93dd000606c425d848b1452191c126869d0ca62f5c38195d0849b09341c5908e8b370d3c2c9c391012d163633a87e50f5a423c92493808a9715bc70644b59996323475c8cf6893b0eb4b2c44718716111e92493b71a9506c662286c9001606c41d282ef8ade11ca0d8c64703620704364800b05de1fd442f8c311262547495143b7874a1ba21d4d5db16e64a8a1c6c35106aa31fa1c5c35306aa3152126ce0112b2315a0d8c1b1188907c60688dd32c5a0ea49d841b1800602fc155866d00161b24239833d2abd065e3e68f1711b21da458e40f5a54603d20b9c005237504b6189891481fb065c61240f587b632fa05bc5ef0bda31fa057c55d070d008e2b786072441000e05b8003005a460c37880690132008c07e8e5f037a070436380af06c636fc7cf8728815f397c323813710fe0f5407a8917188a3d6451484931c6e02ba07ace5f01ea12cc62240fd816e000c378802d0132008ca38918300d201ac0e08203000a10bc9e1844d08960aa41a7833d068243f433d81bd01521b1c06f81f1144e113c09391b902e603f423885aa81fb12742598a4719f6317c2a5893a804706f4001802d00d2008c0e08099230602dc72f84c309161b1c07ac1372b2203d41ea8dbf10c903d63238a290259008e2458003005a0264a38918300d201ac3788023016e12d407180f5053a43345138301037a07041018005088e112409c821b01fa15bc3638537075a1b4433d834d09f60d941268a290b561a5c3f587f10fd21ec43b6878d071606c41ba40cf96e2033c67d424d945209345f4859b01e20eda126c48b0d2e1fac3f887e90f621db43c6838d071627f40d8c57506a64a6c63040f5837a000c0168069026e02dc8c180f50556070422384490d8e12d49758647091628a42a393771862311439f88aa81eb02dc363866f0c8e02dc25a848b055256246f8958b067a28a4b168bb7188a240c7e240038006433406280b70d8e000c14e80b701ea10bc22590fd06760cf49e181c1036209322a5c407249911c6514854b1106226c20384708a9757445d6885a849b0934afe844f0a9631a2238c83d11064934418424d8fba17042c991cb108506c6001842f01ea4f0c0e0829d037a112c87e833b067a10340fc81b10b1a0ce48ad87dd0b82164c8e540f58006433406280b70d8e02dc2a38003053a06f4238947100a2070407a8b45219a112405b84b5085e122c206824d0aa201fc36992eb03ee0dd441783eb05662184431885709f2576a238c0b70a8e11c22d5c889116e101c4164471800603d48668449016e12d414e840d049a15440a196d70da503d605b86c708e251c48db80f488e3000c14e81bd016e0c0c07a90cd0b1a152464d86d1067103d6001829d016e10342a390cd089212d4126855101e9093614e81bd068646d48f886950b56113c2cc8479040d000e0de824d0556000c05b86c708e116960c2837488e3070423880df01c601bc23c883710b111c6019887e800706f4001417f8ed221ba057c0af07b62ff2001c0b70aaa000a048c17f01bd000e12682ab0cda19a40e08091016e130c3f3847101be000c03780711b7e1b1ca0e847901a6545c7b74003aad611c406f806900a2000a126c09110b904b65db8c451eb202ba048c1bd0122))) (q (ReplayFast.packedGroup 6 0xdc201ac003006a0a7463181bd248600942b7815f0d92176c98d847b0d2a00d414e800318c6490c20681bd004a15bc0af85db033e383c1a184c7090111ee19e83430b7a0c742d884c1000a3642078c0f11e4911e603989cc88ef10341818157083707e442a428397e64ae46084113831200b4089415f806a0a740019243037a00940af86c90c0e1c7c14183a50c7e19041e8804b1a310a0e01a8003053a06f40128c630382490c263815f0d92182c3038363050651c4016841b13b10a0e01a829d0006490c63184a905064d620afc6390d9100d6001815f006a11dc432433591460cd223bc1bd08dd11ce2778d3688df4dac1778ce9075a0864035806f00aa0b02235c55d0b0e49142ba4377999628fc5d0415f806a0ddc01a815f06860d1c2ed8864889f059c148c8a300aa0a440358f6e877b199c332834c82bf219401a856f02be176a160c13d09ae55dc0b142af855e16dc47d8dc50cd2490c262415f867a07041a4803500060b040af40b7816e20f46a243a99cae3fe41de8fee82bf558420c85c1166a00e426384bd022e490c0de866902bd0b0619e856f055f558416085ad03820aba160d5610b76034c157c68f097a0aba01ac865037a152c01a82c10d9218fc1e683a910c910e64008601254a1ed421c43a9868206f4053437b87ea47f2160c035074a21920c4c06b00da18a201ac0030312490c33681bd006a1b242398864855f106412bcdc5007507ee5eb908f1a9106c6451811902cd06260018189036207ec12b42758ada0b0212bce4902620d8c6c8824da0f200e20fdce490c7616fc1b1803a836307ec00181891c9210640d8803883f7000c0c48e490832080c0dbc229036307041b14189837a06c43648003098e13140609561085e0aac0a1834103f65374334848914ba062402a81b702cd06c636480352c2221920a1c09101be2c140b341138226098412b41138c52292c7b74035800600d405d833d07f2044c01d841b20d200a4092411380060cf4ab084bd0916000c01a9243017606f40e0833d2ac20fe40898143034d057e45181190222057c9b68488834f30c4622893117fa0d5442f95d0828716f431f81728227122c20c81130c5217040378b35022209d2089c41914520ccc0b985970406050c1f58c31188a2ff415783552ba22d6c329811282e705cc59a411394520ccc2cb820302860fac61882af1e6e093201ac1bd00060cf4ab083f9006a12fc089413596ba1d24535849e806b000c01a931b067a558434784c7026a18fc01d413587f218a4310806f075a037c89c8480806b00d419e83f9022700ec20c841b0c7602646c8403b8452080c01c4035806a000c9b682a92a0900d6001833d2ac212fc334800306921224ab5809101be01a4a3b4003837a00d41bd80030676025a011d6432c89000e1bd80350362000c14e8023022600ec22780e7086a137409a8123034e0dde9b58864845b3344a0b8ccc834f440c9d18300824700a40d78122826b008c1bd81b1053a00ec2278435109100ee00181b1053a0dec0118113006a1b1c86690bf037a01bc038957d034e44d409a847906724dac2b783d107a61cdc2a88c8b067e163c2d38843021214cc074803b11ea3112089c4b923720ea4227402386f600d40d88003219a070485f81bd053a03a41bb846f00de01a4038957d226a04d4235833926d6210c83e8203000a044c084856f053a211c11686670046107c53c803a845b211c5c388e50b66412444a8d1721be1fac6c68fe11ce62264524822d0eed11be14e844f086a1374297807307fe4dac19c446b86ee06c400190bf0979100e66895db197d0e3634b80f50fd61e0c66c8cd10be229021bbc1b10006433414e837b006a02a485f81bd06ee1994a3e834f071a44dc08b802902120ea4240844f09f64c5c03a83b32a3a002c0778cd3088a1e0c3d38d37280e14f21d9c21723f90e3600181b1037a00d41bb843306f60a741c683a9089e137423d812328c6468c1e843a9aafa1e921c6c37b036206f401a83770cca51f41a7867b08660a74805848b08d60e3426e844e871b06c4001837b219a02a40e090bf037a04d41c58cd3113234846a48a730bea09ea1c5c8e51b9a1a5c3f587b10f06111465f85f50aee157451c437b806a06c40de829d074a0e8c19c806f089d0dde14e931b032f43f404b400d8b6200341034035806a1b1c0cb427d8d3632aa0cbc0030362070485f803506ee0e3413e829d236a0d141a18347037a0dec34a859f0b460db41c0907d005210742ed800b15622db47ed8a2906c6065c317824d1a890e066d495ff040d0dee8dc844f2bfa010a13ec03506ee0e340d8829d000646d41a28343219a06f408b837b0b46081c1c0961104fa0ce21c0c4791092113a0cbc7cd1e2e23640cb838b070103d607a8a7a871b06c414e8003236a0d0c0e085990b821a5432280432372113a1bdc4b90d290dde01a86c706ed00ee81e916f1efe3c848178fa51fc239cc01d83e102da08fc2e64377800606c40e090bf06c600d4866838d053a0ea46c88029007257f420e844f07da0fc465b403980720ddc808837b200d0ea608b855100fd0e360d881f70406000c0e090bf06c600d40de90cd053a170477a838d10ae57f42279421086a06bc842915b09ba01cc88d438d8152122c085855114520d8c1c6888310de2d0479786010cba) (q (ReplayFast.packedGroup 6 0x1eb42518587a4922fd22a3c69b0d3a194c5d88b99171e0a1c5d744b18d3a194c5bc8b770e7a2e021baca2916921fd433983750d3a1ddc3f58ecd0d2d0dd65c18b7916f62ddc5c08d6116fd055e005808109620dd4060815705550dd60058081000611f400580810c8e12c42a58151017e380cac48b4920b60d3c2a3844f2ba105462a586470ce621ec760844f0eee1fac7b490df034a05441ba455594f619f43408b188a971a6c34e8b7c8a8f113c7438a7a8a1b10b4060962c8963002c040856f09570eb4053449f898a12063458ee888fb1a2430991cb08f70d0c0a644799d863adc5ae8757093d11b65f984ab10e9020600186c301010b5e361800281030a7400180811a9a490c63190cd01be02a40cf882511be130416b846c88ef15bc3448613236a2a1c0fb85ac88db541c65c92a70f1d0b5e0cf873305ae4dac30986b50e3e2eb2040c00308da2d0486680a90d021aac14e864305be2d1485f8825163a0204abd8b3a88db4334054829d0006113c2368477217e2094a838ecd2546541c601957b17e511de43d8c9908ee0b7c58a84b1162d11de43983e510e911b6760891929120e9c1ad8096889f113c2f885f51859113e50f85ed1431106e5c5830d122d0ae62fb82b887974f14ae243af990217dc53243a99d7a368a1c1c89520290e0634d8d2086eb12cc236412d825a28821b8d09d043604e219cc2850da503f643e80fd1229086e037821b2cd90cce61e83cb14410c761ab87c706410a464478282851b30dc5f48357289905fe0bf906684fb13a44a4426198be13d464e42578cba10fc13e417fa71205fc7d440cf819e22da126cdd114de17b453141f59e2e3514624944b1a4d06de7b18f77070636ea0d6cd110b56403a019c0331441069e1a182ee834b122c8d98b28830b18041bb4173813a45e2072d56b01ca4dda0b0c6531ab9057e5e1820b14c5051e97c808921450416abc8eae813f41bc4ac40918bda17d446740398cc20f4a01ac0ef036612a44ac8b1a805b5b6488d4003806a1b1c0014027886a137a006c09109ad000e0068105053a43340019243081a00d4a5781c1037a009c005833900d600b42e083df10f9009e0a3803900060414866856f053a490c2068035295e07040de8c63001a1704013936b06c60a4404f802d20f251c471883a910d5027e0e08363053a1c7c1038779013d00e601c8147820a433414e80032486103401a94af038206f4631800d0b821a542618493004e43f480b88a726d6169201cc105053a0c541808217000643342b7819f001a1c7c921840d006a52bc0e081bd18c610cc2e08671004e19ec9b58a2906c6051c04f907902be00e42458375030a574443e409f837a3dbc146806d013e372c1c0414787be41e40a3815fa4ee59fc2ac414786c600e4245935881e303c47c2410590ca000c08282ab018207040de800d0bb2069a082c00d006a000c0af8147037a02ec0d58105076e113a0a3c003001a19b40ab83ad037a18ac15481c102be35a42e093fb004e37140a383351f164ecc103415f800619a4337803503ea055e15481bd0227135c31594dd01230154034813c804f044c006c03500060244006829d18c643340de92430382038ca57802700160ce40358493098600b428881f91159009e048803500060034631829d24864334a57819f004e038c261887d03f200b483c894c804f000c006829d0382490c631809102be009c9b581570686472a0abc5b1000a130c1b18d90804f057c006829d0382000c92190cd18c600d4048819f0926185439f80e30986055ca38802d004d055e2618301042e0c0c0ab812f0c2a14c42ac9079032211dc1b19267264d057e048873f0006003414e9243219a038c0e08c63040607dc24984c308ee51c423c802726d6371420e8856804f009c0fc88b911260ff4457400d801a2192019c30b171100362b6815f000600cc15580c10122490c071800d068a229424984c304ad00362b6815f000600cc15580c1012206f4921800d000a16c430b821909863664126400d8ada057c0de8161001a4ecc6cc8d90801b081c0068f8b1b3200ea0b0c00300660aac06092430122130a0afcc450016000c01a83330066490c04881bd01c6080c0fb82ab0182124c261841b035a06945e68e4326d622140db4033806a02440018033037a02ec0d5816702c2495c08d8729114500ce04880e302e60aa40af8de70926130c43f803304af1bc412b415f855205cc01a8091000621948dd800502be553212bc8a710fd05ce0488003006a05cc082c0bb035604120b9c66d0cd20ccc048800301c605cc19d859d0b2a558424984c3175a45440058b7482e7024407185bb0cda19a4199803500060aa40de820303ee034c0af800b29ea05cc068849309862eb45d1417380aa059c2aa855704ad057e07186150c2e47bc3f340919dea41d43478035000619bc0fa815f000600d4347866f01220c741b788372c1a09843138371038205ca1b8c62b074a1544a944173906e0dbc939855102e507d68dc850d068651ac28e4091812216ec336868f06de034a048c5bb0cde1a3c01a80030b2a02447c9850d28d50246048815f817612e472340918cde1a3c939927102be02442a38488812355ac04880df02c601bca0e804f043237b20afc3630cde1a3c9fd83f9075e185c2a384892ad607d40548c451eaa) (ReplayFast.packedGroup 6 0x2432393b319d217e43638627071909ce86a808083773e947398fc11fc201f40dd822704e5198619e82ee8c87149c6fc462f976e31b41d7c84514f65a141d74531a7a214c437c8e9e850b1fd44238697050a29ea1c6c8450fea211c1c68697050b1b4c36b82848c532b9cad584de8c4f0eb437a45af8ade39322c4c6c30011020616b8009810216242d780090d260a6c308d0fd085617622d7c0090b5e4dca2ecc48b089516be04085890012122c14d868d0b350a0e752868d06820d1c141955a8b3743f45574589801216242cd94ea85eb0bd42d745b1870e157443b45af815e3aaa2cdc0810012122c14d859b0d26036c8da89ce8b37002447a85898b120024a12808100120a6c346848b159e46d4a3985150951162604080090d1a0a6c87e91b5050646f43628ecc8ab71a34196913e8507122c00281f716a5051e2ed85e10c360862004c081053600240a3869103b605242b58e232c65051e04080092bae0a6c14185890ab60dc42b784672616211434b87eb0f62051c4818a290b29156e141859b08f2297c2ad8c308b37002421782830102575c14d856f08ce08bc36883ad261628a433d86970fd61ec40a385951d461a5c3f587b10af20d3c6e04595a54630c22c4c28301020024aeb85890b2a297c48486108b2b575c2ca84671205165622786108b13020400495d705060a6c2ca8a5f081e19ec34b87eb0f86156c2c441f1885a07c22cac009085a0204aeb8dd28a2311e453d42838012020414d8283217e100a141c0810d1a0024aeb829b0506103c52f86110d8a3b02207c42d1d420d2cb1642838102002414d828286f71af453d42838d1a15bc752400981020a6c00490db0b5e020414d800921aa02a486d837b0806113c20785111a5e18bc3f587830505103e2b7819f159e211434b87eb0f060a0c3d885750af2492432f834f08ba16c41d286c9079a103c39b445d8f061762201c68d29ae536c1938825102d0dee2cd859501024354054840306f6189c1db831911e10dee04090d501521654201845d06f618a4317d0df1a7918a63f587c30b1334f46a38bc514ca144c6a1437b8b2a0204117866506f63d4a22ec45d08f2156e34b92190fd61ec49248c3288bb0a6c22e867b0a6d117614d86970fd61fa43d8878d0aea15e4924855b0cbe0d3c98486d1086a0eb427d834d06ca117467944038b123adc20145958b2a166e52f83b7145116562cd8627076e165447783198c5219f4652831909d22fd2314c69724321fac3d892491a2613a466046278c2216c4ac78ca28c23162475b8bb114f6173633e8c288b13162432a86530cfa3acc1c345898d2e4a8c3f587b10b1116c659c84e909ea319a2cdc0810d1a0a6c29b85a70d7a297c2cd85948b4f4c241a590b88b371a342cd86c51255166e34b87eb0f6238942ba45958b2a1fac86f869718523acc5e38655070d16563d881570b133c4475b92791d6511e633e8c3880130024b448080871b1a5c53d87f10cb61a741ed87bf0b122e72004c08100124334054809108f23a5477a843504fa2264201838d0cfe33f42f68cec88f3020400490cd012202a414d847906e215bc56788450d2e1fac3d881470a7203d451483a50b274dac0c4c73703120fcc8a9447981020024048843508f2297c514856f074a481c6cf858f87fe1cda23cc0810012433404880a9053611e4349894f0a6e22642d8840381ea100c329865718f511e642286970fd61ec40a380f508f230b42d39249198511e6422895d0d2e1fac3d892790af2247c1a783318746025a0a3cf170f9a49e47b04091853638b2004c0810536051c048869103b6236ca1b81492a92062c2b58e43001216da048c147010211e41988a5f0b1e151c422869701221faa198c14708f209f40a38479176e191c04086730d5a29ec3a985950cb2211433e8331243e2f2c4b28315258d11e60a38647010211e4422859311e6166a2d3c4f712c20d548b0459b8d2e1fac33987770d3a4a8c5e2459394be28a42d383a70cca029a0a3c08105361a340a381db0292184c2b5912e812328a43c187950122164c2f88cbb1a1a23b42cd4593946e2934466936102520d3c2c991d681231e543c185ed0bea024451e8a510b37475c2cd9360828f051c36285958c8e113c47286730b9a1fac86f86970caa194c2ca460791ca176621f8bf48b9b1ec43bb865b0aea2ec20a3c0810d1a1b140a385a794be08bc0404147828e169c2d8c94b125a1d9c2d6c67d2431169e323867302ae1fac86f8697178e19542cac7e50f5a15d461441578ce61ec43bb865b0aea2efa0a3c08102ae16543fa894b125a437c3f587b1028e45822cac6470ce6165486f86970caa194c33f87e5289e33922cac6470ce61fac3bb869d0ca616522a3c29b044909f649a84f704f912c669f8bf688f3487c18d81d72b562b9c9204091812217b42fa812914a108be14d853682af0a6c4124147869e051a040c0030d8a002c001808102ae0edc51484790b4612c42a39643045e1ccc3708ecc896312c44978b5b18e21a0486f85a596161faa2a3c48b0d3a151c248938f068642e22d1c47d0005167e9d9963a8aab113c32389190aa91666323800b0d3e1a7432986a10a961c642488595a5462e022c7c58f0bda17d4505458f940e17c45e04491972e12442518ba4845f163c6118c1f045e06722c7c6730fca)))) (q (q (ReplayFast.packedGroup 6 0x30da031cc1917f6018c61241558cca1abc2ed414986be0312044c089144104d6617828d17f503d66178493186e2fa44ab8bfa811324545f480fd02a902162fb85f1192100260de800881031b1400140518a42554a008c3ab0c32176a004c1c1001200442de81490d86000c34881db2b9d0046004808105360044028821b01121a4c98e941121fa0c8c04280650799021604480810d26014414d8011263a0024a4f8371237243f43618085217e069423c80f4810b0044527808100a2022434990cd053646d498e843300121b0c1b880c523720c6cb0d87f503ee122c3aa8899010a1c0ca5540898022020414d80510436002436180890d8e527c1b88105874610d408284dc81130024363808881eb293c07a8ea31e2e165207ac6970fd61ec42bc921924924dfa044c0090102004402886c30112575c85f842f149e211412584c503e61a5c22585950fd60d3c78b934f1101022600880510012527c00480510d86004486680a90d8e293c42287f5108e043478b80f480a300440408009026a055c0d395d70d260a6c028808906b64c741e940518d86575c349829b06b60f54028877f03ee552416541a780121b1c04081570d26002409a829b034e436c21984c7090a06ec32280dd20f2590403241a78102069cb4441bba63a3a320d3c157010216240dd415780121b1c09a8157034e085e2628e5c834f020471181578012055c363884682af002436380110102162442286970fd61e0c86a80a902ae1a9c51d81a7165e350c2f58a4282af211434b87eb042e3adc3e78156842f211434b87eb0f061ec499f86e4834f179c2fa8a6c826b0044040829b0012293c09a95d70c8e069c10b86930d8e18445e895d712aa144210bc217010204d42458e230022575c44b8647085e112c397834f1206448c21d424b9c46543210bc1a7108a00445e88081026a575c3238a4f14f6092c1c882172c5e24fa10bc8450d2e1fac3d89219042d092e42286970fd61f0c3d88647149e2f4453d8cad042e157c2ea8d0b172a082c518421797ca13e4898895e83e7521c90c8a08834f020409a829b0d1a069c245859a834f020409a81a70022575c3de8bb30d8a191c527948914f6173453d8e010cfa2f8a0d3c08105361a3409a81a70506020414d8011034e1d6434681352bae191c02b81f7081e23fc527890306f5069e0408e23026b162479f8081053600442c481a7042e436c86a80a9026a2f4452781f3044a11b486d82f483e704d45e88a4f111e31dc2d8413597a2293c12581f3026a3ada125ca4f18ee089418c8ca2844b4c241a591b8842f02040d380110b122f445278647037621b40f98921123a16b448f41bb8636075c0dd41a78b12004404081a721b6124c4228bd1149e085c0868eb6842f21145278a7b1ea6043634b87eb0f061ec490c924919de320c0868cc0834f162447a80110b12211432381a683e707cc53d41ff868e280a0f9c6550cfa0e1c61441bb8d260a6c90f80db2b562b3c21983470911069e5e88a4f124a29ea080c673100629ec3c486570cfa181a042c7f514f500460408011010a575c233408581020a6c1128589001200440d386c7219a0214040829b0982237c0dd81f30202001410b832501c257b445341f3ad12067c59941bb8c724daa0d3c3b7002302142c4800901020a6c15681e90022151c0d395d7085e015c0dd86c70ade06cc14285272a1a131410b8325211607cc83c81ff0406193493e845a842f3ab418141f381c204e432141bb8b12069c21780812bae151c04280090c8e1b1c6e9950d0c5d069e0408547010a069c86680c5010216242a380850926069c86680a9108a0024363819f0e661a5c3f587b10f060ce414885752492197c22e41a78012198400880850b9618b40f481f30926130c0d382071a32228c03581ba834f021400480810cc2130c0d382032d121b1c237863b045107ce10081ff042d06ee10c81ba802302142c4800901020a6c31681f303ee001412b95d7085e015c13986c7036615bc985867105860b1c1ef82850a4e227c73b8fe51f0640046fe80110482092a142c5af0da20eb47b9860b0a5d09ce2c482570102021414d8009044a4eccaeb8057000a07dc36395d7036610bc0f486f50c4e4da409d8c7c84af00140fb8081010a0a6c1128363042f124c2618cc8810b020471180850b1202042a3884521b603a400485cb076e433436383a5015215bc9b583b30c16085c767806500ea14bc0148cb724fa211c25e838b069e08a210bc3b103d207dc002927d108e12f481e902f07c20e5c3b986db17be02246d440858102151c71180810012021412b8ecf042e182c1cc9415005218e410342178ade3b3c67485db042e0cf41a183ab00ea505401486c7040e12f43674257810a020486d80570012172c31681e904ae183410c86c70c72190442384bd0375095e04090db0c8e09cc0548589108a00242d78bb70d8e0a12042c27301521624422808121b6015c00481f303ee00141c680850d8e18fc6d490db0fea182c05488450916045434b80a10fd63a6c1cc87832cde095c1d78f17163a23f446c469f9d360c0a34ac43510b90ace192966e810b15bc00281f703e6075c86d8009053616bc674864d0bb61b1c200839126361fd41618303010a122c34b87eb0f06095c19c8a7b05662c721c6c1cd04e602a404090db0b12) (q (ReplayFast.packedGroup 6 0x7cc3f287ad27de122c0fa9249186d03f62ae8c3681eb002436281c1019f06cc07e80ce81bf06942f886770ff61f041ec8cf11756144c67b40cf8b8213145948f7e811352340ab40178112005c0e0829d037a318c00480df0006033c567856f293e07ea075cb871bea20046628cbd15aa333a06fc089002e0a7492181bd1a9a100c06f80cf0d1610cc41291b5004a145424440cf8112005c14e9243219a00240e080a918c603d205ccae72a16058a00bc0cf002e000c0de8089043e435405481c12bae436c14d80090066293c5e885ab06c602e407582252b02131c25481851f6103ae0198a4f25660b0a05cc3630b56293c24984c31f620ddc0af84470f6e1e242208445084a098200bc1bd0112005c36280092bae5604067829b0d1a07f40e090fd21b6069401994f90b5612a42638fb106f6057a00bc6c50012033c0e080172b022e1c61781a5006653e41a64017802e1b1404480c1219e06e4a6e8143093e003200bc1c10d8a002406781a5006653e400b9581170e211c2d584b5185d005e0e080890d8a03ac921866f017600241519561089a537419e833b066a495c00691f10236147c0ac85530d8610dc2e083a90d6e0df462090511cda3c6c00b80b881d7002406781a5006653e461786750112002459484c51c9256042d584b4819f033c07586c3037a002411782510112070414180bb03590a0e04480cf0dc20a0a0d6c363083212a426381ac84a308bc06780892bae030486781b90506050c24f422f819e022400492730d8e1b1400181bd03824354349914b006602a411782d6819f02240048251019e0d1c00181bd0382436c86a80a90ade0e0c1778bd72b02452c01988df075a0e2e6fa8cd287070d8c20c84bf1ad200ea1a3c6c30382033c1288009034d033e12880090d8e1b1400181bd0536070486a8a29015200cc06782d7976e4acc16b428382260aaa128c0892ac206f419e86e883ff101c63741fb86c616ac418413588322d82044c08901c7002462240cf875a14dc368836324a60ef2044c089019e10d4866829d01c604d4429868b0a3607fc062413581c6070400486c30671038e0678089053a038c345931d2171038e04490bf053a06f4048840d00ae0024362828310f9033e044829d037a0dc406780e301d7151c00140e38112033c14e81bd104a0dc2067c1bd0382002406783630b56038c1c080eb0d8e149c25e8847070503ae7ed812d0269038e00481c1019e06f48a5812d0d861b141a340cf8012033c0de81c1071a04b48a583810b1a3522067c089053a10bc0de83710ade19c485f81c100120244361848701c61b1406740898112002407581bd04a207048a58fdb17ae191c0fd425181d602fc1c5408981120314128424b993a0d9c6624089811203ac0de800903821274b17839104960e3664984f912dd092e12586751a91092e5eb8647075631fc6a08d3b02be4d42044c00901d602240e081bd29f2191c1d7838d0d8e092a1d7cd4906a6324a1d5cc93109e35421c6d48b05872edc6a4867505850b5e5c388010f6a352416b937d24f20c62044c08901d606f40e08bb70c8e00248a58fdb03f50946075838a83f72e1c40081fb0f6a4df49248d48811303ac0de81c100120e2c0548057017e09448a586c701110946075838b000602fc2b781bd038217041c68dd700d6094468c438d83ae375a1c5d0d5000503ae0de80ea86f72e1c1a6d08d08e10d1e1b184190fea17042d58d7f2022414442c896b16d23242192c65b064903ae36280eb00121ef40e0864729162ed46178c37109e2fa219cc6c5034d03ae36180ea86672f245d58b9317862eec6b08ba0827733c46628c870df634aa075c0eb027602fc00486c50382069a18cca2d19210bd614c879c85af200c40087890f6a15cc32f855d0886331209dd0d502760b5c0e081f1170e00247ed81a5037a293c32383630b561b1442384bd043e3ec41bb843902bf057c6a042d785ea04ee86a86c5038204ec00482d7034d0a466178c3717d2302c6128d6117f5095e6788cc5091a34aa0d3c363108e12f420c81ac827737cc3618009037a07042e080570276069a075c0eb0d8a095c004829084af435412b80eb00121b14148c1bd29f202a402b808884af06f418c80eb00120694362948b1c76237c0e08c2f0522015c12b43198666031400480eb063206f4346829b0d8a46d4217931b21fa0d342b486c32972055a199d0d5063303ac17ac1bd001209ca075c319037a03ac17a428d867a45fa075c28d0cde374c075831985520a32075c009037a191c36181c1229603ac24586c5297230bc62080fd14cd0a3618c81c10d8600242e0828c863337cc15580a90632070400480f4864b1a6c34e865d17622e3c18e8b98863307040de856f085e19c436180090276015c24381a685eb015c00482f4826b2e1c09a8c4085eb095c43e429190c621a414c829085874234223429190c62224458889d11221a142ae84251e99033e2628b290522033c790429188321314594905120810a362618363092616ac80b42838366288448a8b1f17d2302c07e803f1c3d09ce0968a21122a2c7c5f48c0b1712240c60c88dd1879095e510891517d23c545fd40898366522c09680888497240c0ab41f3836619d46248d6c834f288448a8be918322e24094803f1c71069634e8699179d055e6208c2f0666) (ReplayFast.packedGroup 6 0x2e1c361809b215630bc3f287ad013d020600480dd176a000c0de81c101021b0ca56824d029e2e1c3f287ad02ae30bc04fcbfb2322027a0abc1bd02d2000a0a7c0e51c0603c2075c7ad0af1039600180f101d61b140a790cb098e000c28d80170d1e0dbc0728ea8829f000c28d80170d1e0dbc28e40eb837a000c078801701022b7c00b80f10006020436180090066053c5da80c101d652b45108c410cda07042f8836f106e30bc224867528fa2e243fd880307221f043be918517d20edc61e855f2b5d053e0788017029e020415584c7106d053e0e081bd000603c400486c5029e055c5cd800d801a53720abc033295a30bc61e9123069e36da0a7c0f1037a000c00b86130b3e08c46d540eb81d6000a078c01701e2000c14d869103b650dc165818b02ad03c60a7829b01e2005c3448e6e829f06f40048017029e1b0c2d190ab034a00cc0ac8bfb038230bc61284ef108e25620acc0f1029e005c21681c102b202fc0de9231245605745cd80510ada0cd419d833d01ce1b0c26e811b0a3e2ad40ec861f055d05760788159017e07c20acc0f1029e38ec078814f048a1432078c01702ba03c4001829b0d22076ca1b88db01ae055e19b925d04c6295a078c15d00122ed40a7801702ae06f414d81db286e436c46d8033038252b40b680f1170e1e5c0cb87e50ff602a43c2879303e605644238184832f43540ab416d82ba388c0abc009176a053c00b86c302ae026c0de85a3038200cc8558b870fca30bc3d68bfb06aa15e20abc15d017e06f40ab8b9b001a12620abc15d017e055c00481bd02da37c4139416da17a05720b4c47d002d057600b815d157a000a0aec009029e1b0c0ae8169187a2feca3c809b11be0704a3d8c2e82d3005c00481c10c264dac0d6415d829e1b0c0b48009029e055c0e08bb5295a30f462085e501ba30bc33a87fb0f262e2448a8c0b184a56b460c4157802e06f423e414f802e0204348829b03b60b2ca1b818b0d8a0cdc2b68263225d041608582aa81e315ac309908b068a2a1a075cb91002d037648a830d1711022633a8b1f1816306461e868708521d1201ac59f1c31005e00b8009006a0a7406e81bd0382022456780eb248615bc2018c151a9103ae01a80dd053a02245678693037a005c1a58196812306441e84089806a037486a81bd053a005c04486c7012200949b583a50c1618fc1e8815b00961a7a048c035037a022436180170d8e0a74048837104360412048c0dd006a022436180170d8e4dac3058091056610d429792068123022400b809126d6182c06e83a501d21b1c0de8467108e172c36182ad076200240f482a30a4e225425e8373207640b41f083970eea0baa048c0dd002e06f486a84670189022601a80dd21aa07040de829d002e002404492432bae100c075856f26d60e94364873707fe0fcc26192ed02ba1562044c009038206f40ab8089006a03c485f80dd21aa06f414e815706e2005c1d184350436024400487fd0c42070415682a3284e053c1918e9b032205b41629087079905b60d7802900ee03a40f485c11f0a3c946ff82eb02da1d2c88f414f806a03c485f80dd21aa06f40ab81c1267247840eb82c926f617046f440f1802e00d406e90d5037a0a740ab8371086a42741d184dd0436024400487fd0c420704062956f06b6397445d80f1029e55e44c540f18a9217040784157806a037404881bd002e0e942b78592812306f404840dd80061b0c0de815701ba000c01a8107053a20920abc1bd02ad06ee10a91d882af000c06e868b006a0a74412931d21720dc206fc43110a503760de803501be070400480dd002e03ae60a8c2e81bf06f406f40e3a77a179c9f640df801203740e080810111037601a80dd002e000c362856f26d60e9400886af0d6a3dd4645804b07a503760de8017000600d414e83a501ba055429b40dd806a0a7415580a900120704126812d00061b1406e80ef18321a6c42380ea81bb00d43628009217e033a01ac017006a08bc06f815700060a6c86d90d50d26038c3638433098e2b3c87e931d236a06ec242947307a6104406e917c81c709440ab822f03822e1c0de800917f60894239803301c50896004822f04a2055c00181bd03822fec14d80df044a09820abc1bd045e070400b86c301be09440048bfb0ca2098206fc009188a06f40048251006a1b0c117815701762fec05480330d8a310446f8a2101be0a0e2778c2482af00243618251034a08bc0e08b8705560a4c3628bfb185e310414184ef02ad0a0e69589f719c1098660c84e902ad094600b81bd076d08be00b8b9b006906166fa818481c742ac5eb87e50f5a35246fb8de2806b038c3618034843f1a3455941fda6360f4a01ac1bd0069018e0318b88828717b4620406381de018c48a4035806a005c0a18e0300121b140778647038209345c38f9f02bf2ed40af4143802e3e7c0a141fb83ea2e1c126864702bf20043da815e83eb1a745c441f3926624ec9238952830b327465495ad196905665d08bab248e2eea0a1c009028620b40e081591881057e6208b4f185d05666178c3718160e6c5fd41438012070412680350c8e02fc2958009295a2ed4ac4834f211e30ba07acdf517f500d60a180f50012070412686470d8a170426384a91b1a432c61780350949050e07a80090382093432380170d8a1ef42e08bb5295a))) (q (ReplayFast.packedGroup 6 0x3bc1448647108e12f46bd8803246e1e24200905117f64cdc1ec834f07aa02a489b946302490616344800b0ad6184c2cf80350b6e057e68085c8828b157c1c340fd828a000c07e82db017e48ac1af81c681fb03f40a2800305b6092413941598b9200d20a2c00b01fb1b0c051c00f0c261a2401a80a30157000c2e440a388f6482202fc9c313aa27744f0805f1395016e973882b191d003e361800f0016069406e80a300b6000c36280ef0156070c5c380fc81cf171c65040ab83b206944f089df132226944e889cb13c6158414c84250cee0afa051c6c3001e028c02d80ab0386039c00191f901ba06940a1948b1f3e52b20a1c67501fb038c3bb87bb0309039e00189b88157028c29582908147002c007c6c300b6028c36280fd03862e1c0a281d901ce003c09d80ab037a2d0a055c6c5201a17b434e80ef053202ac3b082af01ba082409391ea81570a6480685ed0d3a03bc0a180ab061a05620a1d00d0bda1a740778cc502be24ca09dd1dd1979003e073869d028a076402d80a30d8a03f407781c3001e2d9c5b588f916e2157418685ed070d003e34e86c501de2e1c0018299001e1d8415780dd0412049c17b87530d5a050c617400f85321a740778b87038202dc128800f027602ac18689531276258c6b089228277353c67d831905f902ae40087e50f6a1e1409d855d0e160c840d7400f816e1a74693882712b634ec67588291a8a31fc186842508124a949d392d307b241cc91b8359032a066428180ab0ac609ac0074251816e1a740778cc5126632f40afc55d061a0e1a073c05b01461b1407e814501de000c0e185c3170e2f244d28b0917562f0c5d08bd3066615740e784250bda0e9c3b082af01ce0374af992511dba35cc15a8f90828b03f4362800304a21b1407e891902be2d24001805b03861a5c3f591e3028a47e2157c3a7241e138433586b31b3d057e57d80031e71028e07e805b0d8a1b0c0e180a302be30ba0acc15912a506f60de8b4c82bf2e1c47280dd0286057a128ca0505ba2712051c05b01fa1b1436181c30006028c82a91f91692239434b87eb23c605162a6877081471b1407e84910ce6239402d80030386028c12882dd15fa2c045818aff11ce05145834251892219cc4728997133a266c4cc88bd1346051634d85ed028a05da122c5f30bda2f9a07ecdf301f908be19e958881fb0914149805b03861b14001822f176a07646128b89185e19d407e8b4d16aa2dac47c84292b5a157485840fd983224540ec926b0cea10a427e80fd216508be3628003045e0abc16182b105ba416412842b1969226144d691e3061a13cc094926b092e10a427e944305620bca161c2c320ae0942161c00305ba260a157c003135e0b7458a42459be6091485e829180060b6a122c245045d098e2048ba6848b1b140018245162a4154128c93916921a5c3f5879516261a6c27388b50bda0944130cb112b5a2bea128c6c311ed091616e800305be0aac05f8834845f016c112c1c303e3000c8fc41d983b22d343418b6a83b31a143438cf080b7016c031c003038d016e03186c30016000c02d89b880c7000c03186c30cda08ba0d7c42518bd057667b8d31091a332a031c6c300c6057432386c503b1018e0ae80630d8a0aac36180a9000606bc11281f12156062c61b8a21188208c60f98c3c83e3159c0f84225800602a40d780ef0c8e02146128c0b17122fec33b92b5248d06be0058567035e07c61d380a6835f2d2432387f5035e3b3453d869d07b62de20aec2ab00c6000c05f8df30011018e36186c5055602a4112815d170e08c40f8824d00c508c65c388e50c8e28a419280631d9a22d20aec2250d8a08c41db800b13920572118c2250d8a08c4042815c8463000c0058567045f03ac0a342258d8a0aac00180bf044a054416d422585561b1405f8003098a00c42e38c2b0fba369c004421b89ce230a0fdc8c109da13dc4e341f384da17ec31987d30faa1f0c3d98513191e2c220ecc1d903e203bc0fd41f18006166482a855483b30dd414841c19396270c4ed89df13ba35844e8405b9882288461b8b8900b630f20dec48d16bd06be3b881ad8be217bc5074197938a276c4e8848d1395039e8e284e10a42039a0c5c00b137106160058b1f186e31046478c3c82db2c7c61b8c0b06ce20320b4cbb5183230bc58f8c3718162e2462084290cea0bd20aecbb518322fec48a8c0b1712309465c867707690566246893a82af10bcaa3414f84da073c01f8e4481d7171c9794085810a28bc2f78a6e80b709b402d40818006171a00bc0030013002c16d40038012005c040829d000606f434881db286e4354b1881c10152068caad925d0ada4c6485f90db1c4e042c8da843506e258442db8381049a20b45c3812d0bf2185429888010daa03ac423838a81d709342ac84010c623562001c00301d6005c3448081053a06f4921856d08ee2d5c1b840eb800603ac0de814f020e02020a7c081053a11dc00b40f1865659ba075c0eb018a005c040829d1722000a075d0cd010103968da931b04e9020604080f10346005a040c01701e21a3c00180e5010210c428d80eb06de280a075c003002e03c4040851b0d861b1421880e5001206f40e085a100662e1c12684dd0b460e8c0d295810fca30bc2d580ea8103039400180f100122ed404090c3037a070436281570066) (q (ReplayFast.packedGroup 6 0x3c3288054801f003c044815f017654c402a80030d8a034425e87ca80ab003c044800302be027c85c86c300aa02dc1a1924301e6070c2e440b780aa027c044800f02be1b0c28d90b90862430c34586c50006070c2e18343271e1224088863c80ab0224007809f0a3642e40af86c308621a2c36280bb00060a2405b80eb00160d0c9c784890362043c20c8167067a015403589b903be2dba075d63b215236e205bc09f0112003c0af86c32172430c36280bb00060d0c9c781b10832171c59a92430cda03aa04fc6c3016e027c0a2800b0671027e0e1809e816f003c044815f013e1b0c05d80032b1a070cac485c91bce050c00580b70d1203cc87e40b78b9210640f1816d137e2d44814409f8d8a027c005816900061b0c14481af1372211c05b8c4082b309ac62040b7883241441358fd8813f1b1400186c302d202dc0d78159108e000c2e18289013e078c6aa41af82d2044e36284bc813f070404f8112816f02dc044416b8c36186403a415f800600240a2c08902871b4407ec6b30b5d027e51489bd01fa1a74ab6809e8227265c4cf899d0eae265205bc5670955027e4bc897312ea05ec4bb409b8136314c2fb8a3c813717c42f78a2481131b0c007819d0176022462e8089001e06740af86c502262ed4126809f0286026c6178033028a30f204fc0bb01a1022604f815f0d8a044c00180b7297202240b58c4118322fa46178c2517f630f4204839506ae0efc0ccd2f526950226089800f033a027c0af80b70176430c0cc9589069e2e2458f8c2f053202220a1c15f013e000c0a185c91c3105a60e7800e82bf044c5da800f0006381c36281c3013600cc0af90ab188226e46128bfb144219dc205937082bf027c001814301bb057c70c409f82262ed4007819d0176027c06e86c5188230dc60c8b89163e30bc612855d05321a1433a85ed09ce05a45fd84270cc643dc385879b069e0b4401940dd813e044c00181c3188230dc4dc8a210be207cc0d78c3c813f044c5da819d001e027c05b8c3718322e2458f8be9185e157434282990cea05a45fd842701b905a68618168839f000c43c409f82262ed40078003038602140198e0725661b146208c2513722fa4510809f17f5044e007819d0176002c08982ab01763174315418b9bf6499473941138016000c089816b8d12062a089c6c5033a003c001811302d647e40e782dd161a2d2c58a41cf934e26bc3ab89a882d7000c8618b49039e47e482a914502d5073e0e782451859044e005800f033a02ec0e18113248507ee9e295c6833b000c16d8ac9033906be0e183b6833b000cacc400f8d86003a06ec35721ed028e64285f31a71027e33b840926e1003e00781af1881003e051800f000606bc06e819d044a06940718c2f0cea1b14a4687e50f5a07ec04f42258ad6184c0a194c6833b06bc06e80a3001e000c0ce81a5122a26e461e85e5044a09245fd867709ee1b14612840b246e070c13542258d8a06bc0ce81c3000626e4112826b84da2882124c5651b620aa4a4b422580060a24a459503034a037420c90511aee48da0cec0a30aca003c3458003033906be051800f0d16000c005856b033b184c4b481438c2657ccb1f40a3833a31040ce80dd0146003c00181af0d8a070c1248c2f171230dc58f89b90cea17b434e855d0d0a0a6483981430e32089460c8251884e2fea124c7bd295906be05181c3033a2fa448a84f9186e2e2434e80dd109e30ba0cec0030ee2002c051800f00061b140ce81af0e32070c2a5822504920b7449c8d5e849317b48fc42258006070c2e18e0303c600c46e382331bda20920d7c19d0d8a003c0d7822484632ddc5bc8b7f050e2e02112d4890f7a152c11282dd127108960e786730fca1eb416e8b1724922c620d7c1c30145067636280a3000626144d989af132622fc340829909e61a7418681c3136217b40ce870b035e29ec1a784230bb1073e2f785ed17c1028e051800b1882028c00590ab000626e461b82311441028e0518c4101461b14323800f000626e40f881cf0e3252b46128bb5144209b41128bfb0cee102c91b4225801e028c0fdc0031c060b6a0e7c0a300061b144dc81f10512191ca458b89186e30945108b1f17d21a740e7826d081248dc0f18d6e83e317c451040a38006028c3b8418584120e448bf415193fe17dc59840a3801e1ef40a886c50c8e152c0f88ec10006061405182dd1abd07c60a885f11a39061633987e50f5a0b748fc89f327322c620a8c00f0f7a000c0c2815103f5061600186470d8a25c42f889830d3a19cc3f287ed02a206140d7c68114f626a425189ae830b26344c390de82a31b140078e0302a2028e001835f1bb1003e36181af01ba06bc362822503e2003c051824901c62e240d28b8701de30f45fd8c2f163e0614605424981de15ac3098d9f17121a745fd8c2f184a2fa46058425091a2b2a051c1c3014508960d780dd035e1b140f882251f3e522a112c00f014606bc36281f10332089461e9123069e48f491580bf098907c60d780dd035e003c05181990d8a070c0f894ad03b326d461e41bd837a251c2758922837b13e42768c6a82bf184c0af8649150106be007800b03331a24001818b8ad6184c2ee95f322a106162af829914ed03f633f898881471b0c07e800f00061b140c280a31882000c0c58a2104da49ac85582db034a) (ReplayFast.packedGroup 6 0x5c007868d00a20a6c87e8e27268101460078017053629a400b800f1cce1b14013800d0d86003c00b90db0d1a0a6c02880a90182130446f8e2921fa108c1db8e27236a0fd45d98759000a0f34b6c805f0102031451980dd18f603c41bb40dd8e9220e41058866818b37247d883791f6d020642085e5107d0146013800f0d8a003436180170d1a436c14d811321fa5b6471383cc801b003c00b8107001900ae20c8da8801b1b0c00686c5001e009c86d868d0536000c0e1802b098243f42e4805080bf038491c81f880a346d400180c48057003caeb8026801b003c0068017000602040e3400d801e005c14d8a690d86003c14d868d004e003436290db098243f48da8759000a2c92006c0c10019005e007868d0536000c00b832729b24a7c16540178d86003c01390db00061a3414d8017086a169c392805101c1005e013801701821b1406e800f0d1a0a6c87e80030b86436c02f91b50cd61c9470a8117057a00ac8c484c71b2100ae00182c102c60274015807e822f13048a18d90822704f4a7f40dd801e009c86d81c30d1a0a6c0018ec519aa1d64b6d80e101b9043e87e81fc80bf003c01390db0d1a0a6c0018acf21fa017a082c1591371009e007868d0006009c19389a129b24e6c733929e8157000caee405d942e17ac61040278d86003c14d805d14d2009a040c29b086a496a013c05d001e1a3414d8081015600148da90fd1b22003c01390d5017e044a055c00f0d1a0a6c2b68e64810302ac04040f198f603c453d4081801e0a6c02e868d0006041404081c6820b0414002800f00ba0774013829b0d1a4c842c886711c460cfc71386c5012e042625e8b24820b0174007829b004e1a341658003043e46d40e39111150102062b290fd0af9017600780270006577400780270d1a0a6c001805d0102170c3eb8005247e43f48da81051b21020602e800f0536009c10f868d00061f5c0f0953f00e61b042b492052381017600780270d1a0a6c00182cf002e042c084805d0b8646d487e8d9080bb003c346829b004e0b3c00b8109021602fc165832d01d20ab400182a303860a2436282190102371c0cb8aec804f1b0c013800f00ba0a6c0878e352d11043ea6c94db064e1a3414d8003253e0b4ca1993090a362a0c12e85d727261464312402780ba009c0078107853629a202dc56b0c26531a013c00f05363cec001805b253e0174007868d053610ac362802703c21f5c8ea806b0d86094c00281070386014c2e1908321fa2702083c003038e003c02e829b0ad24c2a02dc6c3002e0174007868d05360ab400181070446070c16585c3065a3cec98586c50ade55941a591b521fa00c40878cdf28821ad46e38b2d00b5043e0188134820f0174007868d0536000c20b8f3a818b00c46c8405d802e017406240f383c201bc070405d801e005c14d8dd5001e1a3414d8ea5001e000c02e40f18cfe2fb2075c6132b79037614d80032ab6097c0f0405f8062171402f40278006009a044c0692a11016e0d993331e8a3d248b391290419009e2d4953e802f4354007c00f053a0024921819c8013003c004868b002e146c218829d004e43348da8a02804f0a7420691b50911005e007829d23b20024345800f053a022400b8433236a280cabe81390d6e0c0a00bc00f004e085400b4055896e486a013c0090d16003c14e800308663352004c00f053a002402a93e702661adc01340558012003c14e84351c52002436186c501ba002c0758003001e327c02d80f105b626e425e80550fee41f4a1040eb801e000c06e800b217e0b6a06ec00900b60372072c56b22a10376007829d000658f42b783010bc233a426d86130d75016e00481c300b60e8c05bc35d012d016e36180b70016070c02b800f053a00242688003193e0a2402d40cf874e055205dd59b05b502de0a180098012000c05b80cf01ba002c05d808881bb003c14e80030a76202412c86bb0ade4c6c07f40cf816e018a05dc0bb05b502de3618003001e00240e18c9f019e1b1401280b701b9033e001800f0012070c64f80cf016e041a067c0090112000c06080bb0d8a0b6c46f873301522d245648cb9254e26a205bc5670d12184c8a840098d86002202ac5c5108e12f46aa4045800658f2004c003001e0a748ec95f30012011434490fd236a4c6c2e48274808b0024001800f053a02248ec95f30412170c02282150d8a002c11989b91b8e015416d81171aaa095c806815d0bf602da02ac0bf019d0116004800f053a476402a80032c7a003a004c00903860112004c00901bb000c07340b782ba027c09d405f908e12f466440098d86003c14e80090d1243f400191d92be6039402f80ab838602aa04fc927267d017e0048003038e0116361804480ab0a741b840458006003c64f829d01ba0dc2004c6c30012022405f8055001e0a748ec82150016000c0e1804513c2017c4f185fb13bd01563618009001e0a7400182890112476402b95f300aa016e4dc891517d230dc6208b1f029e288202ac003017e016c935877105ba2c345898b4116320154587405b8006016a044d0cd001d01160058c37008a310202dc8bf135a26ac4d389b3135226dc78380558d364672022cc3d163e016c5f48c3d072a3062004c6c3001e000c14e91d9008a08540044045801e000c866829d23b2071c1b880030b8e0524022400f8112))))) (q (q (q (ReplayFast.packedGroup 6 0x5b69ec876902d9103e2b885c10d8e103a208c6972cae1fac6038783266e2fda207c003078253a42b885c10d861af434b83198fd61e0c18c418181ae047c0c082c8881b301ca068bf6880f53a40b082ee87830f042de838307ea1b24201c4bb1cb90fd6362963105ae3e7c76083f30006416cb1887512bb10fce2b885ed216d0f7e00187511f3e3b044da95db18750e0e001824507be0fcc25d8003085e112c74a834f0ea21cbc481838287e751bc1e443df800658c43a886c507930914a44905b2bb10f062b885c10d8e0f0435e905b0792000c90c83d915350f261e483de87cf0d6c9b583a507cd0f86217860306b64dac1d2927d27f50f7e82d86bd0d2e1fac3a083c10ae2170490c8c3f07be18e440443df81a20f64054872d17090f6e6de950a87b30ad41ad83a5079708d41e9432f865e3a7a1e4c5710d8617021e0c5710b82000c36386c3077b416ca4486bd0d2e1fac3d883b50be62faa1dad5d92492243a046cc2317f2023460443b38d7a3b3434b87eb0f6208c42779249183d08c63f587b10b0d082e766820a82f71af47668a8f0e7a2a32086c6bd1d9a1a5c33a87eb04c215c474b8231021a2ff40bd8bea821b1af4a6c821502190ebea138074875724642f6839715390e6e193939a872f244c6048f8117f10e36924890f125a57621c5cae32d0e1d5c16f40a38ae215dc2bc855d0bda028a1c3c5f317cd0e0e847837d8d36306a1bdc58f0bb50de600686c881fb0e9c8f880fd0d910dde355826116f10dd65f784e717e10dce55c83a70dd10abe09982ae86e31f94a308386869b0c3caec4347885a0d1a1a5c07307420ce475343478a3e54f219cc3a107e60f3219ac3ed28bd0cce2e089c085eb14b489c964e84c31a74184877681031fcc3d587f10daa1fac3ae8f8d0e69005e17a8c8880130c940068333158e12b4192800d0016098434086970fd61ec400b834b064a00341998ac704c21a0434b87eb05b200242798a7f0a9a0d1a00bc325001a0ccc56382610d021a5c3f987ab05b2002427987eb0102002c00b92dd13ce17d472a8d5d0d360d3c871842d13d5098600b8081064a0034199800b06720cd41a6826086b3592c86f4261801a0ce456394b500163c74168867f0d2e1fac3ca8261085a1b0c903880709f6439a19ccac709e623a219ac325001a4b744f985f52bb10206192800d00164f6c040868105b21a5c3f587b1066a0ce41a5c53b06962d1a19cc009064a00341998ac709de29fc19c854d100d0cd6192800d06662b1c04086810d2e1fac16c93db09de279c2fa92fc81030c9400693db0016020419a834d8a762d1c86f87eb0f620d2e93c83478d86201a19ac325001a0ccc56384ef25ba0cd2040c325001a0ccc56393db09de1d4419c88070bda020219cc6c306490cd64f985f501030d5404043338d8a0c9642880030ffd0c860b5964e84c32c4c13088e88633309c5fe8169248e3032186c4290fc5086e39884f304350bf617e84e709da254217ecd0509e62512013cad1004e2aea17bc3990b5d0bd66968757198d06566738b0c804f0d540134017802e0652169c69b13ad0116022829d23b10656af182f509f206541888c7305ed065651a81e905ea13e42f98813102a29d43408c73158e0b4c403819505ef0b3c5634195895a0c4c27c86970fe21fcc36a87ab0792444c6c995e70486065217ad40511a50bce0068c3085cf26c4173887482f719fc0bd42ef97b20b0c5ed42eb82ee552a16fc5d315290b5e346861303b60392131ca9d15222a4c1318a948013234c004891685a7000c9dd42d195220b6458842cf895a05862f98160832b065488a41619c020d4c0b042c58ce639d46c9865308410b0e1aa825284e710a413942c18132107215fc57107950af68618ee685731a841ed40118ade004215ac56f23f90ac633b8f00855719bc79842a986c239c2069c0d30b910a962f792d285331a6c8d8429189ea43c2143c5651d91018e03181ca84eb1a6c3c84273861a263a136c5e70dfd09ae27b878a84bf01cc384425d9a462fa212cc4290999095e1a79588800f08548f6966d1c86001a129c4a7154d09261af923c846713d42538351010108b6a5f8a9a83fb07f49114225a66e11149b082a51581083619e8cb68417169434b41fd964e07ce19681d72a4d078e5f38a1f0572305a030c061078217e4adb41e1a9f629ec4d08750835f1a3414f8327059a06bc57841dfa8de07020e7cc07181230146588bda838f26cc1718a98838329ec34c8c3e83631b0c90b41af853e15a4750419d8d1a0c9c7494197ab0a35ac50e4143a532050a0c4d4f11539020633980810fd61a5c32992da81031e0c040416da87a2a720b4c7651541057e361952282bb129c116415981b612e409041518d8e171a0a7c35f089503c621680f082930494b39811a828b41d43378fca8287030c961413b8676586a09ac69318964872070c0e1218612b4426411789e248da089c11302a1017e3f886d50fd61d7402f4107820e27b42fb8aa8822717c42f789f4820f17bc2f889e881e304dc53040e1895a4e1203cc7e100f103761b38c38818b0e9c0c48d9e81033c343bb405f8fb20f241c885f924110146006800313760034173887e804f129c9b04017801a000c428400f93520b74587400d801e0a6c0138017001a41d4346832721b63a4a006c027001a) (q (ReplayFast.packedGroup 6 0x1f436180170d2e1fac3d88783071a17cc0c0407d92320914aec816d230d011e8ca86bd002a095c76682e5011a0bdc02780470d86529490c8c07023a3082023c28125c6013c1d8813f1d9a07a411186c3043a084c05c84bd1fc239cc7fe807d048209c488e804685ef095c76680150ae208c625e83630116405a086d24917c61cf45fa408d85ca095c76686bd0d2e1fac3d8810d009e02342f683b3046248bc1a7927902f64864619417b874a4d02086c6bd080e0914086817a85cb0b9412b86c31d9a0c64a5242e584ae3b3435e86970fd61ec43c183ab0719095e12b83af05ca095c36483c1017a0e14a9882f6870b15bc177958906ef0cf407f42efab120cf426b82350de9095e17286c3017a034435e905b0d2e1fac3d8825701450b9682d82e5294a1fac3d882ef068f4cfc61f431b86fa3b043bb42ef85ca0f641de42e58d861b2482d86bd0d2e1fac3d882e505de087e1a386f70ab6087c03a804d2ca50bbe34689a107c20f7a172d489048a0ed2100d4e9124a08fc3c387a30f6a19fc99f8cf883ab003447a4015802a07542b886c70b910756100805103a908060ea829b21aa003400a82010d2602ac906831b03ba1c8c2198a031d2a56aa100c1d521aa02fc86d829b0152003410086910ada4814167d34d11ca3b3434b87eb0f0608fa131d2b9165e2ffa11fccd917f9075600a81b103a908062b880150b89075600a85710b9105fe78482e311a903962b8817f2bb1016612e93d50eae2b6200ac0590d8e15c42e08003002a0164b4584b908e9016600a800301ca43cc02c82df15c6131c1aa81d50b7a3aec2ae907121bd075600183550ae217048b981db081642d497f8c950bf21dac27d838906ca548ca398a8680b307dc02c40d3923243cc5fe83551872437c3f587f10f061efc21e84451e0a108c0548365029246949114059802a016406986c301ca4e0c11f800303ee080ca9380c907b60522013c5710e821e0c01382a71dde1d8a076c1db01b6564c3499527028a0dbcb0040e5802a000c94c815f0d9215c42e09631002a016494c800322e60b7c34980e507b203b2072d0ef0ea20f9202cc00300b20e2c02c80d30b7a039400b90f302c31a5c3f587830f6205840c0c08b0af215dc353865f0aba10f462741618be6029200bc67d002d039636180d38ae217040ed801501b6549ca1d80e52a9215c42e081db2b260054349814506de1be406940e583b6036ca9381db2b261a4c0a2836f0a364e44543405980b2005400190c305be5a1c0af80030ae217048b9952309e2000c167963127160d4c2f9840509e212b4ae885790caa1edc52c87ab25c9016600a8693000652240fb820300b24e0ca9392990ea2032487981491b7a542c36182452bb10166a4482df2d0e0b3c3a8839b2a45005600180592d160164a86801500060b7c10b8ae306aa03942de86bd1d761a5c2ae907081cb13bc00185710b8245cc34881db216a4bfc2fc87eb01ca1a5c446822c802b005400180592d15005602c84c52a1a000c2b8968705be1d5c36f84f115c613ec0b08c69002a1b0c2e0963127160b94131405980b206042b881b7082615c402c81811d0a53a40db81ab0d8a492c054804f0b821a440ed94a503aa1fac21b87b10e82000c100933f17724b8c54d81910e5a08445c241b7836e1b2411fc645177107560378ecf01ae02e416441b78d861a342e0963105ae03b61008bb925c64f84ab282210d8201ac841405983020ddc2de824500b23984a7480ed035352943f587b1011615e2076c6c500b1022e1aa835317b1016620784bd0ae20d8c1bb85bd0832416c12281810402080c02c94a50fd61ec42ba85790caa101c1a982ee80b3076c2bf81e904460ab4197838500761b3411f81d50e4244cc3768739229206dc0d4805901da0cb46074059847e022c02c8270881f0ddc2de905b048a060405e83c10d22076c2de85710ada562419d834f01a615e43da87f1294a10361978e7c878302f448543778ae2170436383c106ee53a435e840705de0d4c2084377878212f435e8407078215c42e0828100061af40c0820306ee0a7c10e95392415101e35586a70d42082a1bbd4e90d2e1fac33a82ef080e17cc39e8377151d0f060c085710b821b1c05e86c3045e0ebe82d86bd243230fa117c56f0c7208bc2ed439f9c8603920c0c0030cea06041cf85bd22e617b4b45800305be548c00190ef09e6141cb1882d70ea23bb4a2581772bd50e7e00181810ae2057c2e0418180060f0420786910b7a076c0c084170d8a108421b8337875e14e419b8f9f06464fc219bc003075e14e4210841d032201b419b829f073e3a321d7d4e9294a1fac3c18675075e10349f981c0881b4bf49ec43af8bce103219bd4e9294a1fac3c186750ea20cdc7769525075e14e43bb8bfd0bce5034603443781ca185c30a841c884353a4a5287eb0f0619d40378ecf01ae1d4416480f90c520df429c87770bda0e5c013441d832201d4702804d22f5105e00194e927ba0bbc0b6840683030f0400194e9081e12f42de83c9082e10742b885bd03b61a44001820301920f7c2b6814903024fc475f8dbd28be474cb0380d306760f5220ec40f00060f042de83c903b61a4407286150c2e12f410180c9029206041d2945f23a60f4220bc40f2c62000c1e085bd07920b5ca7483de87932464a7483c905de) (ReplayFast.packedGroup 6 0x34aa010c0bd01a2034c1e080bd002a15c4ac4842f069e430419e83411bce008434686c321fa20f420c829f008e170405187b10fa6009c06a84d7046a31042f090511f7a30f206ad531041a147c03a4027865a075c06a8026808f1a340ed840d0b6d008606980bd2b120d0419e834f0782430c00a80210d920a04072804723e2043407f80e0821b0e04a5c85712b120d3c001867505de07ec22387b517aa2002023d543008e471a072d589069e00542b8822f03f6111c3db876f01c903860708d3681cb0d3c69b8d5119fe417c6494021804216f436440e198162fa461e82051831035e68a8c8719e2101436c40d582220b22069c00322ad02e669b84f11925029633a912a813312cc070409184360b8c46b408f8cea0dc2045c5f5069901fe328805ba15e0dd200ac0150ae2018a02cc3fb086231dc28d90b906864962022c42d1d2a3e7a017c2d70d9100b62de95ce802f06ac05e8deb1751005600a8051002d005600a86c7002e00bc0328015008a000c02c90db005a016a032c00d2699016e0ea87a324322fdc1fe835519ea06844b34059856a0e9411a821307a202442a8855701ae183a022c01721aa00bc86d802d002a02a4006804504021b1c7338058808b00543638017005e436c016800d0ae2016473380450a72106ca7480e52bb60e1a02cc00d0ae221140ea86970fd61ec405186ef06b20d4c63c402d802a005c2958050802b005c0288017002a08dc86a80bf21b602a4006802f005a0b3c1d1864b0d91005600b90d5017e436c054800d002a00bc01682cf086a3e7c1d186c9056654ec26e404787fe1932017c29b20ea02aa016c017001a435405f8bfd184e1d5c5f5401d8e0e00bc04c83d4802f007400b968a803b007400b82e1002a3b4c00b82df095a3aec2ae90df0fd61ec402380171d760b7c25690df0fd61ec489896870cfa48641ec822c803b005cb45801705c2005416f801d005a057c8b985ed098a102c82084190d921c14116855f0aea468472e87b70cae2b8c3c4893c805b005c00e8ebb0aba437c3f587b1005a011e57183550aed00b675d801d21be1fac3d8855d2602085cb43401d895a0b7a00bc017008e036c00e84b906de273a00ec01d036200749ea8015002e011c256806515b213bc52293cd00b215c4a77805b0a761c6403f81dd005901fe9ea84ad00ca2b642778a45279a15c403f856b00b6589c23284691b720aec429407f80ca2b649ea84ef01b615c438e89a10ea2500c9e6805b000a03240904065a7aa480427d86df1e3a0972023c01d00320074aa5867f00ca126c023840315b20d5412986a72ba1011e24d867f008d019600e954b0cfe4f5424b8047003a4f54aa58017242e09b471093cc808f097412280a4803b005c00a81db16c6005400b81db003a1a44ae786c30d8e416ca5287eb0f620d1a00ec01703b60054b06801703b60054023801d0ada56941a1833b26810076122801d008e3984a7486c50351011e00e801703b61a44032804700fe1b14210839f066d01fe20180658706105a00ec0170d22076c0f480e9002a088c00e813f20b601940278e85097a062c01486c9081a14a2032c01d20b6005c00a85710462008634881db085e02f415e8d0721f9007600e801707ea1b2200ec01707060f2200bc017003a005c36380170042036c25c812300ca430c0d586c507de54b428b807503ae20cca93959306ca0d0c19d918d24c2178c9a083f3187219f4235815d02c1019600b8021028612e406d80c9023e10cc2a7942a8043005c363801700423984a7486c500fd009e0eb8279040d0086010802729d2019403fd4a50fd61ec43c186bd17fa0ff41aa8c090af21a9ca0640658d8a005a023c415009a09fc8bd40278806005a010c021048a1af4a74808b2ba1008612286bd002e12ec217844b069e0cf41a085790f6a1ec43f887d30d8a1a5c24d802101fe073a010c6750ea21cbc481837d1001005e8ca8021008e009c140801725c601940eb825b2a4d0196349807f078e01945dc407f85024b8c110936b0c7e2ee200bc0470042430c01390f30d86005c0b04027808e0084013807d8d92036c349871b03e600b414f888a805b1c4c59381811b3a00b49a04027808e008486190f3048a005401380170d2e1fac3d8810c804f43cc20c857106c6036c22a80e9055a07cc04590171e164044013807d20364954593802900fd01f60bc83dd0a120352013c40b080a2f9a010d195008e1a4c00a807d0172009c14086c300424e0c1e381cd03ae019432685f9187219f412790de80431d44023929900fa02e40138919136a0084047860d26d5008654d8b8512222fdc14b83550041023e02380db253201f401386c3017203249b585f9011e046c01480050732549c8de818f06ca30e433e90df288a207a047c04701b6542c90695272a821bdc0e68005074a034c0da82f50302023a069c06901a5009e364804700fa1c6c4d08751017215c400a92991232036caed95d9023a009c064816d030207f401480052a4e0cbcac9832d07be0c8403a41fd82363afca2f833283030cec19f922282db036c27d852324aa118c0fe80290236064ca2f853f075232cc56d8950804f1e9c3d480270fda49b208ec047253201f405c871b1342036c4e780c907be0d1415a96132856084c0148b268173011c046d29921e501f6023929921e6))) (q (ReplayFast.packedGroup 6 0x17e4541920909aa06320ced2af0c62196c32987d0831b2a0c90483f70319063e0c585f92aaa06020c5c40b255e18c432d869d0ca61f545d587b3282506062058c0b0db230620bcc007185d05b62dd8eb482c318b4364415f885a0d8415e415d8ace367a0a6d2bb29a1048e0038c30824310d4aab957909b904360068c44800f001c006810c81f7188407d411f8d22556a07dc7fd1fcd03ce72094b6813f02cc4e540398c260532003c571000e0722016d2a50cbe38f200dc01b0fae556a00dc2cd01e60b2a00ac0390831001e00a8bbd002a489400a8003005a4ffca73811d1712001c61e80fb002a000c00d811d1712310461b85fb2a465364104809e800f0a7c8f2813b064615bc003827f0a6904761848a9e818711cc66940af9a6213c464640ad9a5613c4643402d805a1b14090402d802a006c01680c3023a048c5fd80f1023e02b4a018c3c815b0054001801b17f630dc2ae857102761b0c12680af0d36197460c8e7f0e3202b418e96868247006c0ce8120823b048400a801b01861b0c08e40c38246030a0a1c4290531040e1a98d8f2261030e00a8003003600b40a180c302ba1a4c00a8003003631042f68c250cea15c42e0840b2a460c9c0af8777255e48dc3d385f90a8221f454181032405057e6208c2508161a6c34c8d89183230f438c841882bb309427984e721de306473f86c88187030c0a1c015003631040168c250ae22ca42e084c50816410472e8418823b310407884a9023900b601681238d860482016c02d01f758c4364402d805a030e00a8c41184a030c00d8003002a21f454f84af0bda19d45c4869d289603ec04741218036047e00195228187006c00180150d92309427884e72d0e194460c402d8036000c08f80c3024600b400a81a50006006c61e85e70d8603c433a87e50f5a1e1457c812111521c0444841238036030c26285bd085e1a440ed844b2ab60cec8dd412197f64adc60540c38006006c061811fac62548a061c01b002a310459480c301e204765fd8b890d3a035a078c28317f5030e001801b002a31042628b290bda1a440ed8675085e112c22680c301e239742b6841901a20cec6c39141255d03c672e93572d0e52e420c80d1206e54dc1dc8e688037006c362810c81cb03944f7830b1515039618783091419035e2f689588037035c00d40d3809e06dc030902e805b1a440ed802c8107020c69440a7a5f20d2c6e190a280432e2409d8c3c8037006c010801506aa2fea030c343063d006e010801500c231045fd8c250006539c11181e90d52208c00d40618042005405380e501e230942f684ef01a6128403040f1802a2fea072c0a7004200545fd8c250bda008433a84ef01a620043f287b50f0a48b42458475108d034e32d865d06d224f2053c0151881020e3dc83e880371aac2058c9525fe42d4250876b0f4e1f4caf3838f0a8618dc00d808302e25322051c5c12021018633a88010fca1ed43c280a3173e0182051d22d199d01869168cc4804f1a341cd402180421b1c010840300421b1400a802101a6009c41e84bb000619d42b88e610b824ffc051842f014e112c1a78341067a039407881bd0702200c3bb964722461df43e98c871a9e01846a540f183ae12ec225872f18d23dcc14f850f21fa01d4163812281cb12ec00182070052386c16480e5037a0e0484740e58e5e31a42878e9a814f099c41e8675085e112c1a7833d014e06f41c09647190e58e46a740a78e5e31a47b9850f1c09028e25d92e108a606f41c08e2e804f20f425d80030ada39849ff8121004e2f5c21781bd1c5e112a017c33d014d009e2168e950e5d008606b80d3014600bc01380e50152008400180150ae21b249ff80e3043e52b408e40e5a53203862b780d5885e0f9a013c02f0146034c0108015004e03843618003002a4ffc15f8ab10152522c06a40e180064ffc3619299085e038414f8285037503866f9811f01c9009e2b880150042034c01780271e5a1064001867527fe522c2e080d1187a3624891880106a61b54643823d1921034682889d31a69009e2b79299000619d4070813b27fe522c41e8df3004e03445da884e81c3038414f91e51b6a2022070c0030ea237cc41e80e4805f028c06981db01c200bc14085bd2b623972017c0150042038402294ad00064ffc01781d881c3034c051856d03b61a4407082810b7a10bc2d995b12215038601080152916028c2b6812100064ffc07081db0cea20f401781a510021ed4078815d028603420aec32f026e1a44216872f2c5a4ddc085834305921afc2db41218d220a7c75240f1802a522c41e867500064ffc55888010f6a076c21780f11aae342c06840f18e5e03c4085806f0c520b22051c0a301af1b0c08640d198be31d44918b9318d613f413940a381a20084001801527fe19d4a45883d0242028c61e9123069e0d4c91580d682870d4c2bc4121821a005441e80212916000c9ff80d30cea0b5c051813b024248ac0138bb5109e035a09dc29f064e4792090c34f021a0b5c0108003002a37cc5da93ff0cea52b4b238c3681cb19d4013948b070219d43fd8793109e039208fc5f319250476a7e80d482231a341f0410d802a3112072cc5f18ea2e4c49195ad18d503861b78e1681af317c6488c7518d6414436c40d58cea20043da9249011e2baa051c42b096e04ec02a402781ae) (q (ReplayFast.packedGroup 6 0x4f74a7494a50fd61e0c0958107035a0e5a095d3dd25ba19cc3bb8bfd02d20ae2090c4bb085e053a02dc0f7011a01740138e7b0d7a100ca7486c5294a1fac3c18a2311e6016c2f8839715ed016e96e81c114f6016c1be40f7800e24a401340dd89d248da06ac0bd06c25862062c5690189032e9a9827702c5031694c80db097203240ac89cf0676080c2be40b9a53212e405c96132bc206ac06440b984063282056c567074e03dc1bd825f27560862046d68b004d01fe1a1960902550176912802680b7159c06240598d3613f4152403b8ace0e9c0a3402f93c617c44bd4027805e4f54017802718461b0c003802f00b630740138c2305be04c401d807f2532246487980591a5a500433e805d038101662b3959d02b900ee013805b005e308c0038c1d0262500482d812100b200ec25e891900ba02b202cc05b005e300482d94a50fd61e0c0038c1d004e308c09085bf262a04c48d4834f007612f448c902f06ce4cdc657403b800e00bc60e802700b2308a017c05b004e037401786c3031100be06e86c302be037402d84ad004e45cc793802f00fe204401d8eed029a02e45fc808d07c502e60a6917301b6430c24082fd03c2023633e8c34807720440f982190ace45fcade834306924bcc2bd922303ee1a549c89526805f037401d94d701ba1a3401d8327053e0b34065802700b658c42568c090cfe1a5c3f4878d0fda057c2e58567005e19c45fc8d5b08c213ec1b39313150500ee02d8027181219fc793917302be00ec776814d07c605dc5fc80d5011a27e417e403b80b612b40138c090cfe1a5c3f587830fda45cc0af80dd05ae159c6d3802f097a2fe42778253165e0d3c05491a90406051c01d8335029100be7938673005e02e40f1415f800e009c61686c301bb53bc06e805b095a048c364813102c230e451195230cfa057c14f8acf2532159c48c81df0bd630fa0b0c5bf1da5057e09186c902ba04c402d84ad02be52240cb81de82bf16fc650415d8b7e556206ec0dd29dd04d64d882e3152d0376364805b095a048c09085bf0262211498a92dd026a12f448c8d8d205e29ec06e85671942015c8d496651ce640f41dd8bea81bb037460385eb142504d63648059024504ae19d83cc82431a449f285b91dc2071207cc419204900be346856705ae3a846d3829f005e1a52053c5f7052102362168e5d06c2131415e833080b731143618027188101662df884a8057159c01585bb1d0500ae0e980b8804f01649ea802700b2029c01582df2532016c38d8f508057029c01386a10d4e1aac02c862d000e0b7c60e8161011a12f448c805b1cfe03e42dd94f703b6187c30e832f00ea3284014802a81f31af41058c1f20b61af434b87e90f1a1fc43df8007183a416c6008bf106ce0fa486b8461184213ec065856701ee481c9d980f8811b05840038059014e307416f802701aa2b0c04640d593f25222046c15f011902be1d18120811b02bc72e83610172122c34b842f0fe229f43df893710760fa4681402780b24f5402c80a705be009ca008007183a285c03f85f1183e19f4613881116fe1a740468a7a804f500482d8a17180217c433f8a7b0d2e196c34e8c270fe22dfc3df9631004e307c0e683670b1502e62b380d4815f19fc33e8cdc815b21146718d2d14f60d9c34c8d831b4e34ca053c059184901fe2dd8ed280b3071405384e709de13c405680b900c602bc095807f00b104ae095948913f25a1a095c1d30ca243e2057cbfd025602bca44412b83a6548a05cc0ad09e213bc0e580b929125a1c4fc84070cfe311a05cc0b9039602b425684f309ce04ac73d8919095a13bc353840b0c5a1af434b87eb0fe21f0c36a86310bf2016c73f815d096104ae1b0842f14fa025c6508391074a0e8c2dd894315d2250205cc1cb015a12b427884ef294a1fac5f586a70d461aac5fe8361085e29f4198831a815b13c405680b9026a19440b040b9ab02522c057d0c32d0d02b605c868d02f205b427784f1017205e4095818b031a02b4057808318bd06360af81348317327466580831989057e1b0842d14fa06bc7cf412b89ce13cc278812a826b139c60c412b922a03c460c837317d102e627980b90255030e348816c8173548c06180b92962057c4b7412b800e3522053c12b02c20634053862d0be205340d6818b1a49029e316814d0be20b5c35e8a1b095a1a5c3f887bf0eda18b42f8844f081606b450980a7026a009c2fc81cd048d029e2f884ad081618b40d68a13174e413c50a834f014e024a0c6c1610d1a12b4339840b00c6063432986590cfa063c75d8fbf0d7a1ab49579081102207cc3a985f909f62e0c10c86c12b7a0c54b0f82f0831f58c4a7b8e1d2c510636256840b21ce1a5c27d87f10daa18c42fc8a831c3a29ec77695550a9504ae0b0868d02f205b40f8812a831720441db41358ace48246cf839129c62852095c12b153d037e34d869d171a2b4c5458567053e037a095cc370cf2102c0bc94e7031604ac14f8327004e07340ce85f90bf62a0c61e8567026904ae33c94e7081604ac0d2818f255d04ae33c94e70816288409581f5255d04ae15685f90bfe17f4ade82092aaa19e45da86ad246e1d4c1378b891042208c60c941f232604ac87f418ba9ce0634a6b818b031f17ec61e418d881605e434694e70ace063c14f8327004e0b3433881cd033a) (ReplayFast.packedGroup 6 0x5c01081c300c201f4028835d00ca02a4006829b0006211c34b87eb0f0602340618ecf015e239411f408d8c8e0edc7cf8bd111ca04041318bf70bd6284203ec10d002d018600180bf0eb60aa40a884c4809b522c51081b317d217dc52a402794f61a745c5402380ca29ea010d0d5002d007600b800d0245001e001800705ce30ba00bc0170d8a018200cc4f505d1005e013801d03ca008400b80270032008c05880db050e15f400e90c30d264f5406986c9028a0d7427d851b04ba2b8403e4021804e006401180170162036c143857d003a430c4bf835d0cde0cec92c84fb04ba079486180d327aa1b24570871b00f9006600b80b101b600748618693004e008c04885650b7202349ea80d30196128420586c9028a13ec28d836f00fa51f4213912c802f009c04a8565002e15f401186910162007476a800506ba00846d48019083100864fc84bc802f008c9ea80950162009c00e85b9011a005c12e84190042034c25e8da0804302f4ac44017804e005c04a80230b7202349ea80cb08160134010801d009e4d041c894e30ff201f204ac027003a008c04894f306ba02e4010931506ce07949ea825d080a10648144091804e007401181e50b8d02362bd8026803b007436180608043552c605401d8162008c00e80db00424a6406480948043007401380b1004612dc9ea80cb0816008412e84190bde01844088751019202445fd8915011a0a42048c23315b1011627d82a48043008c00e80b127aa032c20584b70916036c01380910d2201840a2907509f611a428d835d27f601f41c882b704a225b200ec027012202c40118021008a4f54030801d04ba10640518da101a72b645fd40a38192028a03ed3c7183100762b2835d0afa01f419780c9003a05246de8ebf23a6517c1e78343045101f60ee859d000a08a4064809501a60522030c02329dd011625e8021804e0244011842f27aa032c205802104921d6c022825d083217bc0268d871b0a3a543a882eb030101369ea905b092a302a010c023004e02c400b842f01964f54048856509160d7c2be86c924b63a543a8804d04ba106427885ef00420cbc09b80610ce6552c02c8177278e37cc77640619816018427d84fd26ee3062030c0cb08161f6c06a869d1ae207ac4d240218196037c27d80d50d3a194c34c90e70041013600b8027085e02442b2802301621b2474a875124b60d7c2be848b27aa032c205845107b201f47cf810b279a01145d985e501aa13ec06f832f05920cb403a804d07a601841c88a810bf24abc327854481bf1a442cb82bb0d810356205908100bb19cc02e40d39d7e05ca05cc1c7186d02460588027004602e4069869301b625fc775866f053e03243a893d50b8e366c04880cb0afa0254205835d0916097420c833b0bde488c27d8d892101034e011802701724f542e38847097a4c54065840b01a641ec82040d38fba36441ae84188197062462040c588164caa061d29f0fae0c0205cc5c7109502c601182e081471a4419d80950af65b44997409182fe03ba03ec36d1b59011604894ac804f008c0038135185d008e00b81bf000e525400b81bf008a005c0df8023004e02e406d80b1000e106403e90c306c630b45f08bf303fe17bc1a882330146524c7d7407d804602e40588007004e30b47358be10bde08cc94c8bf28047009c05c801700fa009c05c8f1d0162001c011894b17e62434618871b01da304461484270cfa4a9c0598a96817302c400390048163005c0df8178811b1a7406f80b11acd017633c8a9e804f009c0df8016804f001ca4a8026808704749fb8a8a804f005c0df80071252009c02180070832211c0d384bd00ba19fc34b87eb0f063a645f9405d86c6336c64b8da118b5011e27e932a804f001c6168043002e009c02e8419017a0f040038c1d03fe0234618856d1bce011a056c69b1b5d01760038043290e10646168c03183a07fc24a8c31011a58c416b8faf177e3cb402e408d98061704614836720520d0c92991f1208a13f460840438086011600389288087005c0138043009e01840db8e85097a011434881db0ada16ca022c0071806307424a80d306ce30a2021c007183a300c24a8c2d0816010c4a584bd008a30c4b1882d71f5e2efc872805da74a30ba022c4950b8230a482083672c1240ba021c007183a300c2058043008a01746174043800e30c460e840b002e009c60181110086087c02ecba71821010e6938ceb1a76020c6a04027802e06fc0039052802f071401386c7004e005c04680db0972253c02e80ad035657841f788a3058210cca9680430196586a056c027011a005c06281ca80bb009c00b808d0172018a00bc0270d8a017490b80270d8e02b400b805b835a3b8a00bc0270d8a03dc02e80ad004e023402d801729d2035406186bd17fa0494a3f8e1d1dda3d5c53d41258ace1b441d6837a81ab53a4a5287eb0f0619cc1be83fb0eee3eec112835117d502b601386c501ee39ec02d80d5024a02b40a6412581aa0174013808d01ee016c00b94e9294a1fac3c18bfd0d4e06ac0a6948f087a10fc1a780a92352080c09283a50aa20f3206ac0f71cf6023402d805d004e005c5fe94e901aa524405694a50fe21efc61c8c43181a0fa461f40d58d7a0354056932d0381035635e837d265a29ea00bc0d5002d016e07b808d00ba009c02d81210d8a)))) (q (q (ReplayFast.packedGroup 6 0x28c38c810526c21e1c3c487b50fe61a5c32a86c3272e0302000c10b00020324006800700a2002401b80ab2186028c01d8497024613c4045403b800e0024028800d0192000401b80ab2186002c16c822306e6416408284e7011500de27784a301150006064800d00c2001c049805100fa002c00481e90d860304081812d0d12184c2b581170f02472c08283910d36139c01d80a3218602ac04892ff08160d5409e80d7192a1dac562838f04d209bc185850109fe00dc0008b58822f001c004805102461d5c20480ab017a430c0518ba7020a48ac75095130541040e006800700120144064811702461d5c05590c30206028a08bc0070012032400682230272045c0554139800e002c028800d2186028c1b3837308be041208bc00d0d86030406484a306b1037636180c081b30e941e640c9801a037a030c13f00c102fe2b0919b1a5100a601480c900a202fc09240c98372014202ac0a7022e2b9200ac04f002a3672014c00700520154050c00d01b9015601e8055096e014202ac42b00aa47cc85c405580520854215844b23b219b41bb4029800e002c014803da1860142014c00d00a2056425b8da5005200f413f806e807b12dc2158055096e1a2c215803c8053014425b81591b4a1a2c215802900aa00f62418525007a2c9a02ac68b01b200f4593807506d611fa01ec329042204e2014c051007a05640a884b71cba1b14006805503921b0c0148419014101562b4835f2a1e032402a415180a212dc345800d085606e42259097252d00f60a88051096e39740fd800d27fe3694a7e86c5291600f40068a850d8a10ac361844b01a20d3c97880ca82b3014400384b70d16003421595f708950546006814f837e01ba09cc1390609053600480a682931a6c11d412b800604aa0a2c56d002d04f620585ed25fe4bea09bc4eb1ed9008e0b78022807719fc01d4135800e0652098c00705a103d627580f4825b001c7b2412b800e49aa092c0070ffd048e00395e2823f001c871411d800e53b208bc00727a5044627491ae8217001c1924027800e009a082c0071bc9040618589b481ff1a6415840fb8866121207bc5ef222503d62f48aa281e717bc07740f187224ba2077c409022d03b62b083d681cf001c00540df800e2b1a064c29d0cde03241af844b096e16d206ec2a11049036e0b5880881ab10646b1408189e20202069c36719ed032e00390988187380c028409381d20142034c007164101460348050806300c404940c1800e201a05dc6c50041008e043819a80433d4436183790046008416c80f08047001c011408d85164744a94400f800e4f6c001800e80470dfc5874021951e13bc54a401d83ca023497181bf0042008c5dc8457003a15a41ae934102ea0d0c2db80e6811b007405d8e4b0182013c1ae87f926824c6c17f80c2803b079400e80bb1c96030402787f9011a030e609813c811b02ec7258ca1037e079400e86690cce04bc04686c91c52171a00ec6690176392c02792e3037e008c5dc87f92882007409e40c186ba05ea05dc0bb06ba367205dc0c1035632841ae934107da191405d40c183865a2c0f29519194202eea2f8e4e8173001c5a3800d1aa102c627e84e710064b443cd8193194d02be33c826080d3000c03440ab800e4f6a053c0070c45028e00382d1181502660798e4111c502562dd92f2806b16ec01a409181322b72046c21103222ee2044c0070d861ffa03ec007146901ce0e1806f800e4292034c0070175019606080bd00a10186003800880a3001c962404d800e2d1a01dc4970d4900ce2f686ea80630abc1d39341007500be905866d01fd009e16d80032589008e0378069051d0086039915e803b0954180401b8112420a00bc3ff22ed001e003801b0346005a003c017000e3b1400d40078036005c0558007002d006e00d801d002e0a6c01093e5067e496a010c017001a006c00b829b003a496c90a801700361a4400e8021004602fc14d925b21b602a400181c30512159415592051c4e009ca1b810b228600bc339806529d21a5c0f7827d0fda2794464897d05a6232a017c289025a20b424781ef005e0182013c29b017e436c05481c30b2e482484e864700620194a748539029a009a018c64724ea20b4855848f01e9008e00d801d0aca005c14d80232426496a011c0170536006c010811f0b3a165c026801d000600c40e1925b084610bc2bd9689086a389c8e58023213a2b5cab781f900a222ea011d2750926000c01880a903860534114840100461aac35180511882041460c80dd17f5008e019806500464a9c5ae4033806601f2026c01700360a6c01084c32bae375200dc01b002e013486d80508037005c001804d21b60a6c00d868d000e04c400b804d21b6575c24980170006013486d80070386575c08282890986171c7f0407d870203d2030c3811bea272a026c017003a070c030802101520034026807d108a4f74a74808d17fa0ae434b87eb0f062cbc3638beb1426241c6008b3b014d023600194e927ba003442285c70d2e02443f5834f0f0646a4515808d05725272046d3dd011a008c5978b3a81231a5c3f58783088a2ff2046d3dd163a026c011404d802e0074030802106be013405f8050809b000c00681c3009a1b1c2e38289020a46a407d404d817e015c054800d0099018600e8017000632842e386c7003a) (q (ReplayFast.packedGroup 6 0x660738019008e001c00dc0990d8a003400d80df0156013425190df0fd61e0c050803081330264ade85f90d8a1b0c00d800d01be02ac060804d094619f422c82b501950266362801b01322d2442386970fd61e0c018c6c30d8a008400680df01560304051840b154a427c5d380cb069e00c408f4099801a006c36182150d8a02641d283ad0135026641282ff001a006c361821500321b1495580b70135006e007801b01ce184c90480eb00e3001c025c3432cbd011e0068007029900ee0258af502c5006602380070016026436280010d86006401d800d039601c4008835d28be0362038c56702c6012c038841f06ba0362023c0070d8a000436180190076002c006801b033e011c2bd833b2c4e026a023c0070016006c36286c3001a000400c803b008e067c8d485bb013743cc33980ab023e048c0268351084e437c01087eb0fda1e0c21e8bf11f76026c0a840a5956a014204cc019025e001c005800f01324dac0b580858096021204cc007001600640998127008e1b14007800d003643cc04c815d014a0bfc8bf83910156047c6848122814b1b0c003800b0d8a003c41291b50211026687e82ff0519021615a805f85fe043a01dc00b001a2adc053403780be087413f803700be087413f803a80bf012401b803b825e036a00cc00d0d8a0004053800f000e00ec00c4047801a01f201dc00b0ace003415092048033003400c801b037e01f200cc6c50d86001c005800d01be02ac08f80c10a96109c251800d1c3a00641db80ca80371b140008084801f1b1400d800f001a006c00080a7001a1a240b0801b0106011c01d868d01322a540058a8d06a2017a04cc03b0036003434481610106011c3f5878300421a2c04c843f268602cc0068689008e1a3416c81231036020458a4099884a04c2042c00d014d00ee01d8083801a0372023d0df009900ee064868d0036002c067800d0d1604c4072840b174d006e0b08021001a366c344868b0cce01bc0b4801b0076033c0238a010106021405285e50d16302c34480b9052a10949478099037e30ba052c0b9004234c467b80c509f60e8c26e408581062804023801b0076033c0b48c3d0d321a2405c868b0cf6003405284250145020e500801b0076033c34480b90d162fc40418c9c807700ec023c68d163d00ee61286c30d16069c01d86890172011c66780850107020c6654085808e3154667840902c21a2434584bd0496369c07c4047803601bc02381bf0131011e01d8047010a02fc0b08021084a05a414a868901721a34345867b01a6384419d84bd0832034481290950b063e82069c1610d1612f420c80d11b0d02fe04281610076011c2128169052a1a24345867b0172008425e841901a20cec8128d87228e034a042c1610076011c212806f0d1606fc0428021254a12f46be4047807610940b48295003601bc34480b9004200346cd868b069e06fc042809906a24a3c646815d1b4e042201dc169003601bc0b08021001a366c3458c9d18be0d443458c5f0d1202e401d8cf70d3217a43618cfb0bf610241078ceb008e2eac77c88d11275011e07f81bf148d00ee345803b0d8633ea01dc68b18be199c01d843d1016197449d8ef917560c241528ed125d100ee3458c5f0f0e1dec3ec839102a9006e00d868b02d21a2405c8161001a366c346867b008e1b0c01d4047a9fa21c4010804719c22d7c6988367052a2f72023d4fd10e2011c5a68cf7052a02fa023c40b0106332c0238d1a8077354c69a8b7119f6347c2b0829504e9006e34480b902c21a2c00d816d097a369c3618cfb1a3e34d41b3866509fa00ec1c880d7205905b600d868b02d21a2405c800d1b361a340b78d3516e233ec6a2816d1a3d05be0b7868b10e205a434480b902c20084346867b0cca1824add84bd0bb6418c1c8834302f20d9c0bb8d831f3a40c45af81731a4d05e65a68cd719d60a5434d912682ef0d9c01d90bb1b063e746878b5502e716041aa82951c2105be0b48689017200346cd868d0d162fc464e8b43195232f40b6c29502dd006e34581690d1202e40b0800d1b361a340b68bf1193a2d0c6548295003632f40b7c55d04e9006e5f88c9d195213f431684bd0496369c205902d003640920b6c68b001a05b405140a5852a17b4052416d8042058434480b9184a306427e80c482d3003454f41618d16211a0afcd711b1616146c0407180e20c820aec2032351056636280de82a31a6c8d3413d80d226a400180aa804705bc12080230e2e0182033c00d01550186030806682730184379411b80c243b2081c0612229009e08d802680d301a416e8103153e01a416e810c822f00340854069822e003403441178206001c53a410383d201bc16a800705c62dd207ec00d18350396006810481af1ae42ed4099801a039477c8098813f027c4c0406f801a01ba048c3f12b4d022e1d083390bb50186411800700c2207440a82dd0006203a030c823000e0b6440e403b89fa4184214868306ce1254a664037842a0c1419580da805f0854373802f030e177a000c10b001a01f40f480df000e002c0048051000200dc05590c301461b0c060840b00762e9c278810501fa048a01dc4ad0cfe1a5c3f987ab0fe21b540038009027e014407485ed21ce102c28286370c62150c1219149010e467c39d4037895a0034003800b09de1d5c1aa82c30246) (ReplayFast.packedGroup 6 0x13c358801505f6043a00ac005018a002435886b70d8a013c194800d1c9605948c08015002e546408a95d501f5005e01e804f02ca005c72540158012392c062800506560ca400a80cd00e9005e55a80c6802b0024725804f02ca001406286b70d8a01cc00080372a3202f40bf839d07a6211c1a794390279002600c8009002a43140284015803200f4062812b00e6000401b855f001a035c33a8133002a000a004c019007a04ac00480c5000a00dc00680d700e60004018855f001a19d400b81548063031419480a480330314002812b00120cac1948073006e00343618019026605540244009818a003406b801f018a00dc00686c300e6002400c813302fd006600080cb072a03bc07c813d06ae06643ec4009818a01cc00080370abe003406b8675007a002400bc0a3002b039407383950852034c07c82950d0e13f414c4005800a0844062801700321a2c0188015019a2c9a018c04f00be392a00cc019018a1b141088031002a02340c1806d26bd005600a8bb880630314362804f1c960bfc26c810f001e009e1ad8a7c802b1b1410886c3013a009c097960f002a1b041ad800e804f1b0c18186690d825b64aa84019842204cc72580cd011a05fa00bc005042200dc062800d01ae01cc00080170032009c0188133060619bc026815502ae012603a8049014a058a018c6c300621b04344816f017100c600084fb003e157c33a80e501a6039c0018295072a1a1c0a140278d8600f436291d509f60494073813d06ae044200cc005041201cc00080370abe179c062800d01ae17443e4879b004e475427d80190249009e0398001006e179c2af8005041217443e286990b96031400680d701a6039c0018e0b0d8a109407c80310279006606980e70b9e04dc0bd401780e6000401b85e70abe001410485f90ba21f243be80c5001a035c36186c50d66005c181866f009a03e407780d301ce10242e780f500060d5c01e813c802f03143628073000200dc2f3855f0ba21f243cd8127026603e4073914f281205ea002c073000200dc2af80c50cea0c141808127025e04cc1498669002e4b8c11c80491bc2056c00286c10bf239f405c8019069e562408f4019a76e1ebc3e080ed01cd001636280e50d8613ec359800504ca01d45938145017200640b680ea800b00140134017a126031436186c504ce0c04336866905260c14099812f00e6000401b855f0bce003433a81390302381413f80170d8239f41fc8175017254a40b980e6802f049c361800d09f602441fb8017164e54a405c80e502e600640754181801a072201bc0c5010200dc037417f82a201320bdc13d02f300f40014177894209ea088c39501de04f4088879901f21dec3ec417382e603b43e187d301de18d407c41738bf603020b6c4fb164e05b40b7c5fb01dd05b62b08259000503761ca8080813f027c06e416b80c21132072c4e709d60392026c4df009905a6271804c82c31394026415f874e01320aec3a30099055e290804c82ab147c0264133826601320a8c43500990536218804c81631a6c05840ad89ce02b2019c6750065040e034810280731a2401c413984f201ba09ac0b3054602aa098c311025b4fd40694117822e04ae36280c4816f0a5c14a80b6824b146c02640278e56009a091c099011100c60408353040a01342168133006100269ce804c8003000400440278002009a04fc001013d02e600080b88087000402141218002069a068c00101a1047e00085aa822f0004a464113800259ea086c00129cd042e000940e821300049ff40e38002038a083c0011c810416000882081ff000467d40fd80022e2207cc001184903be0008c4081d7000462f40e780022fa2072c00118e9037600088c681b700044a940d780022a7a069c001163d033e0008a20818b000462240bf8002324a05bc0011611029e0008b708143000448a409b800226e204ac001132102060008c3c80c310b40264023810e008a02ac715009900060038000808f1374026402ba6ee013200fc2a30d8a049200dc2a30249006634d84291d161a0c858400980123522005d38d009900260068054800704ac051400180021b0c085400180160004001804702420142001c0010012045c049801900061a0416c8051152a12b420586970fe21fcc3f686d50f56007c015801b0042439c2a184fb02e2206403081bf13e101862a186730be218dc3188243010e17e4af3806104561c5c026819b0626054200fc11700061a0416c8a95095a1a5c3f886d50032102c00085670012024c20c81bf020e18c42fc92090136006c9798095040607dc0e8812d06860fac0af801f157e27c455683e30626020204dc001022e000c34082d9152a12b434b87f10daa00642058009037e041c31885f924120144217809b06be0af496e409b8d2e1fb4339815100fb0eb40264003822e000c25680de8007000c00080478036042a001c0010012000c015805080070024000842f037e006408b85cb022601f406f81ed0006011c34d8653009a439c27d95cc808f0b1420586730eee03bc1528e13255e1e9c121808702e21814af3881b008d01f606f84f10005006608b80c08013045c03e40038196000c09a400180020064085400181360024032809b0002055c028409b85e6029a04cc117021901ce0df8072809b03f408240478f4204e2018c8c514f9))) (q (ReplayFast.packedGroup 6 0x4434e87fb0e9a1ddc3e980f92a3e102c318863724c642042fe802302e2441c17840138cf20a8c00c869d0ff61f040028013019e01a4289809b0172040473d8000802700141518019003a26d40004011818a020c2f78011002602fa008c0150bda00042f280810ace005c0af80110bc1005e2f680010bca020400a945301fa006c3a787430bda000400a81c301ae007435480168037179404083a50bda00042f28081002a070c06b801d0ace1784104941f0252028200bc1bf000e01a404f8024802b17c4067401186ba0f2a005c033000b003406b8037010600ec006800505da010c34e867901e6004c006800505da010c01b869d007613c433c87fb0e9a4e7c3bd800b0052020c00380a3092a016473a82a500c213ec2828503020a034c023802b0722049c70495a923d2089c18b81028017003406b8005001a366c00982ed008600dc299802101061b0c068800b0102032c055869d0ff61d343f2878510021dec00884a106a239d4152860110164ba41e29337254a05c403d84fb016a0e441c9850b08461e7c0b086e3024e1bf4020400b801a032c0068d9b006e020c00282ed00861a7400585670156053c1a880f1028d002e01b85330d86034420c800d000a0bb4021869d1b36020c1b1811f20224ba488485c0800b003436280df0106006c00a86c501fa004c0068005001e4b7408b804510061e243be870f0076002c36180cf0146028401f8b3707220124030801702a605a2024c0ab0226491a00bc11710061eac0548016802b0054050800f01f900560068005020e03f4005801b002600dc02280090106012406784ed10061e6c3be80e700060054056914f0002050404740498812039a022c00d00b900de0068158802b005406e8b36803703f4362800d01be003c0508005019e00ec01f86c5001e0014361805701de102406a4017808a006a002c03701fa020400b8007001a035c002810b0cf2004c08b86990d5a1d1c0964017802e0204014800d0d8603bc0518005001a035c0858013022e1a6433c880300761b143cd86c3009201141ca842920c229c40a080da808b045c401877d015201840b5845109160d3c06892f1077e052c1c880db008a011a024c005001a035c0858013022e1a6433c88030f5600ec36280a901be006e2048d93015a006a00bc007000a003406b810b0026020434c80490d8a00ec064804b0722545433c86c3002e03ba025c699000a1b14064800d01ae042c33c811710061e2402581350141012e00680d72a2a491c001814d024a011a024c6c5002600ec00280c9001a035c0858011015500ee00680ca806f01bc0df806f01fa1b1400780010a7602e42ae800d01ae042c08b813b150a07a400986c30182032c06f84092a6a200401b826701ee4a843e94037842a172c1118053043a01ac03b83c303ce35e46b887271ae9004e361800d0025006e03094848017003c018800b0d86006a005c0ef000e031406980cf00620a5400580a080671a6c34c812500aa0202005c02900ce17c436282a325ba002c34d80372a3e3ac2005c2a30be2037c0148067016619e408b814d024a002c0238127072200cc065805501021a645664033807e1c3459b40318132035a014c0290186072c028835f0fbd00961538069052a025200cc043000a043200bc35125d10056400877b166e06140be4013818217bc065401186a205da007c0c5000a1b14012800f0266054400a400f802e003c00286c5004a1b0c008844f00b6004c35a86b72b7a00c490440138d8a00942b380131a9a0c0c18095c306ba022c042807480270d74362802501b2004c17f82b480271b14012856701161b0c01d4011809201bc00286c30d8a005c01280110722006433685e10096176c07c82ff0c361864007866f2cd207a4009835d00bd004e026869b001a366c01087770f4e00dc361813f0832034401981631146498c29e84cb1b663ccc0098c7b027901362508066806700840c98ab50952150a00cc0050d8a009402580110722005c00c8021009a0c0c35a869b01721b0c9048001006603ba026c6c501f2001400680171b361b140108037009601340078025249e1a6c401879b024e133c27d86c10bae453c84d8002809b00441c880050d8a00942ef86b50601012e002800d02190046002800d021a00440028017006e1a6c3628021001a366c01288030f36134c0938305060e19b435a85dc80230014006810d000a005c01b869b0d8a00840068d9b004a1b0c264880309f61e6c2698127006215bc00885db0bf20124025804d00bf0f3401dc03b083d013634d80d1255e0302025c35d0af6106406890388093001401ec00d039500c600b800f00321b0c9c9803d0d8100663628017004200346cd800f000a0094361963b0ebe04341c88019089e00c401b84c909f636e401ec2f9263500de21380668063001436280250d8600643af80170266057c00581208033001436280252c76184c3af8017001e01c200bc007000a1b1401286c3001a0064b1d86890ebe184c0258005021a2a1406b8005089e0e440128017023a1a6c27388030f3641840bc4019800a033c3628009000e006400089f900a1006605c8005004a005c006810d0d8617d401e801909ce047200cc55d0cf21a6c01987fb014e052407f40178266018400ac07d02d1002600680d6800b001c06280050012) (q (ReplayFast.packedGroup 4 0x365c03c81191bdd00260098005001200547108080802b1b1400680110086001c00086750bce005406f849500ca02c200ac0050d8a001c0148061004d0026008801508fa020400481170002294c06740158d86000400a85ed01dd0056000800d0022010c08b86c501ae088c361800b8cea001c014810501de1fbc07e80f90d3a02bc20580690f4e1f4c29e8637255e498c2828503010e002a009c00d000e00a405140118d86003c008808101c6003408480010cea045c34c88010d861c440604011800a018c00380290a760382005c2430235001e09180ef0026045c018810b027a02841518113002203140678679000e034c14a800b1512232a005c00b0d8a000c07c848d04d5004600a800700221a6c34e80c501fa00140af802e802300c400380d3052a0a8c0098113021619e408b8011159900560628081001a366c00886990026045c08486ad0e8e035c08980a1000e04c2009c007001e03140188123100a00c415180ab017600c400280fd0d3a0a8c00c8013019e0074362800100220d54a8f802c8027004401880fd0176004c04086790546006434e88010f6a1ddc3b58223002a000493c80b9003e00e407c840b06ca12841aa8388802b004401880b701fa014405d80130102088c034809b006a02e407482a3003219e409f86c5020a) (ReplayFast.packedGroup 3 0x100e6026400080070052000c06b8679000a039c04480ef0016003c07e869d052e0034040806901362b0c05c868306ce17ec2b0830d0011003600280e70016003c1db400b800a039c003800d022e033c04480ef0be2035c33c810d00161a6c0038029000603e43f7840b0d9500360008007000a039c1b0815d012d002e2018050800b0ec400280c480130004003856900c2489cb118029038a0574561807f0db9000606280010d86004400485c1007a001c002802900fe088c05c800d00861b0c034809300a203bc05185ed06ce004c08b80d70d8a002a009c2230762013c05e8e6302ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40481 : (runProg 6 (evenMask 217) (s40481,get4 s40481 0) p40481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h52 h63 h64 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s40481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R Z7794 u52 52),(R u1 Z3 1)⟩,⟨(R u82 Z1009 82),(R Z5220 u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z2030,(R (R Z5618 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2848,Z6884,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z339 7),Z4849,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1221,Z5330,Z1221,Z1221⟩,⟨Z2237,(R Z5742 u63 63),Z2237,Z2237⟩,⟨(R u57 Z3022 57),Z7048,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4977 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5423,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2405,Z5818,Z2405,Z2405⟩,⟨Z3427,Z7264,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z739 71),(R Z5086 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1829 36),(R (R Z5515 u32 32) u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2626,Z6635,Z2626,Z2626⟩,⟨Z3707,Z7485,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4461 u32 32) u96 96) u124 124),(R Z7821 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z5245 u32 32) u96 96) u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z2082 u100 100),(R (R Z5634 u32 32) u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2872,Z6906,Z2872,Z2872⟩⟩,⟨⟨Z386,(R Z4881 u124 124),Z386,Z386⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R (R Z5351 u32 32) u63 63) u96 96),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u36 Z2253 36),Z5761,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u62 Z3182 62),Z7119,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z596 u92 92),Z5008,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1579 u63 63),(R (R (R Z5442 u32 32) u63 63) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2443,(R (R Z5837 u63 63) u124 124),Z2443,Z2443⟩,⟨Z3503,(R Z7288 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z784 u32 32),Z5111,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1900,(R Z5549 u124 124),Z1900,Z1900⟩,⟨Z2652,Z6744,Z2652,Z2652⟩,⟨Z3756,Z7623,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z268,Z4781,(R Z7844 u52 52),Z268⟩,⟨(R u7 Z1137 7),(R Z5276 u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2160,(R (R (R Z5650 u32 32) u96 96) u124 124),Z2160,Z2160⟩,⟨(R u128 Z2913 128),Z6942,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z485,Z4911,Z485,Z485⟩,⟨Z1384,Z5382,Z1384,Z1384⟩,⟨(R Z2291 u124 124),Z5779,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3263 u125 125),Z7167,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨(R u97 (R u65 Z1695 65) 97),Z5469,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨(R Z2478 u64 64),(R Z5858 u124 124),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3564,(R Z7393 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u82 Z905 82),Z5145,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1948,Z5574,Z1948,Z1948⟩,⟨(R (R Z2713 u100 100) u124 124),Z6811,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3801,(R Z7683 u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4810,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z5300,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,(R Z5724 u63 63),Z2213,Z2213⟩,⟨(R u57 Z2946 57),Z7018,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4949,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1408 28),Z5404,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5800 u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3372,Z7227,Z3372,Z3372⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5048,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1755,(R Z5493 u63 63),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6043,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7463,Z3644,Z3644⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z5188 u124 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u7 Z1990 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6856,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3837,(R Z7728 u52 52),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,Z7802,(R u1 Z12 1)⟩,⟨Z1023,Z5231,Z1023,Z1023⟩,⟨Z2044,(R (R Z5622 u32 32) u96 96),Z2044,Z2044⟩,⟨Z2853,Z6889,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z343 7),(R Z4857 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1230 u96 96),Z5337,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2241,(R Z5746 u63 63),Z2241,Z2241⟩,⟨(R u121 Z3055 121),Z7060,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z574,(R (R Z4983 u32 32) u96 96),Z574,Z574⟩,⟨(R u62 Z1507 62),(R Z5429 u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2426 u63 63),(R Z5822 u63 63),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3443,Z7268,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z5093,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R (R Z5519 u32 32) u96 96) u124 124),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2635 u52 52),(R Z6683 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,Z7584,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z184,(R Z4687 u124 124),(R Z7825 u52 52),Z184⟩,⟨Z1080,Z5262,Z1080,Z1080⟩,⟨(R u57 Z2095 57),(R (R Z5638 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2876,Z6912,Z2876,Z2876⟩⟩,⟨⟨Z440,(R Z4887 u124 124),Z440,Z440⟩,⟨(R u82 Z1322 82),Z5370,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u36 Z2257 36),(R Z5766 u124 124),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u62 Z3192 62),Z7124,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z609,Z5014,Z609,Z609⟩,⟨Z1594,Z5457,Z1594,Z1594⟩,⟨Z2449,(R Z5842 u63 63),Z2449,Z2449⟩,⟨Z3519,Z7300,Z3519,Z3519⟩⟩,⟨⟨Z795,(R (R Z5117 u32 32) u96 96),Z795,Z795⟩,⟨(R u97 Z1908 97),Z5556,(R u97 Z1908 97),(R u97 Z1908 97)⟩,⟨Z2658,Z6757,Z2658,Z2658⟩,⟨Z3760,Z7635,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z287,Z4790,(R Z7849 u52 52),Z287⟩,⟨(R u7 Z1145 7),(R Z5284 u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z5709,Z2177,Z2177⟩,⟨Z2923,Z6975,Z2923,Z2923⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4920 u63 63),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1388 u92 92),Z5390,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,Z5783,Z2295,Z2295⟩,⟨(R u128 (R (R Z3315 u96 96) u124 124) 128),Z7191,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨Z658,(R Z5035 u63 63),Z658,Z658⟩,⟨(R u97 (R u65 Z1703 65) 97),Z5476,(R u97 (R u65 Z1703 65) 97),(R u97 (R u65 Z1703 65) 97)⟩,⟨Z2487,(R (R Z5862 u63 63) u124 124),Z2487,Z2487⟩,⟨Z3585,(R Z7432 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),Z5150,(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,⟨Z1954,(R Z5579 u124 124),Z1954,Z1954⟩,⟨(R (R Z2718 u100 100) u124 124),Z6825,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩,⟨Z3808,Z7701,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4824 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1186,Z5307,Z1186,Z1186⟩,⟨Z2220,Z5729,Z2220,Z2220⟩,⟨(R u121 Z2957 121),Z7027,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,(R (R Z4953 u32 32) u96 96),Z546,Z546⟩,⟨(R (R u28 Z1415 28) u32 32),Z5408,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u62 Z2354 62),Z5804,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z7239,Z3378,Z3378⟩⟩,⟨⟨Z705,(R Z5053 u63 63),Z705,Z705⟩,⟨(R Z1791 u33 33),(R Z5498 u63 63),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u121 (R u97 Z2541 97) 121),Z6333,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,⟨Z3651,Z7467,Z3651,Z3651⟩⟩,⟨⟨Z970,Z5197,Z970,Z970⟩,⟨(R u7 Z1996 7),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2780 62),(R Z6861 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3858,Z7769,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4179,(R Z7810 u52 52),(R u1 Z36 1)⟩,⟨Z1051,(R (R Z5237 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2059,(R (R Z5626 u32 32) u96 96),Z2059,Z2059⟩,⟨Z2858,Z6894,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),(R Z4866 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1234 u96 96),(R (R Z5343 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2245,(R Z5750 u124 124),Z2245,Z2245⟩,⟨(R u121 Z3059 121),Z7075,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z581,(R (R Z4987 u32 32) u96 96),Z581,Z581⟩,⟨(R u62 Z1519 62),(R (R Z5434 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2431,(R Z5827 u63 63),Z2431,Z2431⟩,⟨Z3469,Z7274,Z3469,Z3469⟩⟩,⟨⟨Z754,(R Z5100 u124 124),Z754,Z754⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨Z2643,Z6715,Z2643,Z2643⟩,⟨Z3722,(R Z7603 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4742,Z7829,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R Z1101 u18 18),(R Z5267 u63 63),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2121 121),(R (R (R Z5642 u32 32) u63 63) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6924,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z456,(R Z4896 u124 124),Z456,Z456⟩,⟨(R u28 Z1347 28),Z5374,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2261,Z5770,Z2261,Z2261⟩,⟨(R u128 Z3244 128),Z7153,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z629,Z5018,Z629,Z629⟩,⟨(R Z1600 u96 96),Z5461,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2453,(R Z5848 u124 124),Z2453,Z2453⟩,⟨Z3531,Z7349,Z3531,Z3531⟩⟩,⟨⟨(R Z805 u96 96),(R (R Z5121 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1924,Z5560,Z1924,Z1924⟩,⟨Z2662,Z6764,Z2662,Z2662⟩,⟨Z3776,Z7663,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4797 u124 124),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u71 Z1158 71),Z5289,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5713,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2936 57),Z6985,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z514,(R Z4935 u124 124),Z514,Z514⟩,⟨(R Z1392 u92 92),Z5394,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2319,(R Z5787 u63 63),Z2319,Z2319⟩,⟨Z3326,Z7198,Z3326,Z3326⟩⟩,⟨⟨Z675,Z5039,Z675,Z675⟩,⟨(R u36 Z1723 36),Z5481,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u128 Z2497 128),(R (R Z5868 u63 63) u124 124),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3595,Z7437,Z3595,Z3595⟩⟩,⟨⟨Z938,(R Z5163 u124 124),Z938,Z938⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5583 u63 63),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2741,Z6834,Z2741,Z2741⟩,⟨Z3826,Z7713,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z4830 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u32 32),(R Z5311 u63 63),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z5733,Z2224,Z2224⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7031,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z552 28),Z4958,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1469,(R Z5413 u124 124),Z1469,Z1469⟩,⟨(R u62 Z2362 62),(R Z5809 u124 124),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,Z7244,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5060 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1808,(R Z5506 u124 124),Z1808,Z1808⟩,⟨Z2560,Z6431,Z2560,Z2560⟩,⟨Z3663,(R Z7472 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u28 Z987 28),(R Z5207 u63 63),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2012 71),(R (R Z5610 u32 32) u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2787 62),Z6869,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3862,Z7777,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4309 u63 63),Z7814,(R u1 Z42 1)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z5241 u32 32) u96 96),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z2077 u100 100),(R (R (R Z5630 u32 32) u96 96) u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2865,Z6898,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z367 71),Z4872,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R (R Z5347 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,Z5757,Z2249,Z2249⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7107,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z590,Z5002,Z590,Z590⟩,⟨Z1565,(R (R Z5438 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2438,Z5832,Z2438,Z2438⟩,⟨Z3473,Z7283,Z3473,Z3473⟩⟩,⟨⟨Z773,Z5106,Z773,Z773⟩,⟨Z1895,Z5543,Z1895,Z1895⟩,⟨Z2647,Z6726,Z2647,Z2647⟩,⟨Z3738,Z7608,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4771 u32 32) u96 96),(R Z7835 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5272,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2145,(R (R (R Z5646 u32 32) u63 63) u96 96),Z2145,Z2145⟩,⟨(R u128 Z2909 128),(R Z6930 u52 52),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z464,(R Z4902 u63 63),Z464,Z464⟩,⟨Z1360,Z5378,Z1360,Z1360⟩,⟨Z2275,Z5775,Z2275,Z2275⟩,⟨Z3254,(R Z7161 u52 52),Z3254,Z3254⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5026,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1604 u96 96),Z5465,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2463,Z5854,Z2463,Z2463⟩,⟨Z3547,Z7379,Z3547,Z3547⟩⟩,⟨⟨(R Z810 u96 96),(R (R (R Z5125 u32 32) u96 96) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1933,Z5568,Z1933,Z1933⟩,⟨Z2693,Z6788,Z2693,Z2693⟩,⟨Z3784,(R Z7671 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4806,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5295,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,Z5717,Z2198,Z2198⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z526,Z4945,Z526,Z526⟩,⟨(R u28 Z1398 28),Z5399,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2336,(R Z5795 u63 63),Z2336,Z2336⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩,⟨⟨Z680,Z5044,Z680,Z680⟩,⟨Z1730,Z5488,Z1730,Z1730⟩,⟨(R Z2502 u110 110),(R (R Z5872 u63 63) u124 124),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3611,Z7454,Z3611,Z3611⟩⟩,⟨⟨Z950,Z5175,Z950,Z950⟩,⟨(R u7 Z1981 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2761,Z6849,Z2761,Z2761⟩,⟨Z3830,Z7723,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4834 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1209,Z5320,Z1209,Z1209⟩,⟨Z2233,Z5738,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7038,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z557,(R Z4964 u124 124),Z557,Z557⟩,⟨Z1484,(R (R Z5417 u63 63) u124 124),Z1484,Z1484⟩,⟨(R u62 Z2368 62),(R Z5813 u63 63),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3415,Z7259,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z5067,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),(R (R Z5511 u32 32) u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6515,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3674,Z7480,Z3674,Z3674⟩⟩,⟨⟨Z1002,Z5215,Z1002,Z1002⟩,⟨(R u71 Z2019 71),(R (R Z5614 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z6878,Z2825,Z2825⟩,⟨Z3868,(R Z7789 u52 52),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7798,(R u1 Z4 1)⟩,⟨(R u82 Z1012 82),(R Z5221 u63 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u36 Z2035 36),(R (R Z5619 u32 32) u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2850 u63 63),Z6885,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4850,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5333,Z1224,Z1224⟩,⟨Z2238,Z5743,Z2238,Z2238⟩,⟨(R u57 Z3032 57),Z7049,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4980 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5424,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2406,Z5819,Z2406,Z2406⟩,⟨Z3428,Z7265,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z5088,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1831 36),(R (R Z5516 u32 32) u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2629,Z6639,Z2629,Z2629⟩,⟨Z3708,(R Z7486 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4463 u32 32) u96 96) u124 124),Z7822,Z141⟩,⟨Z1076,(R (R (R Z5246 u32 32) u63 63) u96 96),Z1076,Z1076⟩,⟨Z2083,(R (R Z5635 u32 32) u96 96),Z2083,Z2083⟩,⟨Z2873,Z6909,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z389 1),(R Z4882 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,Z5363,Z1288,Z1288⟩,⟨Z2254,Z5762,Z2254,Z2254⟩,⟨(R u62 Z3189 62),Z7120,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z597 u92 92),(R Z5010 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1590,Z5454,Z1590,Z1590⟩,⟨Z2444,Z5839,Z2444,Z2444⟩,⟨Z3505,Z7289,Z3505,Z3505⟩⟩,⟨⟨Z785,Z5112,Z785,Z785⟩,⟨(R u97 Z1902 97),(R Z5550 u63 63),(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2655,(R Z6746 u52 52),Z2655,Z2655⟩,⟨Z3757,(R Z7625 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z269,(R Z4783 u63 63),Z7845,Z269⟩,⟨(R u7 Z1139 7),Z5279,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,(R (R (R Z5651 u32 32) u63 63) u96 96),Z2161,Z2161⟩,⟨Z2914,(R Z6944 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4913,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1385,Z5383,Z1385,Z1385⟩,⟨(R (R Z2292 u100 100) u124 124),Z5780,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7168 u52 52),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z654,Z5032,Z654,Z654⟩,⟨(R u97 (R u65 Z1698 65) 97),(R Z5471 u124 124),(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨(R Z2480 u64 64),(R Z5859 u63 63),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3566,(R Z7395 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u82 Z908 82),(R Z5146 u124 124),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1949,(R Z5575 u124 124),Z1949,Z1949⟩,⟨(R Z2714 u124 124),Z6813,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3803,Z7684,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4811 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5301 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2216,Z5725,Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R Z7020 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z4950 u124 124),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1409 28),Z5405,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5801 u63 63),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3373,Z7231,Z3373,Z3373⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5049 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5494,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R u57 Z2522 57),Z6083,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,Z7464,Z3645,Z3645⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R Z5190 u124 124),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u7 Z1992 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2771 u125 125),Z6857,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3839,Z7729,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4021,Z7804,(R u1 Z13 1)⟩,⟨Z1032,Z5232,Z1032,Z1032⟩,⟨(R u36 Z2047 36),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2854,Z6890,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z344 7),(R Z4858 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1231,(R Z5338 u124 124),Z1231,Z1231⟩,⟨Z2242,Z5747,Z2242,Z2242⟩,⟨(R u121 Z3056 121),Z7061,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z576,(R (R Z4984 u32 32) u96 96),Z576,Z576⟩,⟨(R u62 Z1509 62),(R Z5430 u63 63),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2427 u63 63),Z5823,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3454,(R Z7270 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z748 71),Z5095,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R (R Z5520 u32 32) u63 63) u96 96),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R Z2637 u52 52),Z6687,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3715,(R Z7586 u52 52),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4723 u124 124),Z7826,(R (R Z188 u66 66) u67 67)⟩,⟨Z1090,Z5264,Z1090,Z1090⟩,⟨(R u121 Z2112 121),(R (R Z5639 u32 32) u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2877,Z6913,Z2877,Z2877⟩⟩,⟨⟨Z447,(R Z4888 u63 63),Z447,Z447⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5371 u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2258,(R Z5767 u63 63),Z2258,Z2258⟩,⟨(R u62 Z3193 62),Z7127,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z615,Z5015,Z615,Z615⟩,⟨Z1595,Z5458,Z1595,Z1595⟩,⟨Z2450,(R Z5845 u124 124),Z2450,Z2450⟩,⟨Z3521,Z7302,Z3521,Z3521⟩⟩,⟨⟨Z797,(R (R Z5118 u32 32) u96 96),Z797,Z797⟩,⟨(R u97 Z1909 97),(R Z5557 u124 124),(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨Z2659,Z6759,Z2659,Z2659⟩,⟨Z3762,Z7636,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z288,Z4791,Z7850,Z288⟩,⟨(R u7 Z1146 7),Z5285,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5710,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u128 Z2924 128),Z6981,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z493,(R (R Z4924 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1389 u92 92),Z5391,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2310,(R Z5784 u124 124),Z2310,Z2310⟩,⟨Z3318,Z7194,Z3318,Z3318⟩⟩,⟨⟨Z663,Z5036,Z663,Z663⟩,⟨(R u97 (R u65 Z1704 65) 97),Z5478,(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨(R u128 Z2488 128),(R Z5864 u124 124),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3586,Z7433,Z3586,Z3586⟩⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),(R Z5155 u124 124),(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨Z1957,(R Z5580 u63 63),Z1957,Z1957⟩,⟨Z2719,(R Z6827 u52 52),Z2719,Z2719⟩,⟨Z3823,Z7705,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4827 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1189,(R Z5308 u124 124),Z1189,Z1189⟩,⟨Z2221,(R Z5730 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2961 121),Z7028,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,Z4955,Z547,Z547⟩,⟨(R u28 Z1418 28),(R Z5410 u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u62 Z2356 62),(R Z5805 u124 124),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z7240,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z5054 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u97 Z1802 97),(R Z5501 u124 124),(R u97 Z1802 97),(R u97 Z1802 97)⟩,⟨(R u121 Z2544 121),Z6335,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3653,Z7469,Z3653,Z3653⟩⟩,⟨⟨(R u28 Z975 28),Z5204,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1997 7),(R (R (R Z5607 u32 32) u63 63) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),Z6864,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3859,Z7771,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4261 u32 32) u96 96),Z7811,(R u1 Z37 1)⟩,⟨Z1053,(R (R Z5238 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2070,(R (R Z5627 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2862,Z6895,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z364 71),(R Z4867 u63 63),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z5344 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2246,(R (R Z5752 u63 63) u124 124),Z2246,Z2246⟩,⟨(R u121 Z3060 121),Z7077,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z583,(R (R Z4988 u32 32) u96 96),Z583,Z583⟩,⟨(R u62 Z1520 62),(R (R Z5435 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2432,Z5828,Z2432,Z2432⟩,⟨Z3470,(R Z7276 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z758,(R (R Z5102 u32 32) u96 96),Z758,Z758⟩,⟨Z1874,(R Z5540 u124 124),Z1874,Z1874⟩,⟨Z2644,Z6716,Z2644,Z2644⟩,⟨Z3733,Z7604,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z4749 u124 124),Z7831,(R (R Z192 u67 67) u100 100)⟩,⟨(R u82 Z1103 82),Z5269,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 (R u97 Z2123 97) 121),(R (R Z5643 u32 32) u96 96),(R u121 (R u97 Z2123 97) 121),(R u121 (R u97 Z2123 97) 121)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6925,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z459,(R Z4897 u63 63),Z459,Z459⟩,⟨(R u28 Z1349 28),Z5375,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2262 36),Z5771,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u128 Z3245 128),Z7154,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z635,(R Z5019 u124 124),Z635,Z635⟩,⟨(R Z1601 u96 96),(R Z5462 u124 124),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2454,(R Z5849 u63 63),Z2454,Z2454⟩,⟨Z3534,Z7365,Z3534,Z3534⟩⟩,⟨⟨(R Z807 u96 96),(R (R Z5122 u32 32) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1925,Z5562,Z1925,Z1925⟩,⟨Z2663,Z6774,Z2663,Z2663⟩,⟨Z3778,(R Z7665 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4798 u63 63),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z1161 71),(R Z5290 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5714,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2938 57),Z6988,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z515,(R (R Z4939 u32 32) u96 96),Z515,Z515⟩,⟨Z1393,(R Z5395 u124 124),Z1393,Z1393⟩,⟨Z2320,(R (R Z5788 u63 63) u124 124),Z2320,Z2320⟩,⟨Z3328,(R Z7200 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z677,(R Z5040 u124 124),Z677,Z677⟩,⟨(R u36 Z1724 36),Z5482,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2498,(R Z5869 u124 124),Z2498,Z2498⟩,⟨Z3596,Z7440,Z3596,Z3596⟩⟩,⟨⟨Z940,Z5165,Z940,Z940⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5584 u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2743,Z6835,Z2743,Z2743⟩,⟨Z3827,Z7714,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4831 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,(R (R Z5312 u63 63) u124 124),Z1205,Z1205⟩,⟨Z2225,Z5734,Z2225,Z2225⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7032 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z553,Z4959,Z553,Z553⟩,⟨Z1470,(R Z5414 u63 63),Z1470,Z1470⟩,⟨(R u62 Z2364 62),(R Z5810 u63 63),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,Z7247,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z5062,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5507 u63 63),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R Z2581 u52 52),(R Z6443 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3665,Z7473,Z3665,Z3665⟩⟩,⟨⟨(R u82 Z997 82),(R (R Z5209 u32 32) u96 96),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2013 71),(R (R Z5611 u32 32) u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2789 62),(R Z6872 u52 52),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,Z7778,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4317 u32 32) u96 96),(R Z7815 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z5242 u32 32) u96 96),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z2078 u100 100),(R (R (R Z5631 u32 32) u63 63) u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2866,(R Z6899 u52 52),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z368 71),Z4873,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1265 121),(R (R Z5348 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2250 36),Z5758,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7111,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z593 u92 92),Z5005,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1574 u32 32),(R (R Z5439 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2439,(R Z5833 u124 124),Z2439,Z2439⟩,⟨Z3498,(R Z7285 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z779 u32 32),Z5107,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1897 u33 33),Z5544,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2648,Z6731,Z2648,Z2648⟩,⟨Z3739,Z7613,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4774,Z7837,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5273,Z1129,Z1129⟩,⟨Z2154,(R (R Z5647 u32 32) u96 96),Z2154,Z2154⟩,⟨Z2910,Z6938,Z2910,Z2910⟩⟩,⟨⟨Z478,(R (R Z4903 u63 63) u124 124),Z478,Z478⟩,⟨Z1378,Z5379,Z1378,Z1378⟩,⟨Z2281,Z5776,Z2281,Z2281⟩,⟨Z3255,Z7163,Z3255,Z3255⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5027 u124 124),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1689 65) 97),Z5466,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨Z2472,(R Z5855 u124 124),Z2472,Z2472⟩,⟨Z3548,Z7382,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5126 u32 32) u63 63) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1934,(R Z5570 u124 124),Z1934,Z1934⟩,⟨Z2696,Z6789,Z2696,Z2696⟩,⟨Z3786,Z7672,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4807,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5296 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z5719,Z2207,Z2207⟩,⟨(R u57 Z2942 57),Z7012,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z529,Z4946,Z529,Z529⟩,⟨(R u28 Z1402 28),Z5400,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2339,Z5796,Z2339,Z2339⟩,⟨Z3353,Z7223,Z3353,Z3353⟩⟩,⟨⟨Z683,(R Z5045 u124 124),Z683,Z683⟩,⟨(R u97 Z1743 97),Z5490,(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨Z2507,Z6029,Z2507,Z2507⟩,⟨Z3613,Z7456,Z3613,Z3613⟩⟩,⟨⟨Z952,(R Z5176 u124 124),Z952,Z952⟩,⟨(R u7 Z1984 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6851,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3831,(R Z7725 u52 52),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4835 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,Z5324,Z1212,Z1212⟩,⟨Z2234,Z5739,Z2234,Z2234⟩,⟨Z3018,Z7042,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z558 28),(R Z4965 u63 63),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1485,(R (R Z5418 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2401,(R Z5814 u124 124),Z2401,Z2401⟩,⟨Z3422,Z7260,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),(R Z5071 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),(R (R Z5512 u32 32) u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u82 Z2602 82),Z6517,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3675,(R Z7481 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z1003,Z5216,Z1003,Z1003⟩,⟨(R u71 Z2021 71),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,(R Z6879 u52 52),Z2826,Z2826⟩,⟨Z3873,Z7790,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z7799,(R u1 Z5 1)⟩,⟨Z1015,(R (R Z5222 u32 32) u96 96),Z1015,Z1015⟩,⟨(R u36 Z2041 36),(R (R Z5620 u32 32) u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2851 u63 63),Z6886,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4852,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1227,Z5334,Z1227,Z1227⟩,⟨Z2239,Z5744,Z2239,Z2239⟩,⟨(R u57 Z3033 57),(R Z7051 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4981 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5425,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2408,Z5820,Z2408,Z2408⟩,⟨Z3430,Z7266,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5089 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1833 36),(R (R Z5517 u32 32) u96 96),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2632,Z6673,Z2632,Z2632⟩,⟨Z3710,(R Z7488 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4543,Z7823,(R u36 Z161 36)⟩,⟨Z1078,Z5258,Z1078,Z1078⟩,⟨(R u57 Z2086 57),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2874,Z6910,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z392 1),Z4883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1300 28),Z5365,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2255,Z5763,Z2255,Z2255⟩,⟨(R u62 Z3190 62),Z7121,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z598 u92 92),(R Z5011 u63 63),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1591,Z5455,Z1591,Z1591⟩,⟨Z2446,Z5840,Z2446,Z2446⟩,⟨Z3506,(R Z7292 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z788,(R Z5113 u124 124),Z788,Z788⟩,⟨(R u97 Z1903 97),Z5552,(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨Z2656,Z6749,Z2656,Z2656⟩,⟨Z3758,(R Z7628 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4786 u32 32) u96 96),(R Z7846 u52 52),Z270⟩,⟨(R u7 Z1141 7),Z5282,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,(R (R (R (R Z5652 u32 32) u63 63) u96 96) u124 124),Z2162,Z2162⟩,⟨(R u128 Z2921 128),Z6960,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4914,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1386,(R Z5388 u124 124),Z1386,Z1386⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5781 u124 124),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7169,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z655,Z5033,Z655,Z655⟩,⟨(R u97 (R u65 Z1700 65) 97),(R Z5472 u63 63),(R u97 (R u65 Z1700 65) 97),(R u97 (R u65 Z1700 65) 97)⟩,⟨Z2485,(R Z5860 u124 124),Z2485,Z2485⟩,⟨Z3569,(R Z7421 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),Z5148,(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨Z1950,(R Z5576 u63 63),Z1950,Z1950⟩,⟨(R (R Z2716 u100 100) u124 124),Z6814,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3805,Z7698,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4812 u63 63),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R Z5302 u63 63),Z1177,Z1177⟩,⟨Z2217,Z5726,Z2217,Z2217⟩,⟨(R u121 Z2955 121),Z7021,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z544 u67 67),(R Z4951 u63 63),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1410 28),(R Z5406 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2347 u125 125),Z5802,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3375,Z7234,Z3375,Z3375⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5050 u63 63),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6095 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7465,Z3647,Z3647⟩⟩,⟨⟨(R Z968 u67 67),(R Z5191 u63 63),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u7 Z1993 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2774 62),Z6858,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3840,(R Z7730 u52 52),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R Z7806 u52 52),(R u1 Z15 1)⟩,⟨Z1046,(R Z5233 u124 124),Z1046,Z1046⟩,⟨Z2054,(R (R (R Z5624 u32 32) u63 63) u96 96),Z2054,Z2054⟩,⟨Z2855,Z6892,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u96 96),(R (R Z5341 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2243,(R Z5748 u124 124),Z2243,Z2243⟩,⟨(R u121 Z3057 121),(R Z7066 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z577,(R (R Z4985 u32 32) u96 96),Z577,Z577⟩,⟨(R u62 Z1510 62),(R (R Z5432 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2428,Z5825,Z2428,Z2428⟩,⟨Z3455,Z7271,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z749 71),Z5097,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5532,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R Z2638 u52 52),(R Z6695 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3716,Z7599,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z4736,Z7827,(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨Z1092,Z5265,Z1092,Z1092⟩,⟨(R u121 Z2115 121),(R (R Z5640 u32 32) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,(R Z6915 u52 52),Z2878,Z2878⟩⟩,⟨⟨Z452,(R Z4892 u124 124),Z452,Z452⟩,⟨Z1341,(R Z5372 u63 63),Z1341,Z1341⟩,⟨(R u36 Z2259 36),Z5768,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7145,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z620,Z5016,Z620,Z620⟩,⟨Z1597,Z5459,Z1597,Z1597⟩,⟨Z2451,(R Z5846 u63 63),Z2451,Z2451⟩,⟨Z3527,Z7303,Z3527,Z3527⟩⟩,⟨⟨Z799,(R (R Z5119 u32 32) u96 96),Z799,Z799⟩,⟨(R u97 Z1914 97),(R Z5558 u63 63),(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨Z2660,Z6760,Z2660,Z2660⟩,⟨Z3763,Z7638,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z289,Z4792,(R Z7851 u52 52),Z289⟩,⟨(R u7 Z1148 7),Z5286,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5711,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z2927 u118 118),Z6983,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨Z499,Z4931,Z499,Z499⟩,⟨(R Z1390 u92 92),Z5392,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2316,(R Z5785 u63 63),Z2316,Z2316⟩,⟨Z3319,Z7195,Z3319,Z3319⟩⟩,⟨⟨Z664,Z5037,Z664,Z664⟩,⟨(R u97 Z1706 97),(R Z5479 u124 124),(R u97 Z1706 97),(R u97 Z1706 97)⟩,⟨Z2489,(R Z5865 u63 63),Z2489,Z2489⟩,⟨Z3589,Z7435,Z3589,Z3589⟩⟩,⟨⟨Z917,(R Z5156 u63 63),Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z5581,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2735,Z6831,Z2735,Z2735⟩,⟨Z3824,Z7707,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4828 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R Z5309 u63 63),Z1195,Z1195⟩,⟨Z2222,(R Z5731 u63 63),Z2222,Z2222⟩,⟨(R u121 Z2962 121),(R Z7029 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4956,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1447,(R Z5411 u63 63),Z1447,Z1447⟩,⟨(R u62 Z2358 62),(R Z5806 u63 63),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,Z7241,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z5055 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u97 Z1803 97),(R Z5502 u63 63),(R u97 Z1803 97),(R u97 Z1803 97)⟩,⟨(R u121 (R u97 Z2547 97) 121),(R Z6341 u52 52),(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,⟨Z3656,Z7470,Z3656,Z3656⟩⟩,⟨⟨Z976,Z5205,Z976,Z976⟩,⟨(R u71 Z2007 71),(R (R Z5608 u32 32) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2783 62),Z6865,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3860,Z7772,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4263 u32 32) u96 96),Z7812,(R u1 Z39 1)⟩,⟨Z1058,(R (R Z5239 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2071,(R (R Z5628 u32 32) u96 96),Z2071,Z2071⟩,⟨Z2863,Z6896,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z365 71),Z4869,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R (R Z5345 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2247 36),Z5754,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3069 u124 124),Z7078,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z585,(R (R (R Z4989 u32 32) u96 96) u124 124),Z585,Z585⟩,⟨Z1553,(R (R Z5436 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2433,(R Z5830 u124 124),Z2433,Z2433⟩,⟨Z3471,Z7277,Z3471,Z3471⟩⟩,⟨⟨Z762,Z5104,Z762,Z762⟩,⟨Z1879,(R Z5541 u63 63),Z1879,Z1879⟩,⟨Z2645,Z6723,Z2645,Z2645⟩,⟨Z3735,Z7605,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4755 u32 32) u96 96),(R Z7832 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1108 82),Z5270,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 (R u97 Z2126 97) 121),(R (R Z5644 u32 32) u96 96),(R u121 (R u97 Z2126 97) 121),(R u121 (R u97 Z2126 97) 121)⟩,⟨(R Z2902 u64 64),Z6927,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z460,Z4898,Z460,Z460⟩,⟨Z1353,Z5376,Z1353,Z1353⟩,⟨Z2269,(R Z5772 u124 124),Z2269,Z2269⟩,⟨(R u128 Z3246 128),(R Z7156 u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z641,(R Z5020 u63 63),Z641,Z641⟩,⟨(R Z1602 u96 96),(R Z5463 u63 63),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2459,(R Z5850 u124 124),Z2459,Z2459⟩,⟨Z3545,Z7373,Z3545,Z3545⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z5123 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1928,(R Z5564 u124 124),Z1928,Z1928⟩,⟨Z2664,Z6785,Z2664,Z2664⟩,⟨Z3780,Z7668,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4800 u32 32) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z1163 71),(R Z5291 u63 63),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2189,(R Z5715 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6991,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z518,Z4942,Z518,Z518⟩,⟨(R u28 Z1396 28),(R Z5396 u63 63),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2332,Z5789,Z2332,Z2332⟩,⟨Z3335,Z7201,Z3335,Z3335⟩⟩,⟨⟨Z678,(R Z5041 u63 63),Z678,Z678⟩,⟨(R u36 Z1726 36),(R Z5486 u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u128 Z2499 128),(R Z5870 u63 63),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3609,Z7443,Z3609,Z3609⟩⟩,⟨⟨Z942,(R Z5170 u124 124),Z942,Z942⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5585 u63 63),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2744,(R Z6837 u52 52),Z2744,Z2744⟩,⟨Z3828,Z7717,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4832 u32 32) u96 96),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1206 u32 32),(R (R Z5314 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2228,(R Z5736 u124 124),Z2228,Z2228⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7033,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4960,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1471,(R Z5415 u124 124),Z1471,Z1471⟩,⟨(R u62 Z2365 62),Z5811,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,Z7257,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z5063,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1819 36),(R (R Z5508 u63 63) u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6475,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3668,(R Z7477 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u82 Z999 82),Z5211,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2016 71),(R (R Z5612 u32 32) u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),Z6874,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,(R Z7780 u52 52),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4319 u32 32) u96 96),(R Z7817 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u69 69),(R (R Z5243 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z2079 u100 100),(R (R Z5632 u32 32) u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2868,Z6900,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z369 71),(R Z4874 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1268 121),(R (R Z5349 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2251 36),(R Z5759 u124 124),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7114,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z594,Z5006,Z594,Z594⟩,⟨(R (R Z1576 u32 32) u63 63),(R (R Z5440 u32 32) u96 96),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨Z2440,(R Z5834 u63 63),Z2440,Z2440⟩,⟨Z3500,Z7286,Z3500,Z3500⟩⟩,⟨⟨Z780,Z5108,Z780,Z780⟩,⟨(R u97 Z1898 97),Z5546,(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨Z2649,Z6732,Z2649,Z2649⟩,⟨Z3741,Z7614,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z247,Z4775,(R Z7838 u52 52),Z247⟩,⟨(R u7 Z1132 7),Z5274,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2157,(R (R (R Z5648 u32 32) u96 96) u124 124),Z2157,Z2157⟩,⟨Z2911,Z6939,Z2911,Z2911⟩⟩,⟨⟨Z479,Z4907,Z479,Z479⟩,⟨Z1379,(R Z5380 u124 124),Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5777 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3256,(R Z7165 u52 52),Z3256,Z3256⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5029,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R u97 (R u65 Z1692 65) 97),Z5467,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨(R Z2475 u64 64),(R Z5856 u63 63),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3550,Z7388,Z3550,Z3550⟩⟩,⟨⟨(R u82 Z901 82),Z5138,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨Z2699,(R Z6791 u52 52),Z2699,Z2699⟩,⟨Z3787,(R Z7680 u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4808,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5297 u63 63),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z5722,Z2210,Z2210⟩,⟨(R u57 Z2943 57),Z7015,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z538,Z4947,Z538,Z538⟩,⟨(R u28 Z1403 28),(R Z5401 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5797,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3355,(R Z7225 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z689,(R Z5046 u63 63),Z689,Z689⟩,⟨(R u97 Z1744 97),Z5491,(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨(R u57 Z2509 57),Z6031,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7459 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z961,(R Z5181 u124 124),Z961,Z961⟩,⟨(R u7 Z1986 7),(R (R Z5600 u32 32) u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6852,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3833,Z7726,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1215,(R Z5326 u63 63),Z1215,Z1215⟩,⟨Z2235,Z5740,Z2235,Z2235⟩,⟨(R u57 Z3020 57),Z7045,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4966 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1487,Z5421,Z1487,Z1487⟩,⟨Z2402,(R Z5815 u63 63),Z2402,Z2402⟩,⟨Z3424,Z7261,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z733 71),(R Z5072 u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1825 36),(R (R Z5513 u32 32) u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6615,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3677,Z7482,Z3677,Z3677⟩⟩,⟨⟨Z1006,Z5218,Z1006,Z1006⟩,⟨(R u71 Z2022 71),(R (R (R Z5616 u32 32) u63 63) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2831,(R Z6881 u52 52),Z2831,Z2831⟩,⟨Z3874,(R Z7792 u52 52),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R Z7801 u52 52),(R u1 Z6 1)⟩,⟨(R Z1021 u92 92),Z5229,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2042 36),(R (R Z5621 u32 32) u96 96),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2852,Z6888,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),Z4856,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1229 u96 96),Z5336,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2240,(R Z5745 u124 124),Z2240,Z2240⟩,⟨(R u57 Z3034 57),Z7052,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z573,(R (R Z4982 u32 32) u96 96),Z573,Z573⟩,⟨(R (R Z1498 u94 94) u125 125),Z5428,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2414,(R Z5821 u124 124),Z2414,Z2414⟩,⟨Z3441,Z7267,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),Z5092,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1836 36),(R (R Z5518 u32 32) u96 96),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2634 u52 52),Z6675,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,Z7569,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z162,(R Z4685 u124 124),Z7824,Z162⟩,⟨Z1079,Z5261,Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R (R (R Z5637 u32 32) u63 63) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2875,Z6911,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z398 1),Z4886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1313 u18 18),Z5369,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u36 Z2256 36),Z5764,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u62 Z3191 62),Z7123,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z5013,Z599,Z599⟩,⟨Z1592,Z5456,Z1592,Z1592⟩,⟨Z2448,(R Z5841 u124 124),Z2448,Z2448⟩,⟨Z3517,Z7299,Z3517,Z3517⟩⟩,⟨⟨Z791,(R (R Z5116 u32 32) u96 96),Z791,Z791⟩,⟨Z1905,Z5553,Z1905,Z1905⟩,⟨Z2657,Z6756,Z2657,Z2657⟩,⟨Z3759,Z7634,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z271,Z4789,(R Z7848 u52 52),Z271⟩,⟨(R u7 Z1143 7),(R Z5283 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z5708,Z2166,Z2166⟩,⟨(R u128 Z2922 128),Z6971,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4919 u124 124),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1387,(R Z5389 u63 63),Z1387,Z1387⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5782 u63 63),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7176,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z657,(R Z5034 u124 124),Z657,Z657⟩,⟨(R u97 (R u65 Z1701 65) 97),Z5474,(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨(R u128 Z2486 128),(R Z5861 u63 63),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3570,Z7423,Z3570,Z3570⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z5149,(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z1951,Z5577,Z1951,Z1951⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z6816 u52 52),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,⟨Z3806,Z7700,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4813 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5305 u124 124),Z1182,Z1182⟩,⟨Z2219,Z5727,Z2219,Z2219⟩,⟨(R u121 Z2956 121),Z7022,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4952,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1414 28),(R Z5407 u63 63),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u62 Z2351 62),Z5803,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z7237,Z3376,Z3376⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5051,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u36 Z1773 36),(R Z5497 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2538 121),Z6151,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7466 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R Z5195 u32 32) u96 96),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u7 Z1995 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),Z6859,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3854,(R Z7732 u52 52),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4139 u32 32) u96 96),Z7808,(R (R u1 Z18 1) u33 33)⟩,⟨Z1049,(R (R Z5236 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2058,(R (R Z5625 u32 32) u96 96),Z2058,Z2058⟩,⟨Z2857,Z6893,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z362 71),Z4862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1233 u96 96),(R (R Z5342 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u36 Z2244 36),(R Z5749 u63 63),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z3058 121),Z7074,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z579,(R (R Z4986 u32 32) u96 96),Z579,Z579⟩,⟨(R u62 Z1518 62),(R (R Z5433 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2429,(R Z5826 u124 124),Z2429,Z2429⟩,⟨Z3456,Z7273,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),Z5098,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5534,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2640,Z6713,Z2640,Z2640⟩,⟨Z3719,Z7601,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R (R Z4738 u32 32) u96 96),(R Z7828 u52 52),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z1098 u18 18),(R Z5266 u124 124),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 (R u97 Z2117 97) 121),(R (R (R Z5641 u32 32) u96 96) u124 124),(R u121 (R u97 Z2117 97) 121),(R u121 (R u97 Z2117 97) 121)⟩,⟨Z2888,Z6916,Z2888,Z2888⟩⟩,⟨⟨Z453,(R Z4893 u63 63),Z453,Z453⟩,⟨(R u28 Z1346 28),Z5373,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u36 Z2260 36),Z5769,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u128 Z3242 128),Z7151,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z628,Z5017,Z628,Z628⟩,⟨Z1598,Z5460,Z1598,Z1598⟩,⟨Z2452,Z5847,Z2452,Z2452⟩,⟨Z3528,Z7332,Z3528,Z3528⟩⟩,⟨⟨Z802,(R (R Z5120 u32 32) u96 96),Z802,Z802⟩,⟨(R Z1921 u69 69),Z5559,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2661,(R Z6762 u52 52),Z2661,Z2661⟩,⟨Z3775,Z7639,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z293,Z4796,Z293,Z293⟩,⟨(R u7 Z1149 7),Z5288,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2186 u122 122),Z5712,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2935 57),Z6984,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z503,Z4934,Z503,Z503⟩,⟨(R Z1391 u92 92),Z5393,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2318,(R Z5786 u124 124),Z2318,Z2318⟩,⟨Z3322,Z7197,Z3322,Z3322⟩⟩,⟨⟨Z669,Z5038,Z669,Z669⟩,⟨Z1712,(R Z5480 u63 63),Z1712,Z1712⟩,⟨(R u128 Z2490 128),(R Z5866 u124 124),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3593,Z7436,Z3593,Z3593⟩⟩,⟨⟨Z926,Z5158,Z926,Z926⟩,⟨(R Z1973 u118 118),(R Z5582 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2740,Z6832,Z2740,Z2740⟩,⟨Z3825,Z7708,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4829 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1198,(R Z5310 u124 124),Z1198,Z1198⟩,⟨Z2223,Z5732,Z2223,Z2223⟩,⟨(R u121 Z2963 121),Z7030,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4957,Z551,Z551⟩,⟨Z1461,Z5412,Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z5807,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7243,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5056 u63 63) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u97 Z1805 97),(R Z5505 u63 63),(R u97 Z1805 97),(R u97 Z1805 97)⟩,⟨(R u121 (R u97 Z2550 97) 121),Z6405,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,⟨Z3658,Z7471,Z3658,Z3658⟩⟩,⟨⟨(R u28 Z978 28),(R Z5206 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2010 71),(R (R Z5609 u32 32) u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2786 62),(R Z6867 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3861,(R Z7774 u52 52),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4303,(R Z7813 u52 52),(R u1 Z40 1)⟩,⟨Z1064,(R (R Z5240 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2072,(R (R Z5629 u32 32) u96 96),Z2072,Z2072⟩,⟨Z2864,Z6897,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z366 71),Z4870,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R (R Z5346 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z5755,Z2248,Z2248⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7080 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z587,(R (R (R Z4990 u32 32) u63 63) u96 96),Z587,Z587⟩,⟨Z1564,(R (R Z5437 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2434,(R Z5831 u63 63),Z2434,Z2434⟩,⟨Z3472,Z7278,Z3472,Z3472⟩⟩,⟨⟨Z771,Z5105,Z771,Z771⟩,⟨(R Z1894 u33 33),Z5542,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2646,Z6725,Z2646,Z2646⟩,⟨Z3737,Z7607,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4769,Z7833,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1114 82),Z5271,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2136,(R (R (R Z5645 u32 32) u96 96) u124 124),Z2136,Z2136⟩,⟨(R (R Z2904 u52 52) u64 64),Z6928,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z461,(R Z4901 u124 124),Z461,Z461⟩,⟨Z1358,Z5377,Z1358,Z1358⟩,⟨Z2272,(R Z5773 u63 63),Z2272,Z2272⟩,⟨(R u128 Z3247 128),Z7157,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5022,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1603 u96 96),Z5464,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2461,(R (R Z5852 u63 63) u124 124),Z2461,Z2461⟩,⟨Z3546,Z7378,Z3546,Z3546⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5124 u32 32) u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1931,(R Z5565 u63 63),Z1931,Z1931⟩,⟨Z2665,Z6786,Z2665,Z2665⟩,⟨Z3782,Z7669,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4802,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u71 Z1165 71),Z5294,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2196,(R Z5716 u63 63),Z2196,Z2196⟩,⟨(R u57 Z2940 57),(R Z7007 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z525,Z4944,Z525,Z525⟩,⟨(R u28 Z1397 28),Z5397,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2334,(R Z5794 u124 124),Z2334,Z2334⟩,⟨Z3337,Z7215,Z3337,Z3337⟩⟩,⟨⟨Z679,Z5042,Z679,Z679⟩,⟨Z1729,(R Z5487 u63 63),Z1729,Z1729⟩,⟨(R u128 Z2500 128),(R (R Z5871 u63 63) u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3610,Z7453,Z3610,Z3610⟩⟩,⟨⟨Z948,(R Z5171 u63 63),Z948,Z948⟩,⟨Z1977,(R (R Z5586 u63 63) u124 124),Z1977,Z1977⟩,⟨Z2758,Z6848,Z2758,Z2758⟩,⟨Z3829,Z7719,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z334,(R (R Z4833 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1207 u32 32),Z5318,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2232,(R Z5737 u63 63),Z2232,Z2232⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7034 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4963,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1472,(R Z5416 u63 63),Z1472,Z1472⟩,⟨(R u62 Z2367 62),(R Z5812 u124 124),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3413,Z7258,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),Z5064,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1820 36),(R (R Z5510 u32 32) u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2584 u18 18) u52 52),Z6513,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3672,Z7479,Z3672,Z3672⟩⟩,⟨⟨(R u82 Z1000 82),Z5214,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u71 Z2018 71),(R (R Z5613 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),(R Z6876 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3866,Z7787,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4441 u32 32) u96 96),Z7818,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z5244 u32 32) u96 96),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R Z2081 u100 100),(R (R Z5633 u32 32) u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2869,Z6902,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z370 71),(R Z4875 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,(R Z5760 u63 63),Z2252,Z2252⟩,⟨(R u62 Z3181 62),Z7117,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z595 u92 92),Z5007,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R (R Z5441 u32 32) u96 96) u124 124),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨Z2441,(R Z5835 u124 124),Z2441,Z2441⟩,⟨Z3501,Z7287,Z3501,Z3501⟩⟩,⟨⟨(R Z783 u32 32),Z5109,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1899,Z5547,Z1899,Z1899⟩,⟨Z2651,Z6733,Z2651,Z2651⟩,⟨Z3752,(R Z7616 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z267,Z4780,Z7843,Z267⟩,⟨(R u7 Z1135 7),(R Z5275 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2159,(R (R (R Z5649 u32 32) u63 63) u96 96),Z2159,Z2159⟩,⟨(R u128 Z2912 128),Z6941,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z482,(R (R Z4908 u32 32) u96 96),Z482,Z482⟩,⟨Z1381,(R Z5381 u63 63),Z1381,Z1381⟩,⟨(R Z2290 u100 100),(R Z5778 u63 63),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3257,Z7166,Z3257,Z3257⟩⟩,⟨⟨Z652,Z5030,Z652,Z652⟩,⟨(R u97 (R u65 Z1694 65) 97),Z5468,(R u97 (R u65 Z1694 65) 97),(R u97 (R u65 Z1694 65) 97)⟩,⟨(R Z2477 u64 64),Z5857,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3563,Z7392,Z3563,Z3563⟩⟩,⟨⟨(R u82 Z903 82),Z5141,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1945,Z5573,Z1945,Z1945⟩,⟨Z2705,Z6810,Z2705,Z2705⟩,⟨Z3789,Z7681,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4809,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),Z5299,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R Z5723 u124 124),Z2212,Z2212⟩,⟨(R u57 Z2945 57),Z7017,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4948,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u28 Z1404 28),(R Z5402 u63 63),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5799,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3357,Z7226,Z3357,Z3357⟩⟩,⟨⟨(R Z699 u94 94),Z5047,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u97 Z1746 97),(R Z5492 u124 124),(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨(R u57 Z2512 57),Z6041,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z7461,Z3642,Z3642⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R Z5185 u124 124),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u7 Z1987 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6854 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3835,Z7727,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z4837 u32 32) u63 63) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1220,(R (R Z5327 u32 32) u96 96),Z1220,Z1220⟩,⟨Z2236,(R Z5741 u124 124),Z2236,Z2236⟩,⟨(R u57 Z3021 57),Z7046,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z562 28),Z4975,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1490,Z5422,Z1490,Z1490⟩,⟨Z2403,(R (R Z5816 u63 63) u124 124),Z2403,Z2403⟩,⟨Z3425,(R Z7263 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5075 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1827 36),(R (R Z5514 u32 32) u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2613,(R Z6623 u52 52),Z2613,Z2613⟩,⟨Z3696,(R Z7484 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u82 Z1008 82),Z5219,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2023 71),(R (R Z5617 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2832,(R Z6883 u52 52),Z2832,Z2832⟩,⟨Z3875,Z7793,Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40481 ok40481)
