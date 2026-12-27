import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s10316 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 1558297154224209946) (lf 9150566962934502342742) (lf 1161964990027153412)) (node (lf 972865490711117960) (lf 1117024664621465828) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11879702697) (lf 3482023) (lf 11879702697) (lf 11879702697)) (node (lf 112713566560397) (lf 1884262) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 83572548509828) (lf 193520556818512) (lf 83572548509828) (lf 83572548509828)) (node (lf 12819095703) (lf 131407411994831) (lf 12819095703) (lf 12819095703)) (node (lf 991273) (lf 3375461) (lf 991273) (lf 991273)) (node (lf 123709085556881) (lf 128657088397396) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 10805715085) (lf 1876069) (lf 10805715085) (lf 10805715085)) (node (lf 100617059377319) (lf 974947) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 3391859) (lf 1613893) (lf 1613893)) (node (lf 8043744303020015894674) (lf 128657893703776) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 10268876933) (lf 9076870068535266164902) (lf 10268876933) (lf 10268876933)) (node (lf 15772016811) (lf 16712130743) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 125354526933016) (lf 1630279) (lf 1630279)) (node (lf 9076798002144061472918) (lf 119861129461846) (lf 9076798002144061472918) (lf 9076798002144061472918)))) (node (node (node (lf 1335443) (lf 120410617757850) (lf 9150593986731289870426) (lf 1335443)) (node (lf 1269907) (lf 1630363545429098538) (lf 1269907) (lf 1269907)) (node (lf 16174686353) (lf 3391829) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 116561923440716) (lf 14027448523) (lf 14027448523))) (node (node (lf 13758505101) (lf 6913040483) (lf 13758505101) (lf 13758505101)) (node (lf 10805780625) (lf 1080995317913600174) (lf 10805780625) (lf 10805780625)) (node (lf 1556634) (lf 3408231) (lf 1556634) (lf 1556634)) (node (lf 1080987069898653840) (lf 123159664394326) (lf 1080987069898653840) (lf 1080987069898653840))) (node (node (lf 14027202705) (lf 127558718603460) (lf 14027202705) (lf 14027202705)) (node (lf 127005875298467) (lf 2023651) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289283) (lf 3449251) (lf 117111747289283) (lf 117111747289283)) (node (lf 119311307415701) (lf 136354743648356) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 954846693886673028) (lf 66527500755045) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1441962) (lf 2039929) (lf 1441962) (lf 1441962)) (node (lf 1663051) (lf 119858042454056) (lf 1663051) (lf 1663051)) (node (lf 66526963769431) (lf 126459138850916) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 9463472261) (lf 6510338135) (lf 1071978767843180638) (lf 9463472261)) (node (lf 10738679948) (lf 130857656139946) (lf 10738679948) (lf 10738679948)) (node (lf 104465886920854) (lf 3359067) (lf 104465886920854) (lf 104465886920854)) (node (lf 14966972619) (lf 126457528238156) (lf 14966972619) (lf 14966972619))) (node (node (lf 1679501) (lf 15772459235) (lf 1679501) (lf 1679501)) (node (lf 3422855203) (lf 202317723713616) (lf 3422855203) (lf 3422855203)) (node (lf 105015575691422) (lf 3441003) (lf 105015575691422) (lf 105015575691422)) (node (lf 14430150867) (lf 136353804124246) (lf 14430150867) (lf 14430150867))) (node (node (lf 10403094675) (lf 108203214782563847118798918) (lf 10403094675) (lf 10403094675)) (node (lf 128104447402121) (lf 991351) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 3359103) (lf 117111747289221) (lf 117111747289221)) (node (lf 118761551593620) (lf 131957099724906) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 118209782145171) (lf 66527500738601) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702699) (lf 25636552814) (lf 11879702699) (lf 11879702699)) (node (lf 129207314768067) (lf 116560447045686) (lf 129207314768067) (lf 129207314768067)) (node (lf 123709622509721) (lf 131956831289446) (lf 123709622509721) (lf 123709622509721)))) (node (node (node (lf 13221601413) (lf 1008928926708973774) (lf 13221601413) (lf 13221601413)) (node (lf 10805829783) (lf 7584211047) (lf 10805829783) (lf 10805829783)) (node (lf 450601) (lf 3490139) (lf 450601) (lf 450601)) (node (lf 1712209) (lf 119860995244116) (lf 1712209) (lf 1712209))) (node (node (lf 1695903) (lf 15504007363) (lf 1695903) (lf 1695903)) (node (lf 124256223805603) (lf 16175194321) (lf 124256223805603) (lf 124256223805603)) (node (lf 15235326147) (lf 3375473) (lf 15235326147) (lf 15235326147)) (node (lf 14430134467) (lf 128657491050586) (lf 14430134467) (lf 14430134467))) (node (node (lf 1220629) (lf 128108608413863) (lf 1220629) (lf 1220629)) (node (lf 127554691580040) (lf 974935) (lf 127554691580040) (lf 127554691580040)) (node (lf 954875284410613892) (lf 3506559) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076798002144061571270) (lf 123159530176596) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 119307817394313) (lf 132506789404841) (lf 119307817394313) (lf 119307817394313)) (node (lf 11745452199) (lf 2040033) (lf 11745452199) (lf 11745452199)) (node (lf 1053962173263995074) (lf 1736788) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1117015867454570708) (lf 8634112170965712289876) (lf 1117015867454570708) (lf 1117015867454570708))))) (node (node (node (node (lf 1204357) (lf 1558295504352788506) (lf 8486511197877514797142) (lf 1204357)) (node (lf 1269787) (lf 1080992019110461608) (lf 1269787) (lf 1269787)) (node (lf 16174686383) (lf 3277107) (lf 16174686383) (lf 16174686383)) (node (lf 114362968260748) (lf 1917034) (lf 114362968260748) (lf 114362968260748))) (node (node (lf 1155085) (lf 193520556769360) (lf 1155085) (lf 1155085)) (node (lf 14966841503) (lf 131407411994799) (lf 14966841503) (lf 14966841503)) (node (lf 991257) (lf 3391845) (lf 991257) (lf 991257)) (node (lf 132505178579089) (lf 131955623329876) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 11879456909) (lf 1603338648727339076) (lf 11879456909) (lf 11879456909)) (node (lf 127005338443943) (lf 974931) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042021443) (lf 3375481) (lf 55531042021443) (lf 55531042021443)) (node (lf 1531272257522516036) (lf 131956428636256) (lf 1531272257522516036) (lf 1531272257522516036))) (node (node (lf 14295441557) (lf 9076870067985174806694) (lf 14295441557) (lf 14295441557)) (node (lf 1400995) (lf 16577781975) (lf 1400995) (lf 1400995)) (node (lf 117661570228418) (lf 126454038577176) (lf 117661570228418) (lf 117661570228418)) (node (lf 1777753) (lf 123159664394326) (lf 1777753) (lf 1777753)))) (node (node (node (lf 1597587) (lf 1826911) (lf 8634112177562782056544) (lf 1597587)) (node (lf 1794203) (lf 1630363545428901930) (lf 1794203) (lf 1794203)) (node (lf 1080961229026295952) (lf 3424597) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448519) (lf 117661435084876) (lf 14027448519) (lf 14027448519))) (node (node (lf 1155205) (lf 7181475939) (lf 1155205) (lf 1155205)) (node (lf 15100813465) (lf 1080995317645164718) (lf 15100813465) (lf 15100813465)) (node (lf 1392794) (lf 3457383) (lf 1392794) (lf 1392794)) (node (lf 5839167571) (lf 125358687682646) (lf 5839167571) (lf 5839167571))) (node (node (lf 7674638256168252833928) (lf 15571132642) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 819750800968704162) (lf 2023635) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 125907840311491) (lf 3473785) (lf 125907840311491) (lf 125907840311491)) (node (lf 118761551708356) (lf 128658296356966) (lf 118761551708356) (lf 118761551708356))) (node (node (lf 100615582834835) (lf 66528037642343) (lf 100615582834835) (lf 100615582834835)) (node (lf 11812552844) (lf 1693419988264484952) (lf 11812552844) (lf 11812552844)) (node (lf 58829979623499) (lf 123156577386536) (lf 58829979623499) (lf 58829979623499)) (node (lf 66526963769429) (lf 131956697071716) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 10000343173) (lf 6376087639) (lf 122058542809182) (lf 10000343173)) (node (lf 10335977612) (lf 129207784521898) (lf 10335977612) (lf 10335977612)) (node (lf 135252682399910) (lf 3391835) (lf 135252682399910) (lf 135252682399910)) (node (lf 16040714443) (lf 131955086458956) (lf 16040714443) (lf 16040714443))) (node (node (lf 1302673) (lf 15369789635) (lf 1302673) (lf 1302673)) (node (lf 11476983971) (lf 202317723664464) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 3457387) (lf 13356277955) (lf 13356277955)) (node (lf 14698586323) (lf 123159932829786) (lf 14698586323) (lf 14698586323))) (node (node (lf 10403111059) (lf 108203214782563847118798886) (lf 10403111059) (lf 10403111059)) (node (lf 128104984289417) (lf 8121147495) (lf 128104984289417) (lf 128104984289417)) (node (lf 125907840311429) (lf 3383707) (lf 125907840311429) (lf 125907840311429)) (node (lf 52232775721031) (lf 136355146301546) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 963857191877664914) (lf 132506789404901) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11879702695) (lf 25636552798) (lf 11879702695) (lf 11879702695)) (node (lf 981897982156300482) (lf 119858981978166) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136903762043033) (lf 136354877866086) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 13221666949) (lf 1008928926708973726) (lf 13221666949) (lf 13221666949)) (node (lf 12819112095) (lf 7449960551) (lf 12819112095) (lf 12819112095)) (node (lf 450585) (lf 3408225) (lf 450585) (lf 450585)) (node (lf 62128917192781) (lf 123159530176596) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1695919) (lf 15504007331) (lf 1695919) (lf 1695919)) (node (lf 1368103) (lf 16175145169) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 3408241) (lf 13624729795) (lf 13624729795)) (node (lf 14430134419) (lf 131956025983066) (lf 14430134419) (lf 14430134419))) (node (node (lf 10268876947) (lf 9076870068535266394310) (lf 10268876947) (lf 10268876947)) (node (lf 127555161366664) (lf 974903) (lf 127555161366664) (lf 127555161366664)) (node (lf 1026932878448541828) (lf 1245208) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8191327264458147414166) (lf 128657088397396) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 972865490711134356) (lf 136904835915945) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819226795) (lf 1974497) (lf 12819226795) (lf 12819226795)) (node (lf 1053962173398212802) (lf 1753174) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1008925627905638552) (lf 8855473099850629562452) (lf 1008925627905638552) (lf 1008925627905638552))))) (node (node (node (node (lf 1335429) (lf 122060489244826) (lf 9150593984532266614870) (lf 1335429)) (node (lf 1302683) (lf 1117024664621465768) (lf 1302683) (lf 1302683)) (node (lf 11879653521) (lf 3457357) (lf 11879653521) (lf 11879653521)) (node (lf 112713499443340) (lf 1966192) (lf 112713499443340) (lf 112713499443340))) (node (node (lf 1187981) (lf 15101272225) (lf 1187981) (lf 1187981)) (node (lf 8191210140627843104918) (lf 1080995317913796814) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819194011) (lf 3424613) (lf 12819194011) (lf 12819194011)) (node (lf 1080987069898670284) (lf 136353669906516) (lf 1080987069898670284) (lf 1080987069898670284))) (node (node (lf 11879587985) (lf 1603338648727339044) (lf 11879587985) (lf 11879587985)) (node (lf 127005875314855) (lf 811091) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 3408249) (lf 55531042086981) (lf 55531042086981)) (node (lf 1531272257522515988) (lf 136354475212896) (lf 1531272257522515988) (lf 1531272257522515988))) (node (node (lf 117108257235077) (lf 1908841) (lf 117108257235077) (lf 117108257235077)) (node (lf 15771984035) (lf 16577781943) (lf 15771984035) (lf 15771984035)) (node (lf 126457663250626) (lf 1376296) (lf 126457663250626) (lf 126457663250626)) (node (lf 53332287348821) (lf 123159932829786) (lf 53332287348821) (lf 53332287348821)))) (node (node (node (lf 1597603) (lf 53332690034775) (lf 8855473106447699329120) (lf 1597603)) (node (lf 10805747853) (lf 1630361895557480490) (lf 10805747853) (lf 10805747853)) (node (lf 1378131176212152338) (lf 3473749) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 16040730831) (lf 119860458373196) (lf 16040730831) (lf 16040730831))) (node (node (lf 13758472325) (lf 7181492323) (lf 13758472325) (lf 13758472325)) (node (lf 123705863905425) (lf 1657386792662138960) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819292335) (lf 3359083) (lf 12819292335) (lf 12819292335)) (node (lf 6107603027) (lf 126458199326806) (lf 6107603027) (lf 6107603027))) (node (node (lf 3422724115) (lf 15369781444) (lf 3422724115) (lf 3422724115)) (node (lf 1035923583082487970) (lf 1859795) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 125908377182403) (lf 3506553) (lf 125908377182403) (lf 125908377182403)) (node (lf 118761551708308) (lf 131956831289446) (lf 118761551708308) (lf 118761551708308))) (node (node (lf 100615985504407) (lf 66528037642341) (lf 100615985504407) (lf 100615985504407)) (node (lf 1392780) (lf 136905708339416) (lf 1392780) (lf 1392780)) (node (lf 120410416455883) (lf 131952670539816) (lf 120410416455883) (lf 120410416455883)) (node (lf 136903762043093) (lf 136354743648356) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 13221568645) (lf 123710025162959) (lf 7969930296323065118788) (lf 13221568645)) (node (lf 10738630796) (lf 1957999) (lf 10738630796) (lf 10738630796)) (node (lf 135252682399894) (lf 3440987) (lf 135252682399894) (lf 135252682399894)) (node (lf 14966972615) (lf 136353133035596) (lf 14966972615) (lf 14966972615))) (node (node (lf 1695889) (lf 15369789603) (lf 1695889) (lf 1695889)) (node (lf 15235080355) (lf 16175194345) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 3506539) (lf 13624713411) (lf 13624713411)) (node (lf 14295916739) (lf 125358956118106) (lf 14295916739) (lf 14295916739))) (node (node (lf 14161207443) (lf 128108608643239) (lf 14161207443) (lf 14161207443)) (node (lf 96768366002312) (lf 8121147479) (lf 96768366002312) (lf 96768366002312)) (node (lf 125908377182341) (lf 3408255) (lf 125908377182341) (lf 125908377182341)) (node (lf 119311441748167) (lf 136353133035596) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 119307817394327) (lf 136904835916005) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819243183) (lf 25636487262) (lf 12819243183) (lf 12819243183)) (node (lf 1053955576194228418) (lf 136351656640566) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 123709622493337) (lf 131957099724906) (lf 123709622493337) (lf 123709622493337)))) (node (node (node (lf 92919001325701) (lf 1008928926440472734) (lf 92919001325701) (lf 92919001325701)) (node (lf 10671579287) (lf 132507192090831) (lf 10671579287) (lf 10671579287)) (node (lf 991287) (lf 3490145) (lf 991287) (lf 991287)) (node (lf 123709085573325) (lf 125358553464916) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 113261375897744) (lf 15772442819) (lf 113261375897744) (lf 113261375897744)) (node (lf 100616656707747) (lf 16174948529) (lf 100616656707747) (lf 100616656707747)) (node (lf 14161633475) (lf 3457393) (lf 14161633475) (lf 14161633475)) (node (lf 14698569923) (lf 136354072559706) (lf 14698569923) (lf 14698569923))) (node (node (lf 117108257235091) (lf 8781695141208057757862) (lf 117108257235091) (lf 117108257235091)) (node (lf 1400875) (lf 16712130791) (lf 1400875) (lf 1400875)) (node (lf 1026937276495052932) (lf 112160387203096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076798002144061571222) (lf 131955623329876) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 972861642219094152) (lf 132506789388457) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819226791) (lf 16644964576) (lf 12819226791) (lf 12819226791)) (node (lf 1495237412451287052) (lf 1835104) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117015867454570648) (lf 8855491114249139077204) (lf 1117015867454570648) (lf 1117015867454570648))))) (node (node (node (node (lf 1597573) (lf 122060489179290) (lf 8486511200076538052698) (lf 1597573)) (node (lf 14698143899) (lf 1630363545429098570) (lf 14698143899) (lf 14698143899)) (node (lf 16174686377) (lf 3375445) (lf 16174686377) (lf 16174686377)) (node (lf 114362968211596) (lf 2031736) (lf 114362968211596) (lf 114362968211596))) (node (node (lf 13758505101) (lf 1013431976446263456) (lf 13758505101) (lf 13758505101)) (node (lf 10805829785) (lf 1080995317913796782) (lf 10805829785) (lf 10805829785)) (node (lf 1556650) (lf 3506533) (lf 1556650) (lf 1556650)) (node (lf 1080987069898670224) (lf 119861129461846) (lf 1080987069898670224) (lf 1080987069898670224))) (node (node (lf 14027071633) (lf 128108474425541) (lf 14027071633) (lf 14027071633)) (node (lf 100617059360931) (lf 1666396739890462770) (lf 100617059360931) (lf 100617059360931)) (node (lf 55531042021381) (lf 3424633) (lf 55531042021381) (lf 55531042021381)) (node (lf 1531270608053633044) (lf 131956697071716) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 14295408773) (lf 62129454243941) (lf 14295408773) (lf 14295408773)) (node (lf 1925291) (lf 16577650871) (lf 1925291) (lf 1925291)) (node (lf 126458200121538) (lf 116559507521576) (lf 126458200121538) (lf 126458200121538)) (node (lf 66526426882133) (lf 136354475212896) (lf 66526426882133) (lf 66526426882133)))) (node (node (node (lf 106663500726404) (lf 6510338139) (lf 8855491120846208843872) (lf 106663500726404)) (node (lf 10738679956) (lf 130857656139978) (lf 10738679956) (lf 10738679956)) (node (lf 1499191) (lf 3490133) (lf 1499191) (lf 1499191)) (node (lf 13893198023) (lf 123158993305676) (lf 13893198023) (lf 13893198023))) (node (node (lf 13758472325) (lf 15504023779) (lf 13758472325) (lf 13758472325)) (node (lf 1008894837821472912) (lf 202317723713640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819292319) (lf 3391851) (lf 12819292319) (lf 12819292319)) (node (lf 6107619411) (lf 131955757547606) (lf 6107619411) (lf 6107619411))) (node (node (lf 10134659219) (lf 15571132612) (lf 10134659219) (lf 10134659219)) (node (lf 128104984289447) (lf 16510632146) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377247941) (lf 3416479) (lf 125908377247941) (lf 125908377247941)) (node (lf 117112082825364) (lf 136354877866086) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 118209782161559) (lf 62129454227497) (lf 118209782161559) (lf 118209782161559)) (node (lf 1441932) (lf 210014640652382) (lf 1441932) (lf 1441932)) (node (lf 129206509478091) (lf 1490998) (lf 129206509478091) (lf 129206509478091)) (node (lf 119311441764505) (lf 128658296356966) (lf 119311441764505) (lf 119311441764505)))) (node (node (node (lf 10000375941) (lf 123710025162911) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 10805829787) (lf 7584211051) (lf 10805829787) (lf 10805829787)) (node (lf 135252212498582) (lf 3473755) (lf 135252212498582) (lf 135252212498582)) (node (lf 8781650092566125297862) (lf 117661971955796) (lf 8781650092566125297862) (lf 8781650092566125297862))) (node (node (lf 1433759) (lf 15772475619) (lf 1433759) (lf 1433759)) (node (lf 15235113123) (lf 132507192074417) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 3285391) (lf 14161584323) (lf 14161584323)) (node (lf 14295916691) (lf 126458467762266) (lf 14295916691) (lf 14295916691))) (node (node (lf 945840594210685075) (lf 131407277777063) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 127555161366694) (lf 974951) (lf 127555161366694) (lf 127555161366694)) (node (lf 1026937276964839618) (lf 3473791) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135804250415303) (lf 117661971955796) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 119307280507017) (lf 128108608659625) (lf 119307280507017) (lf 119307280507017)) (node (lf 16040468655) (lf 2040049) (lf 16040468655) (lf 16040468655)) (node (lf 1053962173398221003) (lf 1671244) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136903762026649) (lf 136355548954736) (lf 136903762026649) (lf 136903762026649)))) (node (node (node (lf 92919001391241) (lf 193520556818520) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819095707) (lf 132507192090799) (lf 12819095707) (lf 12819095707)) (node (lf 335897) (lf 3514795) (lf 335897) (lf 335897)) (node (lf 132505178595533) (lf 126458065109076) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 9731940489) (lf 15772442787) (lf 9731940489) (lf 9731940489)) (node (lf 127004935774371) (lf 1085498367650955440) (lf 127004935774371) (lf 127004935774371)) (node (lf 15235375299) (lf 3482023) (lf 15235375299) (lf 15235375299)) (node (lf 14698569875) (lf 125359358771296) (lf 14698569875) (lf 14698569875))) (node (node (lf 14295408787) (lf 9076843046387410583718) (lf 14295408787) (lf 14295408787)) (node (lf 1433771) (lf 16712130775) (lf 1433771) (lf 1433771)) (node (lf 1026937276964839556) (lf 123155503644696) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076770979996205891734) (lf 136353669906516) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 972865490711134344) (lf 136904835899561) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16040583343) (lf 3260675) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 1867876) (lf 114912724082829) (lf 114912724082829)) (node (lf 1558297154224275530) (lf 8486484176279750525014) (lf 1558297154224275530) (lf 1558297154224275530))))))
set_option maxRecDepth 524288 in
private def p10316 : Prog := (q (q (ReplayFast.packedGroup 6 0x7fe09a81c9001e0224049417b84da0e12017c00702a200bc0bd8189030d05760e581db02a204d40ae800e838f001c0a8802f02f6067c0c3416d85d20bf2086c12106cd011e0b680e301be03740b4810d0956071c1c18203008e0e8c0ff83a4808f05a402384430709080e1de83bb03ff110c14b82d10935071e2558433031e05a416e82f907fa0f2c0e38047092a0a2a0e3c2f9095600c40b483bb0872110c14b8483065e066419d82b0821b037c06e816903fe0e0c0e3810d04060cbc023833b073a0e8c1d2826d0559080e146822b093904361da83bd077609b422182ad021a0ce20e3c433031e05a417c83fd04ba011c146822b077e0b141e34047835a00c40b48331066a0c2c18782030106024c02c81c70282120c0c4817b0016001c023425d876a0eec1d9829708860c0c197835706760ae41b982ad04ca099c13783b704ba0db2156c297063a0ab40a0819909050ae616d82f084470e9408e8370808f024c0488069008e029c01e41ff81be063c06e816905ee088c15c81ff073a0e641d2822b051a0c0c1ab834705f60e6a1a3c20f085507fe17d82f7006205a41a381ad04aa0c441df822b051a0cc419a830b061e080c0ff80830426024c04881290752016404d81c5024604c40f184a706bd09561e4825507890d1e17b8169076a0ef41d9822b03d60b441468331068e1164236811d06d209941348373076e0976062825c8573064c0bd81350572120a111c3b904460e82255c03105f610e4226c031090611340c48249027e05ea21cc14b02a605ec007803500720224049809100b602ba1a6c345069a0c2418c843886c3011c048431582460d82188c1ad08ea0c54189830b063610e2111c16905ee0bec1e983c1062207ac23a814106260c6c11144a985ca044a1fec39907fa0e82253c06f03b5129613682ae8867064c15442c5858a0ed212ac25508e90b7613a822f05b90f4613f824e87970f041e883a107720f2c10784750866128e16b829905dd0ff61d182c507350fe61fc83fc89430124085449f825e045216ec2dd04b50fe614c83f886db0db41628368881b0a5c14d840c87f70a5c14d83fa892b0a5c24a43d783d20f5a23ac1ad08e906a60d6847503d606a423641bb83760b3a188c3b907820f4c0d681eb08ea0c440e144038426100a1b5c36b02420f121fac3f50346061a226c2bb030d0c5e090836a84ab08ac226831682db00c40b6808b012204a412a80ee87eb03ec09443ef87de0fd20b1c16304c512761458297078d126e181835705e112660a9824c88f3025c01e4349869211e224bc34505d507960f2837a892b0a6c1e6449383d607941d8446783d60e1a128c2d704a10b1614b82c487e309a41f8425581ea119a05ac2550169081e04582068923022c095448f8116123a0aec04f0006002c224815c87df0a6414b83ee87e7048c1ad43eb84ce09b41f943e987da0fac1f4448f83660812153c23b001d0a96152803b054d123607380e8816b0b2416680cf016a03cc066448b835a070a0e0c1c1059d122616681ce84a30a641284487853211a2242c2cd0592077a130c2290485097613082c904b9120e0188186890306ac0e1447f859a02e223ec039006a01d4057447b86060c5a23cc2d305d511de0da815a88c308ac12140fb813603ea162c20f08c20b14161828708620bba230c20f08c211d20ecc2e703b10c7614b822b063a0a1a23ac20f03fd11ce01880ea88e30c140e1446f82b6073a236c2d105d511ae132824a81f306b40e240b381f202cc06640b7816e0b3a234c2d705e1119e022809b00790fc613683f087d709ac13483ea81f703ec01e44658472118e17282ce88c30c3c1ac831706060a5c14382c105dd117e0188094848b08a4122445d83ca0844179845b843e0c641ac445984e20baa22bc29705e10c76121831d0661057e01880ee82af055c003815e88ab06cc0e6445386120c8c12182c5038511460d981ce844700c4111444f85ce0452226c3030519112e166824a889306c40e64447829e0932222c0e70255110e14b828a888308c4147443f8116081221ec235001d10ee11a8233001d10e60f581c30282088e0c3819904450d3e081834e8843039c148435381ce049a1a4c34706610cfe115828c840706b41014337847e10e2199c22102b10a7614e803c865b00340ad432b81fe0aaa192c13302b90c7e07f8130863b0d241924319863e0c72187c31f06310c1618f830e86070cfc19942ff867e0caa09dc33f060904361a9832c807f0cdc181810c80030bfc000402182761082008c011007e008221cc23d001d10de05582fc886b03c401e434f821200f21a0c03502150b1e1a78341058d10ce1aa8313869e0c4a1a3c349068d0c261a7830885e70b6410882f2831b063401e443186aa0cbe1a7832e885f0d5c19ec2af06030c0419e435185a20bc41a882ea816b02d4167442d80de045a013c027030d10ae16882f288530b6c1794427836207bc212c06303990c2e1a4830a86230c1c1a9831083530c441a98342834b069401a81a88847000c0058158831f063c09d817a8843063c0b1441f85920b340ee441d85ba0bb2110c13702720b3a10dc20f0441078607b82aa83b7078416581da8433086c01c821888370d14191c34f064510660b5820286a30d0c106c35306a106de0da81b7001d06be10681af03fd) (q (ReplayFast.packedGroup 6 0x12a072c23f01ca0a42075c0e701d507be206840e80eb01d420f40498092069a05cc0e5047e02e20efc19b056502760d8832d03de02741a48133039503f617380fc80eb01d424240fd83be0cc407e811686bb08c413f824a86930174032800e844f099c113409d83de02721a3c3e104220f9208bc2cb022d0c2e0a281eb06150d060cc82b2867f0b7c17642e383ea1092113c22909460b8c1284069808a02ba00dc01b0392108c0344215885e0bd200bc091002e023a0c5c215044e062c0ed433981ce03b214fc06d093d0a7614f829c866b0ffc108840686630b2c08a400b8882002c147432d83de11220e1c1e703850cae02d845e838706ac0a281c28527039c149431f8592044a0c0c18101950c761f483f107d60fda155c019056d063615282ab03260a4a07bc04901ee063201cc0390066069a0ebc0250129048e1ae8123072907560eb81d4838b06ac0f381c4863708bc235431785c20bb218ac0c5020e09e406b414f829e1224223428b85161182188c26300420a3a100c16b04010c3e08280ee861b0094077430b88a6125a09cc005065902760d882e700de077a03ec06f00f9002e09c815a8007000c005815a813308bc13a824a8083010404c808e80a7014c04e4013802601a20f0c0f70682078205ac0b5049909de1178276860701bc03f42e385fe0d5a13bc27704950616018818485bb006c0ac42a983ea073201bc03700720aa202fc24900be0b6e018820484fb01ac08b405f849209f404f8107049e092c07782c90466006417d805f06650b3e127824b04660562162c12508250af608e836e817302f405c4097812e02ba12fc2e504bd017e0db805f001d081e00d80688047008c10384088253003c044812884db0b9c136409d813a01ca15bc135001d097608b8113014201ca0cac2310499059603782ad089e029607e80cc80eb06540b2405f83ba017c0448057011e01d404d4085810a04bc053806d014907560ea82ce849304841c34055822e015416741bb8376003a103c2110801021e04380a7011d06ee17381ba83cb07941bc41dd836e003c02f81cc824304841b241b980de07740ed81b902c904f60188182824f039c248823101ce0a44149819304ba05cc09e81350492081c093425d81ce0952093c12b024e021418f420781ce09742328127025a0cac01e82b7004a03aa0bac43f040e06f40ba4287817a11fa104c08b0411068605e80d682cf04cc0b3403f828a0f52000c03f000106760d0819d00790806143847b04010a9e11c82a685731194086800e8563116c21542ad85ce10b202cc08300b100b60168094851b018c144c1f7039909ce24d81c784560a22051c08b087e082405181c684e300d410e426d83720b3a12dc2110945080e14c82ae80b3016404741ad835a1062006c005001a05620ffc37d08ce0de20fec3f3070d071e0c8821c835f06bc24983d707bd06be1ec83e7031f079c1f1418783d20dea098c1cb0262073a04dc0410252026c047417f846a02e2020c08f01260104057417785c207dc17640a3814604a2017c1f7005d057613d841c827f09fc17640cb826a05e2017c06303a1001e1c182f705f609c40178179027e04f40068177032600ec003818f02d20ef41e2820f04b60f3c23280cb06ea0b8c1d881af061e0d64214413180c607f2086c2e504760b3a011c213041e1012003c2fb04e200bc0bc8135027e04f4003800d02ee064c01d818f004605a4098815d039e078c031810d02fe119406582e303f904c6138802f02f204d409f813d000e0034011815d039e078c031831505a205a4136824904ca0bac1a2832f026205fe0918362805f00bc0718254805f008c13882fb038e06dc018827302ba07fc0c381cf02fe018c01782028517106c1754273829e11320ffc1ff02b909c62478022813f08d412540238046027c1d0426f853604c42188468813f0bdc04f422385c20b3a102c10701dd027e17d809e821b04c41348348813f008c1cd82050732083c1d2816904b60e7c1118023013e041c0864223840a008c0bc813d08ca088a12dc1310862011a0d4c471064d032e12d826304f2032a011c2f705f6008a09dc2350499008e102802302d20ee41e9813b0781008e17b82fb0045011e14d82d705dd008e011820502d2011c0bc813f04da092c132827d070e0dac0f581a908da0edc1398344808f011c12ac03101d9087e0a2845282fb0314254409f808e11ca011c20502d2008c04f83bd078a11d410783130636119c10f409f840a05a4023803108e6041c04f8311062d027e09083688047063c0b4817702f200ec0c48193027a05f41e48395077a0f140d68255004603740f1809f092505f61be81eb02fa08ac09d838d028a09bc1328271057e041c1b4417d876a04ee23a820f061e0d642154023828a070c186813b060605f419f802301ba03b20a9c24f0496054c21e4273865e04c2116c2e5022d0776173806f03b9076603780c505ce045a098c22d05360a1a04fc1d9013e04c4093426f8486106c236426d845e09cc125420584da022c102812b037e04f4071817505f600d401c800f0056024c0488061015d09b6023849084bb04bc093409f824e027c095417f82fe0af4075420385ee07f20aec1b70396073409a805f001d00be01880e3005e06dc06f818f02ba07fc2418189034600f404283f50121) (ReplayFast.packedGroup 6 0xb1200ec10701d203ec03184270096038c04280df057606fc15a80cb0449000e04980028017109c0d980a280030fcc090802900020314005810701ad002e00080c5055a000417280c504fa00a4120816d01560194005802d054e097c01083250309002e0b6824100ca079c0054003818a007406c40018242000417d8001000601bc0f8801f0156062c0dc820b042e00f407e8161070a089c1c0400380020bec000816b048201940f3846d06960c041c2838105321292000c12102da0b6c000842700b500060908001020e057c0018129001705ac23680d5068900060018129039205ac175834506960c04000803100c2002c08d845280170d2c180834506460132001c1c902d6018c0b6810701f602cc17583450646000c1c180b108c202f403f400382da041c06680630052000c22f8473014e03840cf8110800705b407d80cd00c609040058451010e04e40018100801703ec0b581c901660bac1a1820d06960bfc08380290482035c07780bb017a06fc00182ab00160a5405680bf05dd00a6090803705f609041748281005207640fe4037806e0b6c0b64037806e016e0b58377035a0b4409a8378806f00a4174842703f900a617481fd01820b6c12082e901820394055845f00b600b4069803105020b9406282a700da00a40af80c3006e05bc0c140e585b60bf2069c0d302bd001e0188063000e098a060c16b0482030403281e708da0d140b580d583ce0ddc10f837881830ba4060809384f20bf200ec0c505ca09f400e8093057101de03b822c819b018c0eb40c1818205ac06681e703920ddc09a83db06a20a6c1c040cd85d2090411d828081830904174828101f6041c17d8063009602c406080bd01de06dc0df80a302ce060415d82b50432065c0428224816302cc03181c902d60e0c145814101aa03340e88077022d012e11082b501ca0a3c08481be8053090c15182a1033a00f40c88029009500ee01d80ff02c50246062822c80c30f0c1d7822f07450166194835501e501361d1839f02360982000c1c902d604a4175834b06020d141848323021e04c402c813508a60e2c1c88147028607140d58229048a0d1416380b1009a0002004c009017a0972028c03108be02440288206806f00dc07b8433027900b6030802c80b301640ef838882630ea41cd81c3071d040614e817081e7128c0e98250819b109c06640f1836a03c2066c28d0261016602c839280ff05040df407b8526064c0b94059878604041d1400d801a09dc090400d87e60ba400682bd040a017c066400d801a0fca00bc2c904fa10ea006c00d057a0ba402f82fd0156005c126400d87e6003415e81e700f606b2006c3f305d2056c093800d0846050415e817b05d2017c055807b016a056415b813703920bac1a58301068a0c4c184820900b203cc03f82ae81e7120424583a680f702ac00681f100de0c0c03d801501e60b720adc05f02d9033603182e303ea07440aa823d03d602f40ad40438086033200bc235046607fc00b805b001d02d603081cc802f00ac00b80ed01de049405a41ff811e025404481cb805610ea0e4c2d505a60eb20d6c2e903fd032e0b380cb032d02d6126824f016a0c7a0c3c0e3039503e606d82cf002a093a063c3a3072e096c1cd405783ba06dc00781c900ad01661dd839307460e0c0d6805901f102ce0c3837c808702cc063804284c710dc04a4253804a0d82121c237062108f60db82a883d70aa416681ea830706740c14221859a08f423741c18442070211fc29d052105c619b8171001d02b6114825280ff0fec1fc401f803e02b403f41eb850a092a0cdc3f707aa066c1f3418d892a0fba0a7c18d0521019603181ea80bb053c223805d00ca10ea117c1ab0699046e0a0811a83af02a40eb4225869e0c3401e420580be0bf20f3c37b03ce0de2094c129072e07a41cd41eb81560254015845f05c607d423b81d082b706dc071847e80eb08bc03a410183d6056a061c0c3020203520ccc029061d063e0cc813c8127024c0db412983d6063a049c0e3012503ee0158204817f0cd41078402812702fc23f4057811204a4049812b011e015c012822508fa03ea0ddc15f01de00ac16741a385a20bc20bdc16b0579033605980cc82630b8c098416b82f605ac0d1838482d709ac1c0413387260e0c0b583ba81e704cc0dd40cd819a03cc074417b863605ea088c29d057d01b6036812f0221068e0bd82e900bd054e127814b02a501d61198074833f068c0cf803c8477041c246417b86fe05ec1348380806700cc13841cd803202520e5c1b708c5052611d81cd039605241a4423b836a06dc1a4815103a108e611d82cd04720d240e6417b824205ec0ec83f282f705ec17d837b06fa08440f482b082f705ec1bf405580aa09720b8c171051d084e1a3820f04260f8a0dec297067906a61b2811f823e0d6a0c8c101020a00f208dc3410905014e1b7811b06b5010e07480ed0086042a020c053008105be010826282b7051418582c1058606a41214135843e125a01fc3df007e0fb2084c13502b5040e248843f01c606f2078c1490395001e018815f0206042422f809308f2067c09e816f0322001a022c04501e2042a039c04f00e5073e1148267048504fe0f982df027d06ee24281ba837f06dc0e741bb84da06ea0dec1bf037a003a0c9c29303261082025c01f015a))) (q (q (ReplayFast.packedGroup 5 0x3400880b90462065424c814b003a003a003c00700210076055832a80230bf4001827700120b8413f83d106ba05dc176814103c600441d782d907ba0074183820d05e607bc178401d83c61202008c37b00220d54184848106f1004616c82f3090e115c205400980220bf400182e104fe0f44004824b05da08cc0fd815500ad005617c824880230be40fe400580020fb2001c37f0003000c000838680070be417b8385002200140f982e105da0904001828304ca01bc156801504b20e0c0ed81bd052e082c1ab82f4802b08dc156825708410016002837d00270de422e837a800b00441708003048207dc17682f70506004c00882410006018c0fb82f705c20bb41418239051207440da8015000a032409c81130076061c066810b08e500560db8019002a03bc07680450101004e0d8810d0139004608f83650007004417d80010006004417b80130706041c07d83c5062a0f3c00e822b0536011c1aa832f038e037409584730106022c091820107790076105820f02060ef2009c10701d60d4c22280e7004a04bc00e823e8023000c0fe82f90042000c00983c3004603140ae827b045a05f4050801080470e0c1e6818d05ae11a4137827306b205a406e83190256022c1dd8133031e086a009c021005a05f4062822d014209ec0ae80030023008c0f6801301ae03640348011012900b60c6838104ce00a62178468804701cc020402180060d4c22280e7025a008400e814e804303140ae827b0046008200ec089066e00ac19c4013818a007400980d8803f007c05b8254804708dc0ea825e80430b84062823700a9007e07881dd02a2019c0e8401d809e0242001c0010006001e17c83868007000400182f7070d000e0008003003a0e1a001c0030282001c0c28483031200e40d38049043a094c239808b024a084c209400b841a0bca001c2fd003a000c17e83850016007c1c0822904ce073c1938323060a00841d48059090100860e78327060a0794240837a800f000c0038379028a0dda003c00700160e141c08267039e0c8c19d8202803f0e7c0e78321041a031a00ec1f3055a0c5c06780d101de01f404683028017057413d80c500ee0362003c2410006000401f8157034a066c0038281063a105a003c0010482000c0628007055a07e2003c1a502ae07640ae803f035e066c20a40038006090403240038006001c0fb828d0292038c1434003819a018c2138241000607dc017828d02ba0bdc17084550272059c16681b5036e069410c807b053e05e401582a501de03b40cb84348007018c21380010482002c10c802300060bf408380fb01d200740d080db036e109403c808f020e) (ReplayFast.packedGroup 4 0x400382ed03e606a2003c00500060bdc0008275000e00240b24005800209240018099000600141278205000a001c001800105ee112c006800b001e03d408580a9016a005c111400f8006001400382e105da07dc0dd400d80020bdc021400580060004006800f000e000c00082e105ee001400880f503c2042c25080350152009c019812702ea063410984108023001c1708001001e000c17b80050276029413e824d039603ba002c247008609f400280f5021603340548033038202d4081400582be03bc074802b01c60014199400f80060004005800d80be0a12005c2f705c200040218112800b05340aa80048013027c13a804301c605fa003c00103510016007806b04fa029408a400180020bdc02f80028003000400282f9000607f40f8806f015601d4003824a800b00040018005027e0bf2002c0010006001417e82e704fe0f4412582ed046607b400d815901f200640828095012e026a002c2fd0002000c0cc827f07a200140a98071089e04bc0578050800f0c0c06882ac800b0b9c0d881ed003d000600382fb000a001c083800102be0032000c00500020eac0b583bf05aa07a4175800b06850016002800705ee017a002c00705ee0012003c00304ee0024003800d00ba00440f3816b08da0d0c106818d034500460048003000e)) (q (ReplayFast.packedGroup 2 0x4741b2838700060dfc002826504f60e0414c8028800b00041b7811d070e014c17c837d000a07dc0f98012800b107419f838106f60a6413382110429000e000836f023a0e1c00182f906f9000e000836f023a0e1c08c836500a604fc1bd827f08ba0de40fb828d05960bb2000c001002a000c102800505ce) (ReplayFast.packedGroup 0 0x300020af41c3400385ee0e14000836f0232))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10316 : (runProg 5 (evenMask 217) (s10316,get4 s10316 0) p10316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h58 h63 h64 h82 h89 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u90 := (R (R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94) u122 122)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u78 := (R (R (R (R (R Z4940 u14 14) u26 26) u36 36) u90 90) u100 100)
  have u86 := (R (R (R (R (R Z5196 u22 22) u26 26) u36 36) u90 90) u100 100)
  have u93 := (R (R (R (R (R Z5328 u26 26) u29 29) u36 36) u90 90) u100 100)
  have good : Claims4 f s10316 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z2319 u46 46) u61 61),Z5794,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z598 u92 92),(R Z2713 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u86 Z1209 86),Z3335,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z1957,(R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100),Z1957,Z1957⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u71 Z748 71),Z2863,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z3775,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2071,(R (R Z5378 u26 26) u90 90),Z2071,Z2071⟩⟩,⟨⟨(R u71 Z362 71),Z2560,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z948,(R u57 Z2939 57),Z948,Z948⟩,⟨Z1712,Z3835,Z1712,Z1712⟩,⟨Z2131,(R (R Z5399 u26 26) u90 90),Z2131,Z2131⟩⟩,⟨⟨(R u78 Z477 78),Z2664,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u86 Z1053 86),(R u121 Z3048 121),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1765,(R (R Z4793 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2240,(R (R Z5672 u36 36) u100 100),Z2240,Z2240⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2346 u110 110) u125 125),Z5821,(R u65 Z31 65)⟩,⟨(R u93 (R u78 Z631 78) 93),(R (R Z2741 u54 54) u61 61),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u86 Z1224 86),Z3708,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u71 Z2007 71),(R (R Z5363 u26 26) u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R u86 Z289 86),(R u57 Z2509 57),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u78 Z795 78),(R Z2875 u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z3786,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2082 u100 100),(R (R Z5383 u26 26) u90 90),(R Z2082 u100 100),(R Z2082 u100 100)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2607 u118 118) u122 122),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z958,(R u121 Z2955 121),Z958,Z958⟩,⟨Z1743,Z3861,Z1743,Z1743⟩,⟨Z2177,(R (R Z5406 u26 26) u90 90),Z2177,Z2177⟩⟩,⟨⟨(R Z490 u90 90),Z2668,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u94 94) u118 118),Z3071,(R (R (R u86 (R Z1124 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u94 94) u118 118)⟩,⟨Z1871,(R (R Z5080 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2248,(R (R Z5693 u36 36) u100 100),Z2248,Z2248⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z2407 63),(R Z7487 u16 16),(R u65 Z62 65)⟩,⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z2767 u118 118) u125 125),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R (R Z1388 u89 89) u92 92),Z3733,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u71 Z2018 71),(R (R Z5368 u26 26) u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),(R u121 Z2538 121),(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨(R u1 Z819 1),(R (R (R Z2902 u24 24) u54 54) u64 64),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1604 u96 96) u127 127),Z3805,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2112 121),(R (R Z5388 u26 26) u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩⟩,⟨⟨(R u65 Z418 65),Z2634,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1006,(R u63 (R u57 Z3019 57) 63),Z1006,Z1006⟩,⟨Z1756,Z3880,Z1756,Z1756⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5412 u26 26) u90 90),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩⟩,⟨⟨Z535,Z2681,Z535,Z535⟩,⟨(R u71 Z1158 71),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1914,(R (R Z5317 u26 26) u90 90),Z1914,Z1914⟩,⟨Z2275,(R (R Z5699 u36 36) u100 100),Z2275,Z2275⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2448 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z736 71),(R u63 Z2830 63),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z3739,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2030,(R (R Z5374 u26 26) u90 90),Z2030,Z2030⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z2547 121),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z859 u82 82) u89 89),(R u128 Z2912 128),(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨(R u65 Z1695 65),Z3826,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2123 121),(R (R Z5393 u26 26) u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩,⟨⟨Z440,Z2649,Z440,Z440⟩,⟨(R (R Z1020 u82 82) u92 92),(R u63 (R u57 Z3030 57) 63),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z1760 u100 100),Z3885,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2236,(R (R Z5665 u36 36) u100 100),Z2236,Z2236⟩⟩,⟨⟨Z590,Z2699,Z590,Z590⟩,⟨(R u71 Z1167 71),(R u128 (R u126 Z3302 126) 128),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1922 u69 69),(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2289 u100 100),Z5779,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2320 u46 46) u61 61),Z5797,(R u65 Z21 65)⟩,⟨Z599,(R Z2715 u100 100),Z599,Z599⟩,⟨(R u86 Z1212 86),Z3559,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩⟩,⟨⟨Z247,(R (R (R Z2480 u16 16) u46 46) u64 64),Z247,Z247⟩,⟨(R u71 Z751 71),Z2864,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3776,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2072,(R (R Z5379 u26 26) u90 90),Z2072,Z2072⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z2581 u54 54) u58 58),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z950,(R u57 Z2940 57),Z950,Z950⟩,⟨Z1720,Z3858,Z1720,Z1720⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5400 u26 26) u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩⟩,⟨⟨(R u78 Z479 78),Z2665,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u93 (R u86 Z1054 86) 93),(R u121 Z3058 121),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z4794 u26 26) u90 90),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2242,(R (R Z5673 u36 36) u100 100),Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2401,Z5843,(R u65 Z32 65)⟩,⟨(R u93 (R u78 Z635 78) 93),(R (R Z2743 u54 54) u61 61),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R Z1233 u96 96),Z3710,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u71 Z2010 71),(R (R Z5364 u26 26) u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R u57 Z2512 57),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u78 Z797 78),(R Z2876 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z3789,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u57 Z2086 57),(R (R Z5384 u26 26) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨Z386,(R (R (R Z2608 u82 82) u118 118) u122 122),Z386,Z386⟩,⟨(R Z964 u67 67),(R u121 Z2956 121),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1744,Z3862,Z1744,Z1744⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5408 u26 26) u90 90),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩⟩,⟨⟨Z522,Z2671,Z522,Z522⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R Z3092 u58 58) u64 64),(R (R (R u86 Z1126 86) u94 94) u118 118),(R (R (R u86 Z1126 86) u94 94) u118 118)⟩,⟨Z1879,(R (R Z5081 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2254,(R (R Z5695 u36 36) u100 100),Z2254,Z2254⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z2413 63),(R (R Z7702 u24 24) u31 31),(R u65 Z63 65)⟩,⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z2770 u118 118) u125 125),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R (R Z1389 u89 89) u92 92),Z3735,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u71 Z2019 71),(R (R Z5370 u26 26) u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z2541 121),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z849 65),(R (R (R Z2904 u24 24) u54 54) u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z3806,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2115 121),(R (R Z5390 u26 26) u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u65 Z424 65),Z2635,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1015,(R u57 Z3020 57),Z1015,Z1015⟩,⟨Z1757,Z3881,Z1757,Z1757⟩,⟨Z2194,(R (R Z5413 u26 26) u90 90),Z2194,Z2194⟩⟩,⟨⟨(R Z541 u67 67),Z2693,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u71 Z1161 71),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1919 u69 69),(R (R Z5319 u26 26) u90 90),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2278,(R (R Z5700 u36 36) u100 100),Z2278,Z2278⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2450 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z739 71),(R u63 Z2836 63),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z3759,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2044,(R (R Z5375 u26 26) u90 90),Z2044,Z2044⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z2548 121),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z917,(R u128 Z2921 128),Z917,Z917⟩,⟨(R u65 Z1698 65),Z3827,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2125 121),(R (R Z5394 u26 26) u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩⟩,⟨⟨(R u78 Z467 78),Z2660,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1022 u82 82) u92 92),(R u63 (R u57 Z3031 57) 63),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R Z1761 u100 100),(R (R (R (R Z4787 u26 26) u36 36) u90 90) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2237,(R (R Z5668 u36 36) u100 100),Z2237,Z2237⟩⟩,⟨⟨(R Z595 u92 92),Z2701,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u71 Z1169 71),(R u128 (R u126 Z3304 126) 128),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1923 u69 69),(R (R (R (R Z5354 u26 26) u36 36) u90 90) u100 100),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2290 u100 100),Z5780,(R Z2290 u100 100),(R Z2290 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2344 u110 110) u125 125),Z5800,(R u65 Z22 65)⟩,⟨(R u93 (R u78 Z628 78) 93),(R Z2717 u100 100),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u86 Z1220 86),Z3675,(R u86 Z1220 86),(R u86 Z1220 86)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R u128 Z2499 128),(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨Z754,(R Z2872 u127 127),Z754,Z754⟩,⟨(R u93 Z1487 93),Z3778,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2077 u100 100),(R (R Z5380 u26 26) u90 90),(R Z2077 u100 100),(R Z2077 u100 100)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2582 u54 54) u58 58),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z952,(R u57 Z2945 57),Z952,Z952⟩,⟨Z1729,Z3859,Z1729,Z1729⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5401 u26 26) u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩⟩,⟨⟨Z481,Z2666,Z481,Z481⟩,⟨(R u86 Z1056 86),(R u121 Z3059 121),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R (R (R Z5076 u26 26) u36 36) u90 90) u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2243,(R (R Z5680 u36 36) u100 100),Z2243,Z2243⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2402,Z5844,(R u65 Z33 65)⟩,⟨(R u78 Z689 78),(R (R Z2744 u54 54) u61 61),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1256 u26 26) u29 29),Z3712,(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨(R u71 Z2013 71),(R (R Z5365 u26 26) u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩,⟨⟨(R u78 Z291 78),(R u57 Z2518 57),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z802,(R (R Z2899 u54 54) u64 64),Z802,Z802⟩,⟨(R u93 Z1590 93),Z3801,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2089 57),(R (R Z5385 u26 26) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z2611 u82 82) u118 118) u122 122),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z966 u67 67),(R u121 Z2961 121),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1746,Z3863,Z1746,Z1746⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5409 u26 26) u90 90),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩⟩,⟨⟨Z525,Z2677,Z525,Z525⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R Z3121 u92 92) u122 122),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z1899,(R (R Z5085 u26 26) u90 90),Z1899,Z1899⟩,⟨Z2271,(R (R Z5696 u36 36) u100 100),Z2271,Z2271⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2432,Z7808,(R u65 Z65 65)⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z2825,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R (R Z1390 u89 89) u92 92),Z3737,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u71 Z2021 71),(R (R Z5371 u26 26) u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z2542 121),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u65 Z853 65),(R u128 Z2909 128),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z3808,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2117 121),(R (R Z5391 u26 26) u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u65 Z428 65),Z2643,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R u57 Z3021 57),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1758,Z3882,Z1758,Z1758⟩,⟨Z2217,(R (R Z5661 u36 36) u100 100),Z2217,Z2217⟩⟩,⟨⟨Z579,Z2694,Z579,Z579⟩,⟨(R u71 Z1163 71),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1920 u69 69),(R (R Z5325 u26 26) u90 90),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2281,(R (R Z5702 u36 36) u100 100),Z2281,Z2281⟩⟩⟩,⟨⟨⟨Z181,(R Z2452 u127 127),Z181,Z181⟩,⟨(R u71 Z742 71),Z2854,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3762,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2058,(R (R Z5376 u26 26) u90 90),Z2058,Z2058⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u121 Z2550 121),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z945,(R u128 Z2924 128),Z945,Z945⟩,⟨(R u65 Z1703 65),Z3829,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2126 121),(R (R Z5395 u26 26) u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨Z470,Z2662,Z470,Z470⟩,⟨Z1023,(R u121 Z3046 121),Z1023,Z1023⟩,⟨(R Z1762 u100 100),(R (R Z4788 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2238,(R (R Z5669 u36 36) u100 100),Z2238,Z2238⟩⟩,⟨⟨(R Z596 u92 92),Z2705,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u71 Z1172 71),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2293 u100 100),Z5783,(R Z2293 u100 100),(R Z2293 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2345 u110 110) u125 125),Z5818,(R u65 Z23 65)⟩,⟨(R u78 Z629 78),(R (R Z2740 u54 54) u61 61),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u86 Z1221 86),Z3707,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩⟩,⟨⟨(R u78 Z288 78),(R Z2502 u110 110),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u78 Z785 78),(R Z2873 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z3782,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2081 u100 100),(R (R Z5382 u26 26) u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩⟩,⟨⟨(R u71 Z369 71),Z2589,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z954,(R (R (R u57 Z2948 57) u58 58) u61 61),Z954,Z954⟩,⟨Z1732,Z3860,Z1732,Z1732⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5405 u26 26) u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩⟩,⟨⟨(R u78 Z484 78),Z2667,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R u121 Z3060 121),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5078 u26 26) u90 90),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2245,(R (R Z5691 u36 36) u100 100),Z2245,Z2245⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u63 Z2404 63),Z5847,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R Z2766 u118 118) u125 125),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1341,Z3713,Z1341,Z1341⟩,⟨(R u71 Z2016 71),(R (R Z5366 u26 26) u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u86 Z292 86),(R u121 Z2535 121),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z809 u96 96),(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u93 Z1591 93),Z3803,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2095 57),(R (R Z5387 u26 26) u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z2612 u82 82) u118 118) u122 122),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1003,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z1003,Z1003⟩,⟨Z1755,Z3875,Z1755,Z1755⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5410 u26 26) u90 90),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩⟩,⟨⟨Z529,Z2679,Z529,Z529⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u94 94) u118 118),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R u86 (R Z1128 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u94 94) u118 118)⟩,⟨Z1900,(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100),Z1900,Z1900⟩,⟨Z2272,(R (R Z5698 u36 36) u100 100),Z2272,Z2272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2434,Z7810,(R u65 Z66 65)⟩,⟨(R u71 Z733 71),(R u63 Z2827 63),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1391 u89 89) u92 92),Z3738,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2024,(R (R Z5373 u26 26) u90 90),Z2024,Z2024⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z2544 121),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z856 65),Z2911,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z3823,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2119 121),(R (R Z5392 u26 26) u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R Z436 u89 89),Z2646,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1018 u82 82) u92 92),(R u63 (R u57 Z3029 57) 63),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R Z1759 u100 100),Z3884,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2223,(R (R Z5663 u36 36) u100 100),Z2223,Z2223⟩⟩,⟨⟨Z581,Z2696,Z581,Z581⟩,⟨(R u71 Z1165 71),(R u128 (R u126 Z3301 126) 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1921 u69 69),(R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2284,(R (R Z5705 u36 36) u100 100),Z2284,Z2284⟩⟩⟩,⟨⟨⟨Z184,(R (R (R Z2477 u16 16) u46 46) u64 64),Z184,Z184⟩,⟨(R u71 Z745 71),Z2855,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z3763,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2059,(R (R Z5377 u26 26) u90 90),Z2059,Z2059⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z2551 121),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z947,(R Z2927 u118 118),Z947,Z947⟩,⟨(R u65 Z1704 65),Z3830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2128 121),(R (R Z5397 u26 26) u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u78 Z473 78),Z2663,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R u121 Z3047 121),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨(R Z1764 u100 100),(R (R Z4792 u26 26) u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2239,(R (R Z5670 u36 36) u100 100),Z2239,Z2239⟩⟩,⟨⟨(R Z597 u92 92),Z2707,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u71 Z1175 71),Z3323,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1954,(R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100),Z1954,Z1954⟩,⟨(R (R Z2316 u46 46) u61 61),Z5791,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10316 ok10316)
