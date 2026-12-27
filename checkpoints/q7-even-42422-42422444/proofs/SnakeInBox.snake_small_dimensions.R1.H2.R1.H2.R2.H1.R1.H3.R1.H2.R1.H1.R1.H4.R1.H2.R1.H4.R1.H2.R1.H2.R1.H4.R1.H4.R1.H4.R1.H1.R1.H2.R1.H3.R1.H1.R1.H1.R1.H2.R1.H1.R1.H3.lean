import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 837764095804915756) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768159698950) (lf 1103463281961631756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 109412288167125515646877738)) (node (node (lf 112710479093893) (lf 1008898681950502936) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267569981440010) (lf 8486457135990288580660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174915729) (lf 7969687075554907602964) (lf 16174915729) (lf 16174915729)) (lf 2040053)) (node (node (lf 954848892909928580) (lf 123152416636952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855234388183685070992) (lf 9150666026733141884986) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 66526963769429) (lf 3227907)) (node (node (lf 8117414157133615890572) (lf 1080949679992815644) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 8855464088253328293964) (lf 4094074909) (lf 4094074909)) (lf 6913040483) (lf 3309887))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 8412634126500250615852) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564237449) (lf 5534689829625983565832) (lf 14564237449) (lf 14564237449)) (lf 15906676909)) (node (node (lf 1302673) (lf 98962086723608) (lf 1302673) (lf 1302673)) (node (lf 33538393350157) (lf 125356540198966) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134467) (lf 7969786161343779700768) (lf 14430134467) (lf 14430134467)) (lf 2023639)) (node (node (lf 963870385950048390) (lf 7527046286976412385308) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 134152566636692) (lf 131955623329876) (lf 134152566636692) (lf 134152566636692)) (lf 52232909840411) (lf 3293455)) (node (node (lf 10671579287) (lf 8486313014205142695976) (lf 10671579287) (lf 10671579287)) (node (lf 12819325111) (lf 1117009263874228308) (lf 12819325111) (lf 12819325111)) (lf 130307497681093) (lf 3490125))) (node (node (node (lf 13221601413) (lf 12214919222) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 8412724198492798189612) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 747672311913824264) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1080995317645164718)) (node (node (lf 11879456909) (lf 102261695397912) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1116992771199811638) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 792726999885283370) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1007709)) (node (node (lf 5972893705) (lf 8264979100320919928860) (lf 5972893705) (lf 5972893705)) (node (lf 135252682399910) (lf 126458870415456) (lf 135252682399910) (lf 135252682399910)) (lf 6241755165) (lf 3227941)) (node (node (lf 123705863938193) (lf 131952670539816) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 8855446079352376918102) (lf 14161633475) (lf 14161633475)) (lf 108203214782563847118798886) (lf 3277151))) (node (node (node (lf 9740061023700435124228) (lf 1117010364392734806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 102266661453876) (lf 7046766601) (lf 7046766601)) (node (lf 14966972619) (lf 7969660049559096819724) (lf 14966972619) (lf 14966972619)) (lf 1007715)) (node (node (lf 14161240211) (lf 963886874261880856) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 918836585679126586) (lf 16040452267) (lf 16040452267)) (lf 122609976631447) (lf 17248805055)) (node (node (lf 18143888236565) (lf 7822338307344378200092) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8486457149184428113996) (lf 34638576050203) (lf 34638576050203)) (lf 15101321375) (lf 3309873)) (node (node (lf 1351717) (lf 9150620980841263448104) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 131948912394330) (lf 14295867589) (lf 14295867589)) (lf 57731273498665) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843527) (lf 882782501033508876) (lf 15503843527) (lf 15503843527)) (lf 7315742797)) (node (node (lf 918828891648401540) (lf 11543085080) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266259734699) (lf 98963160776756) (lf 102266259734699) (lf 102266259734699)) (node (lf 16175079569) (lf 720658410730946582) (lf 16175079569) (lf 16175079569)) (lf 2023543)) (node (node (lf 1237015) (lf 1080989262411497496) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (lf 123709622509781) (lf 3482023)) (node (node (lf 4228128799) (lf 8855446047466539712540) (lf 4228128799) (lf 4228128799)) (node (lf 12685107357) (lf 9150621000632472748108) (lf 12685107357) (lf 12685107357)) (lf 15369789635) (lf 3195205))) (node (node (node (lf 873787397950718084) (lf 196615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 8265096202707324796972) (lf 127005875314855) (lf 127005875314855)) (node (lf 58829040083011) (lf 7969669054559328321544) (lf 58829040083011) (lf 58829040083011)) (lf 62129856929895)) (node (node (lf 1433735) (lf 1080962874132037656) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 136351656640566) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995510293) (lf 6494001601647080685604) (lf 51132995510293) (lf 51132995510293)) (lf 16577650871)) (node (node (lf 18143619768329) (lf 774704904928591900) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309031) (lf 125358687682646) (lf 4228309031) (lf 4228309031)) (lf 104576584825608357357895706) (lf 3277079)) (node (node (lf 14966579351) (lf 9150404808059149271080) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 8855446078252865290324) (lf 12819292319) (lf 12819292319)) (lf 1099008066820260036) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 14362402902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751782921) (lf 1026915280154820652) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 972852293282758664) (lf 1695823) (lf 1695823)) (lf 13577312605488510992432)) (node (node (lf 1187977) (lf 14362001432) (lf 1187977) (lf 1187977)) (node (lf 3154468903) (lf 1080963973644107830) (lf 3154468903) (lf 3154468903)) (lf 52232775720983) (lf 2105589)) (node (node (lf 50031738724379) (lf 8855274910680699322396) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421721) (lf 126459138850916) (lf 3691421721) (lf 3691421721)) (lf 14832804045) (lf 3260711)) (node (node (lf 123156108116112) (lf 8265096200508301541416) (lf 123156108116112) (lf 123156108116112)) (node (lf 55530505150531) (lf 9150611998930776129622) (lf 55530505150531) (lf 55530505150531)) (lf 135805726941383) (lf 3490145))) (node (node (node (lf 11342585993) (lf 1117015861950873696) (lf 11342585993) (lf 11342585993)) (node (lf 97318121808009) (lf 117659824472116) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040845519) (lf 6493929530858903093260) (lf 16040845519) (lf 16040845519)) (lf 111830139851395718072385586)) (node (node (lf 46731190542357) (lf 116555346771992) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 954865382698156090) (lf 1450033) (lf 1450033)) (lf 8191327264458147414166) (lf 140753999085758)) (node (node (lf 33537319477269) (lf 918820093004709916) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178115550791936065562) (lf 1008918473160212556) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1843297) (lf 3522869)) (node (node (lf 55528894308389) (lf 7527082324569524437036) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295801989) (lf 9150612004428334268512) (lf 14295801989) (lf 14295801989)) (lf 66528037642341) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 125355869110316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630405) (lf 87969185464352) (lf 1630405) (lf 1630405)) (lf 7584194605)) (node (node (lf 385041) (lf 1008900880973791256) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1116991671688314932) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1071939182069088278) (lf 6107603027) (lf 6107603027)) (lf 7986798679)) (node (node (lf 84023517546404981246148614) (lf 136347495776280) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661834789) (lf 131955086458956) (lf 33538661834789) (lf 33538661834789)) (lf 136904298930391) (lf 3227913)) (node (node (lf 6375596059) (lf 9150620974244193681436) (lf 6375596059) (lf 6375596059)) (node (lf 851282596235411612) (lf 8265105231896812109908) (lf 851282596235411612) (lf 851282596235411612)) (lf 1035953273856082082) (lf 3260743))) (node (node (node (lf 2483134469) (lf 117656804573208) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 8855392013067104190508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113263389532354) (lf 720650714149552136) (lf 113263389532354) (lf 113263389532354)) (lf 13503521126143666798638)) (node (node (lf 1695919) (lf 954863182198259736) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 8265096208204882935862) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400518164) (lf 765702103586127908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153058410315284696)) (node (node (lf 48929945346057) (lf 8486313007608072929308) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 136353804124246) (lf 30239992635415) (lf 30239992635415)) (lf 6241869909) (lf 3277083)) (node (node (lf 53328528793625) (lf 112161460944936) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033746499) (lf 1035944469642133588) (lf 5033746499) (lf 5033746499)) (lf 1099008066820014244) (lf 3408215))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 9150620983040286703660) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 6051198665889813790732) (lf 6375989319) (lf 6375989319)) (lf 1153054011731837104)) (node (node (lf 1204243) (lf 15435874328) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 117660227125306) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151126) (lf 2007229)) (node (node (lf 102815008792731) (lf 117658213859356) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623129) (lf 15435907174) (lf 8120623129) (lf 8120623129)) (lf 1826911) (lf 3244331)) (node (node (lf 2886000675) (lf 9150548923247225389096) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 1035951066443415642) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1108016365720846534) (lf 3391845))) (node (node (node (lf 352267) (lf 1035913683047514136) (lf 352267) (lf 352267)) (node (lf 96768366002312) (lf 126455917625396) (lf 96768366002312) (lf 96768366002312)) (node (lf 1843407) (lf 738667311682322444) (lf 1843407) (lf 1843407)) (lf 2023651)) (node (node (lf 99516339626131) (lf 1026938369496236056) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124826914795094032) (lf 102261695660090) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 9076798001593970114710) (lf 2105585)) (node (node (lf 86322065875085) (lf 8265096193911231774748) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222637210) (lf 1080976068271882316) (lf 104466222637210) (lf 104466222637210)) (lf 1585320401457348640) (lf 3391803)) (node (node (lf 95119098552483) (lf 100067101294636) (lf 95119098552483) (lf 95119098552483)) (node (lf 125908377182341) (lf 9150621013826612281444) (lf 125908377182341) (lf 125908377182341)) (lf 13282160193960349040680) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 136350985551916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630345) (lf 5460866824533992112136) (lf 1630345) (lf 1630345)) (lf 16175177957)) (node (node (lf 647199) (lf 837768490630152216) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 116560447045686) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 6494001599448057430048) (lf 6107586579) (lf 6107586579)) (lf 16712130791)) (node (node (lf 118209782145171) (lf 92369446043676) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 123159530176596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16711885013) (lf 3162383)) (node (node (lf 10805829787) (lf 8412490009113151242280) (lf 10805829787) (lf 10805829787)) (node (lf 1432179319744348190) (lf 1008922871206723668) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 107598678076773038304280644) (lf 3342667))) (node (node (node (lf 11074084997) (lf 11275395112) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 1026915279752085548) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 7969732104954111623176) (lf 1679437) (lf 1679437)) (lf 16175194319)) (node (node (lf 3288473609) (lf 1116992771199516696) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 8486466144289054965814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117112149942421) (lf 792724800862027814) (lf 117112149942421) (lf 117112149942421)) (lf 140754200461528)) (node (node (lf 5972893717) (lf 8264961085922410414108) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 868442) (lf 135802505322663) (lf 135802505322663)) (lf 6510321741) (lf 3178785)) (node (node (lf 10625473221738958618640) (lf 123156577386536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15235326147) (lf 1117009263874359380) (lf 15235326147) (lf 15235326147)) (lf 57731273252903) (lf 3391835))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 100067638165556) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695943) (lf 7010429357724455305228) (lf 1695943) (lf 1695943)) (lf 1007735)) (node (node (lf 10403094675) (lf 963882476215304216) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 12483117114) (lf 12819243183) (lf 12819243183)) (lf 122610110881943) (lf 1153055660864929980)) (node (node (lf 86871888846994) (lf 126454307012636) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120508441) (lf 16643981418) (lf 8120508441) (lf 8120508441)) (lf 53332690001999) (lf 3178801)) (node (node (lf 11476983971) (lf 8486529186987256873000) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 1117018059967332442) (lf 14295802051) (lf 14295802051)) (lf 1108016365720617126) (lf 3424615))) (node (node (node (lf 95118293082253) (lf 819747494782369816) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831894059) (lf 918833286070501428) (lf 58827831894059) (lf 58827831894059)) (node (lf 1974477) (lf 792710507210866700) (lf 1974477) (lf 1974477)) (lf 991349)) (node (node (lf 117108525670533) (lf 131948912263192) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030833321) (lf 8855464078357723643962) (lf 132503030833321) (lf 132503030833321)) (lf 48934106603545) (lf 17248952545)) (node (node (lf 8117288054694580748428) (lf 8855392004271011168284) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124085) (lf 1008918473831350348) (lf 4094124085) (lf 4094124085)) (lf 15101321377) (lf 3522875)) (node (node (lf 125905692565667) (lf 9150404810258172526636) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027664488512300269574) (lf 1117019159479009382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 61030076604459) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 8855274919476792344620) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430036163) (lf 666609718919331852) (lf 14430036163) (lf 14430036163)) (lf 1941613)) (node (node (lf 112711552966797) (lf 1026913080728420376) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 954862084163272756) (lf 102816082649251) (lf 102816082649251)) (node (lf 1974497) (lf 7969714097152671875092) (lf 1974497) (lf 1974497)) (lf 2007269)) (node (node (lf 954862087519248530) (lf 1080987063388209176) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1080961229026328720) (lf 116561923440716) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 53332287332377) (lf 3252619)) (node (node (lf 1302559) (lf 1116978477548650524) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 9150611993433217990732) (lf 4094009373) (lf 4094009373)) (lf 7181475939) (lf 3350935))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 918828889097732140) (lf 127004935774371) (lf 127004935774371)) (node (lf 1777801) (lf 5903624711100845686792) (lf 1777801) (lf 1777801)) (lf 15906480301)) (node (node (lf 1433745) (lf 1008905279020367896) (lf 1433745) (lf 1433745)) (node (lf 33538124849165) (lf 126456051843126) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 792721502327144480) (lf 14430134419) (lf 14430134419)) (lf 2023607)) (node (node (lf 963870386419851398) (lf 774704903854850076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1098981675319459988) (lf 136353669906516) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 50033349713947) (lf 3326223)) (node (node (lf 12819095707) (lf 8855247895680004816936) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 8412724220483030745172) (lf 12819325103) (lf 12819325103)) (lf 130307497681061) (lf 3375445))) (node (node (node (lf 11074183301) (lf 12214255627) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 1008900881645305900) (lf 3288670247) (lf 3288670247)) (node (lf 13758980293) (lf 6494019600652427411464) (lf 13758980293) (lf 13758980293)) (lf 1974385)) (node (node (lf 1187981) (lf 1116994970222805016) (lf 1187981) (lf 1187981)) (node (lf 3288719399) (lf 1008906379203444790) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 972870984980430890) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 892989)) (node (node (lf 1269787) (lf 8412553052910864777244) (lf 1269787) (lf 1269787)) (node (lf 135252682399894) (lf 15033253984) (lf 135252682399894) (lf 135252682399894)) (lf 15101305045) (lf 3162407)) (node (node (lf 88521290514576) (lf 136350717116456) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235375299) (lf 9150593984532266614870) (lf 15235375299) (lf 15235375299)) (lf 131407143526599) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 131948912263175) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824421) (lf 9150422829054728552500) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714443) (lf 8191020978444014092300) (lf 16040714443) (lf 16040714443)) (lf 1007699)) (node (node (lf 945840594210685075) (lf 1008922871206674456) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12819226791) (lf 7896161328929044070458) (lf 12819226791) (lf 12819226791)) (lf 118211661586583) (lf 16577847519)) (node (node (lf 18143888236557) (lf 918820091930968092) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 954875278302806092) (lf 32439015923739) (lf 32439015923739)) (lf 14967038159) (lf 3375413)) (node (node (lf 29140078338083) (lf 1116985074618548264) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369609413) (lf 136347495776346) (lf 15369609413) (lf 15369609413)) (lf 66528037642343) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 76974069186572) (lf 15503909063) (lf 15503909063)) (lf 7315742765)) (node (node (lf 918828892453732493) (lf 954857684640038936) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102266125508770) (lf 1116991671688183860) (lf 102266125508770) (lf 102266125508770)) (node (lf 1080987069697327248) (lf 7231916392896497319958) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 8121147495)) (node (node (lf 47832447000599) (lf 1117018059967332376) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 125358016593996) (lf 3959857203) (lf 3959857203)) (lf 14564384981) (lf 3514795)) (node (node (lf 6375612447) (lf 9150593952646429409308) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 1080976068272013388) (lf 12685058221) (lf 12685058221)) (lf 15369789603) (lf 3162439))) (node (node (node (lf 1089541) (lf 1105944) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 8412670155297269645356) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 675614717875765256) (lf 58829979623499) (lf 58829979623499)) (lf 62129856897103)) (node (node (lf 1695879) (lf 1116991671687872536) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 8265060179407863906358) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400632900) (lf 7969741127546529169444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929)) (node (node (lf 2214797335) (lf 8855211860285916020764) (lf 2214797335) (lf 2214797335)) (node (lf 4228309015) (lf 126458199326806) (lf 4228309015) (lf 4228309015)) (lf 104576584816600607743361050) (lf 3293463)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 9150593983432754987092) (lf 860289795624386718) (lf 860289795624386718)) (lf 1099008066820260004) (lf 3490133))) (node (node (node (lf 73735) (lf 1106010) (lf 73735) (lf 73735)) (node (lf 7046766631) (lf 8855464070661142249516) (lf 7046766631) (lf 7046766631)) (node (lf 5302214727) (lf 5534689831825006821388) (lf 5302214727) (lf 5302214727)) (lf 1657386792662171696)) (node (node (lf 11879587985) (lf 737304) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 1116992771199942710) (lf 4228243499) (lf 4228243499)) (lf 48934106488855) (lf 2105581)) (node (node (lf 85231410240267290920763402) (lf 9150422815860589019164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623157) (lf 15301689444) (lf 8120623157) (lf 8120623157)) (lf 14832803997) (lf 3309863)) (node (node (lf 1335331) (lf 8412670153098246389800) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1117010363385987158) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941351) (lf 3514795))) (node (node (node (lf 756683911430455428) (lf 131950455947370) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768366002340) (lf 12080332852) (lf 96768366002340) (lf 96768366002340)) (node (lf 1695949) (lf 7969687071156861091852) (lf 1695949) (lf 1695949)) (lf 2023669)) (node (node (lf 46732801155093) (lf 1080980466318344216) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 9150539925943575281722) (lf 62125695672361) (lf 62125695672361)) (lf 9076798002144061571222) (lf 140753998954686)) (node (node (lf 85837127663781805736280084) (lf 8855355975473992138780) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105016045559979) (lf 1026932871938129996) (lf 105016045559979) (lf 105016045559979)) (lf 53332690018337) (lf 3277113)) (node (node (lf 29140078338053) (lf 810742498040643628) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543813) (lf 9150621011627589025888) (lf 15369543813) (lf 15369543813)) (lf 62129454227497) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 126455380754476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564253893) (lf 972870985852846122) (lf 14564253893) (lf 14564253893)) (lf 7315693645)) (node (node (lf 647185) (lf 1026915279751708696) (lf 647185) (lf 647185)) (node (lf 33538393350187) (lf 102266795671606) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 7969714100451206758426) (lf 6107619411) (lf 6107619411)) (lf 7986798647)) (node (node (lf 84023517546408279848181766) (lf 1117024657037197336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094074917) (lf 136353133035596) (lf 4094074917) (lf 4094074917)) (lf 16711885015) (lf 3260681)) (node (node (lf 4228112407) (lf 9150666010240467468316) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8486466160781729382484) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3293511))) (node (node (node (lf 4630814725) (lf 9060433944) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 9150539918246993887276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113263389532354) (lf 6125057697579801018376) (lf 113263389532354) (lf 113263389532354)) (lf 13503521126143398363182)) (node (node (lf 927837191354318982) (lf 1008906378532012056) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 6936768500368374268044) (lf 8412670160794827784246) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510599237843) (lf 7969786163542802956324) (lf 121510599237843) (lf 121510599237843)) (lf 140754200477940)) (node (node (lf 5972893719) (lf 810733701947621404) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 15033172058) (lf 34638307581975) (lf 34638307581975)) (lf 6241869901) (lf 3440925)) (node (node (lf 53328528777241) (lf 116559507521576) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277955) (lf 8855473099850629562452) (lf 13356277955) (lf 13356277955)) (lf 1892455) (lf 3424599))) (node (node (node (lf 1122439) (lf 1106026) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 1080958476085968940) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 6124985642184786214924) (lf 7449731143) (lf 7449731143)) (lf 974965)) (node (node (lf 1543675923) (lf 868376) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 119311441748167) (lf 1941725)) (node (node (lf 102814874558611) (lf 10469720092) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557105689) (lf 131956831289446) (lf 3557105689) (lf 3557105689)) (lf 53332690034775) (lf 3309867)) (node (node (lf 11208532131) (lf 1026913080728829992) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 123152416637018) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1108016365720846502) (lf 3424613))) (node (node (node (lf 614411) (lf 85769020735512) (lf 614411) (lf 614411)) (node (lf 96768365985928) (lf 12080463924) (lf 96768365985928) (lf 96768365985928)) (node (lf 1974479) (lf 7969759128750899150860) (lf 1974479) (lf 1974479)) (lf 2023635)) (node (node (lf 117108525670547) (lf 117654858416152) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524526761) (lf 1116994970223067194) (lf 97318524526761) (lf 97318524526761)) (lf 1777753) (lf 2105569)) (node (node (lf 121506572230805) (lf 8412670146501176623132) (lf 121506572230805) (lf 121506572230805)) (node (lf 103366643761306) (lf 1117004865827717196) (lf 103366643761306) (lf 103366643761306)) (lf 1585320401323098144) (lf 3440955)) (node (node (lf 99517145063587) (lf 8412535047308448284716) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670172895966150788) (lf 1080989262411546724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282196222757368004648) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 7822338316140471222316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564253833) (lf 6051162634893771505672) (lf 14564253833) (lf 14564253833)) (lf 16175177933)) (node (node (lf 647215) (lf 12080021528) (lf 647215) (lf 647215)) (node (lf 33538124898317) (lf 117659958689846) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430150867) (lf 747685506053357600) (lf 14430150867) (lf 14430150867)) (lf 16712130775)) (node (node (lf 118209782210711) (lf 8412471988117571960860) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 125358553464916) (lf 103915996881045) (lf 103915996881045)) (lf 16711950553) (lf 3211535)) (node (node (lf 10805829783) (lf 8486276985408123666472) (lf 10805829783) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 1035944469373599828) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 107598678076773038304280612) (lf 3375437))) (node (node (node (lf 13221568645) (lf 1080956277062172683) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 94565114265644) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 738665112659066888) (lf 42336231399437) (lf 42336231399437)) (lf 16175194287)) (node (node (lf 3288604689) (lf 12482723864) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 9150548930943806783542) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 972868785957175334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007723)) (node (node (lf 2214797321) (lf 8412535038512355262492) (lf 2214797321) (lf 2214797321)) (node (lf 135802505322647) (lf 16107044954) (lf 135802505322647) (lf 135802505322647)) (lf 6510321693) (lf 3244321)) (node (node (lf 10625756950164884652048) (lf 125355600674856) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (lf 56631493189671) (lf 3440987))) (node (node (node (lf 1122313) (lf 16643981323) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 7896026217641687826484) (lf 3288670217) (lf 3288670217)) (node (lf 1827023) (lf 7231790286609372577804) (lf 1827023) (lf 1827023)) (lf 974947)) (node (node (lf 14161191059) (lf 112156226453528) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 131953878499386) (lf 16040468655) (lf 16040468655)) (lf 135804250415303) (lf 17249001711)) (node (node (lf 102265185861787) (lf 10469851164) (lf 102265185861787) (lf 102265185861787)) (node (lf 1405189058061467672) (lf 136355548954736) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 12913148743045081579550) (lf 3211569)) (node (node (lf 15235080355) (lf 8855464068462118993960) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 126450951569498) (lf 15369543875) (lf 15369543875)) (lf 9076870067985174806694) (lf 3178857))) (node (node (node (lf 112710479126669) (lf 837761893560287256) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831861283) (lf 918833287144243252) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679505) (lf 972854492306014220) (lf 1679505) (lf 1679505)) (lf 958565)) (node (node (lf 117110136348821) (lf 136347495645208) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030800529) (lf 9150611983537613340730) (lf 132503030800529) (lf 132503030800529)) (lf 66526963769431) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 9150539909450900865052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124077) (lf 8855446073854818779212) (lf 4094124077) (lf 4094124077)) (lf 15101272225) (lf 3162431)) (node (node (lf 125906229436579) (lf 102266124582956) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 9150666050922397696102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 109412288176133265261609034) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 125906229469349) (lf 9150422824656682041388) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503777987) (lf 720652914045222924) (lf 15503777987) (lf 15503777987)) (lf 7584194667)) (node (node (lf 774704907479523460) (lf 1116985074618007576) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 837765199746654370) (lf 9150539922645040398388) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1843345) (lf 7969786154746709934100) (lf 1843345) (lf 1843345)) (lf 2007253)) (node (node (lf 954862087049461892) (lf 1117015860944044056) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1080961229026295952) (lf 117661435084876) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 66526426865689) (lf 3293443)) (node (node (lf 2214846491) (lf 8412724189696705167388) (lf 2214846491) (lf 2214846491)) (node (lf 12685107381) (lf 1035940071595622476) (lf 12685107381) (lf 12685107381)) (lf 7181492323) (lf 3547567))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 8855355984270085161004) (lf 100617059377319) (lf 100617059377319)) (node (lf 118760544960648) (lf 7969660047360073564168) (lf 118760544960648) (lf 118760544960648)) (lf 1080994217999302828)) (node (node (lf 1695889) (lf 1035926877187244056) (lf 1695889) (lf 1695889)) (node (lf 90673421238059478307651620) (lf 12214681654) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 963886882651390098) (lf 7969903254934091546656) (lf 963886882651390098) (lf 963886882651390098)) (lf 16577781975)) (node (node (lf 7896026205551422750854) (lf 8412490002516081475612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 14362034262) (lf 1499191) (lf 1499191)) (lf 104576584825608357357961290) (lf 3162391)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 8486511196778003169364) (lf 12819325087) (lf 12819325087)) (lf 125909316706469) (lf 3391829))) (node (node (node (lf 13221666949) (lf 1008906381149601846) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 8855446056262632734764) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 7969786148149640167432) (lf 13758931085) (lf 13758931085)) (lf 62129856913457)) (node (node (lf 10805715081) (lf 13690830872) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1026920777712959542) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 909823888732012592) (lf 1761367) (lf 1761367)) (lf 761917)) (node (node (lf 32437673631771) (lf 8486340029205837201436) (lf 32437673631771) (lf 32437673631771)) (node (lf 135252212498582) (lf 131956428636256) (lf 135252212498582) (lf 135252212498582)) (lf 15101305037) (lf 3211559)) (node (node (lf 123156108132508) (lf 9150503887250951602216) (lf 123156108132508) (lf 123156108132508)) (node (lf 8338874188302428700867) (lf 8486529212276024311894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526567) (lf 3375457))) (node (node (node (lf 9740061028098951421958) (lf 131950455947354) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 92919941079177) (lf 112162266251316) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972615) (lf 666609717644263436) (lf 14966972615) (lf 14966972615)) (lf 811091)) (node (node (lf 1220629) (lf 1026937269984591896) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 954865381624414266) (lf 16040452263) (lf 16040452263)) (lf 122609976533143) (lf 16040845503)) (node (node (lf 15944730714125) (lf 8265060165114212745244) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 8855392030659290234956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967038111) (lf 3424565)) (node (node (lf 55528894275619) (lf 9150666016837537234984) (lf 55528894275619) (lf 55528894275619)) (node (lf 13758931077) (lf 1117024657037197402) (lf 13758931077) (lf 13758931077)) (lf 62129454243881) (lf 3441003)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 125906229436549) (lf 11543461932) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044291) (lf 909809595953266710) (lf 127008023044291) (lf 127008023044291)) (lf 7584194661)) (node (node (lf 918828892453707908) (lf 963864884028997656) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102266259726498) (lf 9150593965840568942644) (lf 102266259726498) (lf 102266259726498)) (node (lf 1728595) (lf 7453277321781414592534) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 84022336846697872777953286) (lf 1117019159478976536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (lf 136903762043093) (lf 3178761)) (node (node (lf 2080595991) (lf 8855464061865049227292) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 1117004865827848268) (lf 12685058205) (lf 12685058205)) (lf 15504007363) (lf 3211591))) (node (node (node (lf 2483101701) (lf 196619) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 8486457131592242069548) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 6125039683181291503624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856897071)) (node (node (lf 1433759) (lf 12214255640) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 9150503894947532996662) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 747687705076613156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121032793)) (node (node (lf 48930482233367) (lf 9150359765465805717532) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691307031) (lf 14362165334) (lf 3691307031) (lf 3691307031)) (lf 1810525) (lf 3326231)) (node (node (lf 1318945) (lf 837761896781660200) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8855464092651374805076) (lf 4765294659) (lf 4765294659)) (lf 1099004218327990436) (lf 3539285))) (node (node (node (lf 188423) (lf 15033491552) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 9150611975841031946284) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 5682263784414951669772) (lf 6375989323) (lf 6375989323)) (lf 1657386792527921200)) (node (node (lf 1319057) (lf 15033171992) (lf 1319057) (lf 1319057)) (node (lf 7449468971) (lf 112162668904506) (lf 7449468971) (lf 7449468971)) (lf 52232641470535) (lf 2105565)) (node (node (lf 85232590831888008332066826) (lf 112160655638556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3691323417) (lf 131956697071716) (lf 3691323417) (lf 3691323417)) (lf 14832738461) (lf 3326247)) (node (node (lf 2617548835) (lf 9150539916047970631720) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128261) (lf 9150666042126304673878) (lf 46734412128261) (lf 46734412128261)) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 106507) (lf 10469212184) (lf 106507) (lf 106507)) (node (lf 792726454291169416) (lf 123157382692916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101190349) (lf 7969714092754625363980) (lf 15101190349) (lf 15101190349)) (lf 2007267)) (node (node (lf 46731190509573) (lf 1117009263874179096) (lf 46731190509573) (lf 46731190509573)) (node (lf 11215841098488869093392) (lf 963872580879171642) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9076770979996205891734) (lf 135255903944894)) (node (node (lf 85837127663780156267462668) (lf 9150503880653881835548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911211163) (lf 1035940071327088716) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401457348696) (lf 3309881)) (node (node (lf 55528894341157) (lf 8855247897879028072492) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 9150666047623862812768) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738601) (lf 3244399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 11543593004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277897) (lf 972874284387729456) (lf 13356277897) (lf 13356277897)) (lf 7315693613)) (node (node (lf 253963) (lf 1080958476085461016) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 8855274924974350483510) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 7969786158045244817434) (lf 5839151171) (lf 5839151171)) (lf 7986667575)) (node (node (lf 84023517546408279781031942) (lf 6346436651858344083484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074901) (lf 117661971955796) (lf 4094074901) (lf 4094074901)) (lf 15101272277) (lf 3293449)) (node (node (lf 6375596055) (lf 6862963506918730334248) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 8855401042256591503444) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 57731139018789) (lf 3342663))) (node (node (node (lf 9463472261) (lf 126452897726488) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707362447494) (lf 8265105209906579554348) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13826097355) (lf 6272631650169745866760) (lf 13826097355) (lf 13826097355)) (lf 16175194343)) (node (node (lf 1187857) (lf 1026920777309929496) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 8855392018564662329398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530437) (lf 792723701350400036) (lf 119311307530437) (lf 119311307530437)) (lf 1153058410315284696)) (node (node (lf 2214797333) (lf 100066027552796) (lf 2214797333) (lf 2214797333)) (node (lf 65425170161703) (lf 15301640282) (lf 65425170161703) (lf 65425170161703)) (lf 6241869853) (lf 3490077)) (node (node (lf 53328528777233) (lf 117659019165736) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624713411) (lf 9150621005030519259220) (lf 13624713411) (lf 13624713411)) (lf 61029942616135) (lf 3490135))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 1116987273641803820) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 6272559594774731063308) (lf 7449862223) (lf 7449862223)) (lf 958563)) (node (node (lf 1812127763) (lf 16107044888) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 119311441748119) (lf 1941693)) (node (node (lf 102815008776339) (lf 123155772080156) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120606761) (lf 136354877866086) (lf 8120606761) (lf 8120606761)) (lf 53332690034767) (lf 3457325)) (node (node (lf 11476967587) (lf 1116985074618417192) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565910645915652) (lf 1117015860944044122) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1071983720075411622) (lf 3457381))) (node (node (node (lf 1155085) (lf 1080949679992307736) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 765688909446594572) (lf 16175079631) (lf 16175079631)) (lf 1859795)) (node (node (lf 117110136283283) (lf 1080981565829988376) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030849705) (lf 8486529196882861523002) (lf 132503030849705) (lf 132503030849705)) (lf 53332287348821) (lf 17249018097)) (node (node (lf 121506572181645) (lf 8486457122796149047324) (lf 121506572181645) (lf 121506572181645)) (node (lf 104466155389082) (lf 8412724216084984234060) (lf 104466155389082) (lf 104466155389082)) (lf 15101321433) (lf 3473723)) (node (node (lf 125905424130211) (lf 819749697295401004) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687883331) (lf 1117018059967381604) (lf 56630687883331) (lf 56630687883331)) (lf 13282196226605860044840) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 918828888023990316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1777861) (lf 6272523563778688778248) (lf 1777861) (lf 1777861)) (lf 16175177901)) (node (node (lf 81605370723245044590002182) (lf 954862082686615576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350181) (lf 12214550582) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916739) (lf 7969759139746015428640) (lf 14295916739) (lf 14295916739)) (lf 16712130743)) (node (node (lf 819742003734659206) (lf 9150341751067296202780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 134153036538020) (lf 126458065109076) (lf 134153036538020) (lf 134153036538020)) (lf 1117015867454570708) (lf 3244303)) (node (node (lf 12819112095) (lf 9150359772062875484200) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 116555346821204) (lf 105015911309487) (lf 105015911309487)) (lf 107598678076771388835266596) (lf 3391821))) (node (node (node (lf 10000375941) (lf 12080701492) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 1080958476085837868) (lf 2751782949) (lf 2751782949)) (node (lf 12249124504285601153092) (lf 6494001586253917896712) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 16040911055)) (node (node (lf 9731940489) (lf 954865381221548056) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488437388) (lf 1008906378532306998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 1071947978162110502) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1007707)) (node (node (lf 48930482233353) (lf 102265050841116) (lf 48930482233353) (lf 48930482233353)) (node (lf 135801968320663) (lf 16643981402) (lf 135801968320663) (lf 135801968320663)) (lf 6241820749) (lf 3277089)) (node (node (lf 10625756950164884619280) (lf 126455112319016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 1117010363385856086) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 3473755))) (node (node (node (lf 79790579942186610048679940) (lf 1080976069815566412) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 8264961099116549947444) (lf 7046832169) (lf 7046832169)) (node (lf 1958095) (lf 7305577262904345001996) (lf 1958095) (lf 1958095)) (lf 974931)) (node (node (lf 10403111059) (lf 1080976068271767576) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 119311441649815) (lf 17249001663)) (node (node (lf 102265185853586) (lf 131951865233436) (lf 102265185853586) (lf 102265185853586)) (node (lf 1531963) (lf 954875277229064268) (lf 1531963) (lf 1531963)) (lf 15101321431) (lf 3244337)) (node (node (lf 15235113123) (lf 9150611973642008690728) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1080990361923141722) (lf 117111747289283) (lf 117111747289283)) (lf 62129454243941) (lf 3309929))) (node (node (node (lf 112711552868493) (lf 11274616856) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 8855355988668131672116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079629) (lf 5903633724897170210836) (lf 16175079629) (lf 16175079629)) (lf 958549)) (node (node (lf 117110136283269) (lf 1026943867054456856) (lf 117110136283269) (lf 117110136283269)) (node (lf 797232803100295312) (lf 1035930175990972474) (lf 797232803100295312) (lf 797232803100295312)) (lf 53332287348761) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 1035913683048022044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124061) (lf 9150593979034708475980) (lf 4094124061) (lf 4094124061)) (lf 9445746397716005191840) (lf 3244351)) (node (node (lf 99517413531813) (lf 8412553061706957799468) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504384708614) (lf 1117024657037197418) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 109412288176133265261609002) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 125905424130181) (lf 112161729380396) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430101703) (lf 720652914447876108) (lf 14430101703) (lf 14430101703)) (lf 7315742821)) (node (node (lf 918820095555379332) (lf 810742494416699416) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 95669055742114) (lf 9150548929844295155764) (lf 95669055742114) (lf 95669055742114)) (node (lf 1974417) (lf 972858890352525332) (lf 1974417) (lf 1974417)) (lf 2007221)) (node (node (lf 954862087519248516) (lf 125351439925272) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1080961228892078224) (lf 13690945612) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 66526963769369) (lf 3318163)) (node (node (lf 2214846487) (lf 1008892085552283676) (lf 2214846487) (lf 2214846487)) (node (lf 12685107373) (lf 8855473095452583051340) (lf 12685107373) (lf 12685107373)) (lf 15504023779) (lf 3178821))) (node (node (node (lf 1597603) (lf 100064618266648) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 9150503889449974857772) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829174317131) (lf 5903633718300100444168) (lf 58829174317131) (lf 58829174317131)) (lf 1957999)) (node (node (lf 1302663) (lf 98963160465432) (lf 1302663) (lf 1302663)) (node (lf 90673421238057828838834188) (lf 131953610063926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 972865487422292000) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 1677910037) (lf 8486276978811053899804) (lf 1677910037) (lf 1677910037)) (node (lf 3691405335) (lf 123159664394326) (lf 3691405335) (lf 3691405335)) (lf 104576584825608357357961242) (lf 3227927)) (node (node (lf 12819095703) (lf 7896026211044618059816) (lf 12819095703) (lf 12819095703)) (node (lf 12819292335) (lf 1008922871877861460) (lf 12819292335) (lf 12819292335)) (lf 130307497435301) (lf 3424597))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 9150593961442522431532) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 792708308187611144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657386792662171752)) (node (node (lf 11879456905) (lf 14227767320) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 8855464076158700388406) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 972874283515314224) (lf 52232775721031) (lf 52232775721031)) (lf 14020074998952721350716)) (node (node (lf 32437539397651) (lf 837755299711893532) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220062870) (lf 136354475212896) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101304989) (lf 3227943)) (node (node (lf 123156108132496) (lf 7896161319033439420456) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 8855464093750886432854) (lf 1613893) (lf 1613893)) (lf 127008828350631) (lf 3408225))) (node (node (node (lf 11342520453) (lf 131948912263179) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824393) (lf 116560312827956) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714439) (lf 8781316788803793485836) (lf 16040714439) (lf 16040714439)) (lf 811059)) (node (node (lf 29139004497941) (lf 1035944469373550616) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 8265096210403906191418) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061571270) (lf 140753999085790)) (node (node (lf 18143888187405) (lf 8412634117704157593628) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 9150539935839179931724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1008928926440472734) (lf 3473717)) (node (node (lf 55528357437477) (lf 98967589650476) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674949) (lf 8855464099248444571744) (lf 15369674949) (lf 15369674949)) (lf 66527500754985) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 123156845821996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489704943750) (lf 87968782811168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584194637)) (node (node (lf 253969) (lf 94564040146968) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8855473082258443518004) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 972859989864153110) (lf 5839167571) (lf 5839167571)) (lf 8121147447)) (node (node (lf 84023517438318590189256710) (lf 131948912394264) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187621) (lf 13691076684) (lf 3557187621) (lf 3557187621)) (lf 15101272279) (lf 3211529)) (node (node (lf 4228112411) (lf 9150611967044938924060) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 9150666036628746534988) (lf 12684992669) (lf 12684992669)) (lf 15504007331) (lf 3227975))) (node (node (node (lf 4630585349) (lf 116557292929048) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 954857686116761644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 6493974564656153624584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503521126143666995246)) (node (node (lf 1695903) (lf 918834384642424856) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 954863182601158710) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726246480931749908) (lf 7969759141945038684196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13872496543863466164312)) (node (node (lf 1677910025) (lf 98966515908636) (lf 1677910025) (lf 1677910025)) (node (lf 34638307680295) (lf 131955757547606) (lf 34638307680295) (lf 34638307680295)) (lf 6510321755) (lf 3195163)) (node (node (lf 53328528793629) (lf 9150422822457658785832) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 9150611997831264501844) (lf 5033730115) (lf 5033730115)) (lf 9003074083391570215076) (lf 3359063))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 1035922479409578028) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 5903624713299868942348) (lf 7449731147) (lf 7449731147)) (lf 16175194289)) (node (node (lf 1450129) (lf 15301640216) (lf 1450129) (lf 1450129)) (node (lf 4228243495) (lf 116560715481146) (lf 4228243495) (lf 4228243495)) (lf 52232641372183) (lf 2105533)) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623145) (lf 136354743648356) (lf 8120623145) (lf 8120623145)) (lf 1008927826794610844) (lf 3195179)) (node (node (lf 2885984291) (lf 8265105207707556298792) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150469) (lf 1026943867054456922) (lf 55530505150469) (lf 55530505150469)) (lf 135805189808295) (lf 3375461))) (node (node (node (lf 221195) (lf 1026906483658555416) (lf 221195) (lf 221195)) (node (lf 92919873962120) (lf 125356405981236) (lf 92919873962120) (lf 92919873962120)) (node (lf 16174932173) (lf 7969732107153134878732) (lf 16174932173) (lf 16174932173)) (lf 2007251)) (node (node (lf 46732801187861) (lf 1008923970718318616) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 1008908577555562554) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9076798002144061472918) (lf 2105593)) (node (node (lf 85837127663781805736230924) (lf 954848888949997596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 104466222637226) (lf 112157300310092) (lf 104466222637226) (lf 104466222637226)) (lf 12986944728738600517664) (lf 3359035)) (node (node (lf 88255274378863047984037892) (lf 9150395803058917769260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 8855473108646722584676) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642281) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 131952938975276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777863) (lf 118755511042136) (lf 1777863) (lf 1777863)) (lf 7315497005)) (node (node (lf 385055) (lf 1116987273641295896) (lf 385055) (lf 385055)) (node (lf 33538124898341) (lf 112162400469046) (lf 33538124898341) (lf 33538124898341)) (node (lf 5839151123) (lf 7969732118148251156512) (lf 5839151123) (lf 5839151123)) (lf 2040055)) (node (node (lf 100615985488019) (lf 6862945485923151052828) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557072917) (lf 14227816532) (lf 3557072917) (lf 3557072917)) (lf 136904298930389) (lf 3326217)) (node (node (lf 6375858207) (lf 94569274638376) (lf 6375858207) (lf 6375858207)) (node (lf 1432179320012849182) (lf 9150548947436481200212) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 9150548925446248644652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13826089154) (lf 6493992579054663139336) (lf 13826089154) (lf 13826089154)) (lf 132507192058063)) (node (node (lf 2214731785) (lf 100062672109592) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 9150539923744552026166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 7969786164642314584102) (lf 119311307530389) (lf 119311307530389)) (lf 136905708437720)) (node (node (lf 1677893641) (lf 7527091322972686172188) (lf 1677893641) (lf 1677893641)) (node (lf 105015642742935) (lf 15435874394) (lf 105015642742935) (lf 105015642742935)) (lf 6510321749) (lf 3522845)) (node (node (lf 53328528744465) (lf 11275026472) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161584323) (lf 1080980466318524500) (lf 14161584323) (lf 14161584323)) (lf 61029942616103) (lf 3359067))) (node (node (node (lf 1368199) (lf 16643981319) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 9150666019036560490540) (lf 7046766629) (lf 7046766629)) (node (lf 1695947) (lf 6493920523659648335884) (lf 1695947) (lf 1695947)) (lf 958547)) (node (node (lf 10134659219) (lf 16643981336) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 122610110881991) (lf 1810621)) (node (node (lf 837756402579759250) (lf 125354795368476) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120606745) (lf 16107044970) (lf 8120606745) (lf 8120606745)) (lf 53332690034719) (lf 3522861)) (node (node (lf 15235063971) (lf 9150593959243499175976) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 1080989262411497562) (lf 13758931139) (lf 13758931139)) (lf 1108012517094375590) (lf 3506533))) (node (node (node (lf 42334217805837) (lf 1116978477548142616) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843405) (lf 7969786150348663422988) (lf 1843405) (lf 1843405)) (lf 135256306630866)) (node (node (lf 99516339626117) (lf 1117010363385823256) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318390276241) (lf 1026922976736215098) (lf 97318390276241) (lf 97318390276241)) (lf 66526426882133) (lf 17249018081)) (node (node (lf 6936696433977169445004) (lf 954848890023739420) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 8486511192379956658252) (lf 1548349) (lf 1548349)) (lf 123710025179297) (lf 3506491)) (node (node (lf 99517413499043) (lf 8855256905078282829868) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687948871) (lf 9150666049822886068324) (lf 56630687948871) (lf 56630687948871)) (lf 59930564976683) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 8265060173910305767468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613961) (lf 6493884492663606050824) (lf 1613961) (lf 1613961)) (lf 15906676941)) (node (node (lf 1187975) (lf 963869282075574296) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 123157516910646) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 765699904562872352) (lf 14295916691) (lf 14295916691)) (lf 2023655)) (node (node (lf 963857191810515078) (lf 94568469331996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 134153036538004) (lf 14227947604) (lf 134153036538004) (lf 134153036538004)) (lf 51133398212635) (lf 3260687)) (node (node (lf 14966595743) (lf 98967321215016) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 1080980466318393428) (lf 105015911309471) (lf 105015911309471)) (lf 107598678076773038304034852) (lf 3457357))) (node (node (node (lf 11074117765) (lf 12214255623) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 1116987273641672748) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285601153036) (lf 7969741112153366380552) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040911023)) (node (node (lf 10805715085) (lf 102260621656088) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1080963973643976758) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 7969786166841337839658) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1007675)) (node (node (lf 5972959257) (lf 837755298638151708) (lf 5972959257) (lf 5972959257)) (node (lf 104465886920854) (lf 125359358771296) (lf 104465886920854) (lf 104465886920854)) (lf 6241820701) (lf 3195173)) (node (node (lf 123705863954589) (lf 11275157544) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 8412724221582542372950) (lf 15235342531) (lf 15235342531)) (lf 65427854647335) (lf 3490139))) (node (node (node (lf 9739988966106397196292) (lf 1080980467862077524) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 8855256909476329340980) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (lf 974899)) (node (node (lf 14161207443) (lf 1117004865827602456) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 918836584605384762) (lf 12819226795) (lf 12819226795)) (lf 122609976631495) (lf 17248936127)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 8265096220299510841420) (lf 33539064422427) (lf 33539064422427)) (lf 15101321423) (lf 3260721)) (node (node (lf 1017906985415508131) (lf 8855473075661373751336) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 125907840311491) (lf 1117019159478976602) (lf 125907840311491) (lf 125907840311491)) (lf 66527500755045) (lf 3342697))) (node (node (node (lf 95118293049477) (lf 963862685005709336) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 9150503893848021368884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101173905) (lf 7969669061156398088212) (lf 15101173905) (lf 15101173905)) (lf 958517)) (node (node (lf 810733704834072708) (lf 1035951066443415576) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1080961229026328744) (lf 1080966172667363386) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 66526426882073) (lf 3195139)) (node (node (lf 8117414155484147122316) (lf 85769021243420) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 1026932872340865100) (lf 4094074925) (lf 4094074925)) (lf 1859683) (lf 3277119)) (node (node (lf 95119098552453) (lf 8486340038001930223660) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504854511622) (lf 666609718516678668) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 109412288176133265261412394) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p28677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154090411f80aa047a2d4c6830b5116c634185b08b5b1a0c2d645af8d0616ba261c685098512fe34284be89771a1425d44c18d0a1302191c68706450c76343831c8d671a0435946b78d021ada682c6871a09332e02b8cca9be31bcc36c4def85ce36520dcc1b900b91d563fd875482f301540cd811c82ef05e436b81769bdb0e2c31182b48d63144c34d86b09bd70b146f4c0bb05d91d6e19487468e9f1d6c3a74da3831e013c1998da29b5b15dc0e2440f80b2103a6a1c2451a851df66b6877c8f031f0c3c04d43817236b23a3c2cf009e1d1a3ccc32d1a9d1d1e0c783611a860e6c3a388050ef91d2e3c187988e0b0054382874a9bcf00941f94de5834a375a68ac0391a29378e1ab88ba9bc3066c0594ddf804e0fca6eec1d30421364620584ec8e3f364414045238a46147c672409d8e3e02726edc0cf1bb311640594dd7819e375622d80b28e4f119c059471d818e02ca38cc04b013a012c38c871d10262014386872700ba043411c8325045d374e0388d869ba3355c3864dcf8e5e1e32042c0c3010936ce1d88db29aa3354404e4dcd8592350a6e5c54119c937260678dc785aa02ca6e2c04b013a1c64409870d00c200146a34d698082021a685c0cf1b851e3e04e8d69021d017e04e87190e3a204c402870d0f1e017c00383f88f17342c3c54dc380ae0b5c0594dc1807e02326dfc3331a9d36f623d80b29b77115c21b4db18172112c6d84db988c610da6dbc2e105191c8e391809c9b6b012c094810e9b6717e42174db184be1c0e0258702926704a44994daf8e320272032c04b00c9351e6a382189b5b04bc6a74dab851e0a223ffc81b0ffe19a269dcd3b00c936a609480b7048a0b0c6a74da78096017a6d2c04b005e017a6bac0a1015a18cc32183049a9f012c6b187c30e96085c00780051a9d358e02587150e5635d26a8cd6304391dfe3f7877e8dff005404e8d510dfd1d4e3e187529b1701540d484d9023d1e563c187948e371c6c04e4d5386c202746a9814a8373362c0dc4da381aa043213ec36104f9368629784930aa6149a69bc0571a6d2a0e038827c8ee3206c3b84933809602dc0c381b9021a35b439d48e981820ab46c248a783b20b74146487390e6229c54180e9126521ce43980e701d625da439c8e901de21ca382c7c30e09367e16b822e9b3b1b1c404881b103135ce05080a71ae5366e287857c8e171c2c3d54d3785ae34da3dcc81b0f71202e406880a8e431c8404e47a590361e926ccc2250681365e06c815c9b2b11740594707817a1c1a035c053019201aa6c9c27f1b2302746a8874e9b1f07442de821e9b1b20143a34d8b8e761c4640287109b1304a40dc4d87809a02746b481148edf20943b7457b819a15ec0e34d3d9a7a0bba672c6690d8e33943fe4d85807e02126bec1f104d5359e40a874e9ac7359c3a34743809e35f2383c03501091bf63a1874b0dfa1c1c38687931ac5360e38e809c8e07027438c871d0dfa1c0c386878f1ac7358c0304d81900a1e3a6bfc74b0f861e4a6bec1d1043135ee1d884cf080135e616f828c9aef04bc6af4d7580ba000c086475b902a1d6a6b9c03700d535c622b80b29adf35a404e4d659aca02726b6c8050e4d35ae05d8d3e9ad31c9c6b3c8050e39359638f8d0702191d8638387609ac7001c1fd472590261c926b0c04d005a02dc0948d5f80ba34ee04e8d3b0e191cc63f787309a97352c3a14d5d831a04326adc8130e853566029806a8e5f20543974d5790261e2a6aac09d1aa71cbc6a8c8150e351ca639487ef0e91353e086805d1a9b1c946a5c8130e193526383874a8fc7206c3f14d478e96027438387209a8b0b7c1444d4383a2085a6a0c0dd02b934fe1768d3d813a1d6469dc8130e3134e602b82e31a6f074c11747f980ae0b8c0e982308e131c243fc420f8036009c1074d35818a01aa699c6f10c6a1ba2698c68507c2152425d4d2f83b619da385c70b102134b629d81b30add34ae0a4816a863f1a1c18f4d2999fa00a2400c8010cd11cce39987a7901a1e9a34cc6810d321aca693c7bf0f961dda692c7a30f6f20943db4d238d021ac23d7c8250f5d1d9640687649a43008c01285909a3f077417082869a3b1a5427e810b09a11e1e16f82848df70b7414343d187a200543c388130df5346e37786b29a330dc41b981d51a2f0b7c14342ab83aa0aac14244df89ca137c0714d1580a6031c134806a88630eec2184d1388be34461dd84369a1f0bbc686c7431a17204c3ac477b90261dea684c7911a0f1fbc3944d05870a0c72681c0ab0051340633d859f19ff1b1c3e9880d103933f60eb867699f7118421b4cf988d202ca67bc0db094933d6338867509d533ce0cf85668393035c08041c5839202840e246b994320e1c56e46b58a361ae2277c6810d2e1ad2218c45f086113a6277867309d133c634382050b6133be1da844308ae10c2337c4a1094619bc18e8ced841a07ec0144ceb8a9a1b62674c5330d7a10ac304852519cf1b1c3db8ce5904a205a671c2e1051133860ec82848bff1af4304842b0bfd337e40487d190361f4266ec6bd0a6610ac2954cdb8b9a332a66cc52f0a4d335e238848501653356070815899a7334c5d484f71781334e27d8501172933464ae837d15b5333e1c18a16999b127424f80289997076416e8236999314bc35e855309261492357c6790d5d) (ReplayFast.packedGroup 6 0x20243e887eb0cc2166a636c16518d93b7635086ea9db70b740ec82309db335340864ed785ae074c13182309dab182c13b88170ede0d92769c1dd0ced3b4633b81dd06e53b3e03882c10e413b36050848a9d97033c2454ec9889e0ec42de84009d8f16f41ff4ec581aa1e3a761c2cf032e360a098c13102253b060658ebf833a02ca75ec2d5055207541424ebb804a2a0c66681009d733ae4623824919713ae612e824304b6310275bc60d1d353ad620180289d5b01547564e4d8a8e142424d8e4c9d67160c2ce4eb18f4e1f92717ce2f07f13abe630813118953ab602c84e89d57173411b4ea98f922072753c2df0165034e06980d518991e3e026878e9d4b011c0144a838b1a1d3e353867685db0b04176874f15053a8e22985b507f535be0c38d6f02253a861c6831e9d3f068c1b682df07553a761b68786860f030404442ff860e028c17f4e9b8b02166a37ac5430975041e34e86f50d65040e083801702053a6633a85a89d2f12ec3398d229d2b1f4c3f24e9390063a46384864c9d1f030c0444e8d8f562072745c69b1a453a26297856e9d0f1e943e885990cca12aa742c6a909e13a0e35483429d030f9c73fc49b097d39f61f384c29cf71be436c4e7990061f9c3004e77893612f273ac515097539ce1f685ae9ce31e9c3b94e6f8e6a2072736c7c70ad939ae3dd8e698f4e12b2733c3c70b3139962c585890051398e3f088169cc3140425680e5030206b42b94e4b8a62392a0e0c63b016506fe0e081bf0165397e17386409cbb081418e4e5b882212ea6cecd9d0d5d396618583689caf0754143406d80e601b421f4e5581f60c8a729c80b0fc9394624480b29c9f160c3004e4d81f612f2725c4910a55392635086ec9c8f013c3c98d811a92360c00582189c8b01cc22787ca9c87097c720c3b11c7f0fec6e880609c7b067c0668dd49c77013426788011a12045271cc2c5072938de01780b904be018271ac2c50e421e041ca4e338a8e0602718c02f07f638be6e88da6806b00d40434e2d834203740ab4e2b8c46111a714c32b0219389e0c983330219389635685f48b93066c0e345c38b86172433b4e238b2219da710c54b0db10ef61df83bd0ced354e03882cb1aa5387e1c6831c8e3f01c416583610e3d352e6a582189b470ccc6d18729042d387601680629c3718e43734e198ce21aca70bc055034e02ca70ac6a10de615743754e1383520472708c3291b99378602a8de09c1f06ac1d5414b86c2063c0a54e0d85b206ac6eb4cf9835633e23a0c1cf04fe1d040f74e0b863a041a704c50b093634c2703c3ad07f13816262811e9c0700e469a4def834e01546f74e0180260fea6ffc32504390cee19d867699f30b9c67c42b1865a3572157c2b1055e1b626feccfd0421343e16185b70c8a343c10c43d584321d143a687890f2a1f7c1ea83fd09ee17ca6fdc4cf022937e607881f3005137de19283aa9b6336c41d54ddb99fa08526dac11f098a0ff26d9c3ab0d4236c617386e6856f116420742b3856e1b541594daf99fe16726d4c023063e08526c7c7251ab935fe1dc83b70ced35ee02e8d4d1ab913be37784ee8ea31bcc350855d0dcd1d063a087509aeb20743e4856c9ac30d6c2f188128af315e40e34d51825235726a3c11f0d520d0266cc21d104b35fc1fd48238d5a0d6a38cc0570e31208622a8d74903f013c6a3481b809e354240cc0731b611bf602886fc902b061c6b0427d80e209f2409c2c505e120360398db2900b01446c74801889a35ea3fdc0591bb51fce0c38db48d6b061c6d446818d021ad2030c04b00c10176025805c80c7012c03146018d7618022fec6bb0bf917ee35d85fa8a531af429445258d7a14922cec67b0b39052e037814a842f013c10b427f80e209fa0a6c06f0299053e037814e87fb01441fe43fb80a20fea1fcc05107f11006028840087ff01441ff421b809e086a10fc04f043d08660278218843b013c10e4115809a0452087c04d021d0446026811082270134089410d809a0432216c07308590c6633f8318896319f425844af8cfa12ba256c67d09590a060388280885f01cc21743658d7e0d92295c6bd0a55149e35e85268fe31af466c43698d7e0da21b3c6bf06cd12ae33e84aa8b3f19ec2cf45998cf616622cdc67b0b351ac634086b08fdf203440047d9901a1f623d9c80d0f651f4e40687d28fd7206c40c479d90361e7200ac80500291d0640287408f97204c6d7478590261faa3bcc7850ef11da63c287688eaf1e143ab47378f0a1cda3e4c7cb0f911efe3e587be8f6b1f2c3da47ab8f961eaa3d0c7cb0f411cd63e587348fcf1fec3f3479f8ff61e7a3eac7fb0fa91c0641287008fc320943f047838f061fca3efc7830fbd1f0e3e187f08fbb1f0c3ee476d8f861db23e0c7ef0f811dae3f7876a8e7b1fbc39e4789902a1e2239fc8150e7d1b1e41186c6903b2084363481990321b1a40bc8170d8d200e40f86c68ffb20743634669900619a2380c7fd0cd100563808014837302dc02581b89beb0d840c782cb072937360278dcc9abb03540268d5c9be702f401a8d589b3f015c6cf4da18d7a368269ac0531a69346e3408d1a8b571a0c2d543218d0e0c8266dc05719b508be02b822e846f015c11b423380ae08ca118c057046108d602b8234897b1a1425e411d80aa0472091c0550245049602a81248243)) (q (ReplayFast.packedGroup 6 0x3c763428f1c9d8f114c7634ec185b23b02772c6f31dc938a60c98e2880db183c036427d859609f2409c0bb10252036225880c900b0b34402480180a2200273ac5431ce93dc60d281589edf066c08f4eb38c0e3aca55ac6a115693c2e3028f0a9d6f177475b4eab85ca3aaa340c6f70d010aae16f82aa8a231bdc2884f238de23c8a7b6c1a519a9338616e8ce09ed716f437e4f698cca14aa7b3c67f0d7e0de44014f658a1612ea7b1c38506dd38be16b823480bf017c000800d1c5d3d860e982329ebf1f2c00683f89ebb18342cc45d9825217627adc38506e134de1318d369c670eb41fe46fd9c661bf27acc1cd047a085a13cc1d104f13d5e37986ea9eab2b3c1be894e92a30df44a849638a62258a57ac5e90bc62bd27a9c3cb1d6531b66368f530c1e18345bf4f5398da2fcc3098b8a98db1814304860717012ede5178611176d258e29f853d12c505860b08c6d19253d462a184bc984304e46104f4f8d4e161c2e84b89976a0f2c5c44f4d8c1a167c3fb86489e97026c04c82170e52044a05ec1cd059e085a01ac0bd00693d2601b81c89a5714d46954f478cee35fc7a2c58f00513d0e29b85011dbd1bee0ec86fa9e570b3c194881a99370e2c64d42fd8196070c0e382fd060a151c1c786f91e553d062ea85d1067a1a940924f3f9e7e2c6427b8b469e7f13d427d8b2298ff074c11b4c25984a04bc63f4f3d89f213f427f8baa9e77184c2cc48dd8b7a23722bac531092212aa11dc1cd04750dae2ba856685570dac1554f39830e02ec3c74c6b864a3a7a0b3c4a50ced05860b3816118d51b6637886d89e6f0654756c4cf021d218675688609e6b152c73b4f338cea1302798c3330d693cbe02c80550cea19c42784f2d83a2207a3a1c2c90e853cae30e86d8847708ec5b84d1b8d46346a778c5311de13c9e38088069dab1e446c08d071b0600240874ec58b06181c2cd4e718b0e16aa623c6750ce213b2620cc47188130be3438c2e8bb30b3c6df45d58bb219c42ea4e5b8a9239da675c69f19d538fe0c68ec49c7307b430a859e9c67004c0028e3e8f1318642d443d3805e369c1e987890e1d309e02a8053184d38c624784aa9c370eb47184c45847608fc6224c2798fa309c09a8d9b82563082613c05518fa014c611cc27024e308a63ec13b026e04bc63e4d97843e1ca408a4c478476311a3e2c7c51a3933ae02c80570c6a1762617c38d19d530b66168247185d3266126825f1931346e02b805507420d1a651c6971a35326e105831c97bb015c02a83449767161c2eb47c58f5e1f125cfcd59003208ba5c3c1891c712dc6161881e8f3304bc3cc46fd8dfa086255fc28d050e2a561c383709303073446ec2d1043121ae65182451935219e3788e1a90cb1a8c3744863871233aa42fc521029d21760cb82d30735197e0c680d5022910a602681950e41109e25083cd878619da13cc2c9043d03b63478f2d1c2a1d442ae82e701da0f3454a83a904f10f36796868f1c2a0e8455340ed86ba03b41e6854719a10f36796827b9c2a1d44173855d0de6366c0ce82798a1e3ab466b40ed9e5a3854347875101da2b241d482e710d6335a076c68f154e217c7968e150ea20b9c31383930d16197c32e86590cb619e41d488650a8615142a38b9f10ba260446e863d157e218c4338b710166182405a86c7102e20743bc87e10f560d941b385fb04f609e40a281470852109c6c18015079a03b42574abf8a8a151c4c0885d0cbe196476a8bb30dae1b4c1ae8f2b02920d9c05987790d8e181c5c080c3019e0ae415e81f9051923765ee8f2b170d2196796875108ba3cb470a875105ce0ea432f86790cb20e4c42f8ed506ba189c55f8bb31e5a38543a882e70cf2189c42e80b30d122ad45cf855d0de6365c06688dd0af9217642e8f2b10c9365e05981bf018623e25d9ca3d1e5628925cfcb9f1e562d9247cc38f02fa365c71948dd8cf23cb43a8862711ba13cc345868f0cbe19744c080e9095a39c479348dd91f23cac46e498193023cac4b54abf88fe2154059485f9e5a1d4470a868b0d1e1a24296885f156b1574284849b1cb6139a42fc2e7157e14cc2988b65156a217c5d983a90c7a11fc0594abf85ce2afc5ee8865173e0ea431e853d016611fc5b84f2d8d1a2cba795c6590cb610ac30488030fce17ea794c7e70f793c9e59d8e150ea20b9c1c9885516a62a9c31e83a9074202cc5ab8adb06ca0d9c13b81430292285c4ae838f00f2151c0df817c9e4b01540594f238c6a3c8634f86e69e3f1a2c3574f1d89363c6e35486769e330adc2124f178b06166278ac19d1d4d3c4e2c385a89e231e843eb4f0f8d52139a786c0f506453c2e31485850bf53c261ed83eb0051379e00b8de69e0f01040464ce5891a3392782c2e90c911fde3e987f69a97352c0304f038d2616146724d338d3e34ca777c0e509593aa63048eee9a47160433d8ce48adf3aa42b7451b8a36348a288c5111d1519a63348f018f5612aa77fc6190db13bf62158cc88ecf1f543b34efb81ca05fa77cc5430a1239da77bc44f0c661f0c3904ef58b06166a779c5031de312442564eef8b0609dc21586009ddb200c38486468eeb1f9c3ba4eeb90061f542cc4ee98fce17f2720c44b1c81398e73185fc9dcf1eac2564ee58aba15f2385c70b09593b8e38488029cd339a43fe4ee19d1a12aa76fc6790d5e) (ReplayFast.packedGroup 6 0x12ec26080f31b1641b4825c3a10d46412c1a3508da10e41b2845c67306de0dc40d28567016211a47c486cb0dd142260588566a10f19cc842c38921070e847ff507d87121a0c83e906d21033eb41d086a320ff0dbc68f8676a0fb0e24836906f9f5a0e841b782e120dd41ee40b87b719b941be33986eb06de1b2c7c443c38786111c0b8906e8db31a0c30c86d89aeb14e46ba4f658d06162c33b4e978936152c7b245198a323a5a83cc49b1ec92f862a98e6d1991288e51186090c1618145124a3b94762f843058a3c947718143088a3a973b2e74305860514ad41de83b86090c16289a83bca550c2e2e324fbc60b0c0a27da83ac6a70452161c2e95073a0e618243058a06a0e7285430b8b0ea0e3050c1b84fcf8a9619d42c585891f9e1302837cd190b61143624d850d097541b61a58a9e9f4b187c7d2506b8d06187c43150558c3e3bee1f685a88db71a7482a46c98cfe1ff440187650eaa0c6415380751df50f067d68fdb08c61b2436d83c1086d41a61d08370a0cf0e841b750198d7a40627a3cb570c2228525cecbfd0c2229525c5c5370a5e2e72529c69f1e8d288e5118b8b0c2e294a832c53b0a7225a23d9c7bb0f663472511c60f0c22288a831c6ef16b13ff63d987ba9d33187c74c4bf38dde3ff21e1c61f078529265f986110c1a2922830c2c71a7d2fce5f9861514a5417e3458d9c96df14e42978b6e92ff14ec297897ea0bb0dfc50a505b8c3216c282cc37f141d40f61bf81ed20792dae29c852f16d5415e82b85330a5e2df282bcbd50a722dca82ac3891fff3ffc1b75053967a14bc5a3505186fe2862827c6a7209b163c33b504b8df60dba68bc3731a2e0dc2824c34b06ae22b25e7c52f0a722c1a5bacb750a662f3a823c59b208b337c357504392a614bc4aa4d9d8cf23672820c35506ae21f281fc5350a762cca81ec7fd20631d943e983192062167281dc3c7098140be8178b46a073162c0fa85aaa06f186478950358d4a19da808c607202140ce1a88a58a0630f1c07284c0a05f14ec4af502ba05625b429c898aa057150429d8b7c92cf40ac29c853b12cd40b68168b090a822552816c5390a762532815cb750a8226127c4cf89050d2abe557852f15613eee7dd84e6a0530be415e432789f60c9a813c6150fd53c0678087d6a04b12445dec48f17793fe67fc892ea00b0e0480250038a7e400a193c55319921eec3d987ef064e13427c4c58b1f11408e30a8a14a04314c429b8bd2a03f184c1e58ee0a03b039418c501b8a6214dc599501989223b8280bc3cb1d0d3eae1148faaa02b0dfc80a4b698a6214f429b8b68a02b07b47eb501386ae2222808c60b1421403e23c900d88ae10d2805c4cf18c53f8e3e98e9a8fd309d472747e58fba1e4a220cfe30fad0a8e1e5853d0fca1fa43e987a11ea60a8c2205009869627c2803c6a706893b8633e8ee0a00b0dfc48f50038a6e25527d9c07b1f65400617d82f501653ffe37d83409ffb1a5c3734f1188823c442ce4f758796182433e881d0ffa3dd43d087d308820a647a943cd87820f32359c69d0d653fc63038ff09ff7182c30489e89ff30e0c4f34ff786fe28227fac7d31ea53fce68f85d696ff2dfc30a861314452dfe524861716fd3fc63058609144125c658c853b129d25964b28ff112c214e44b84ff18a7615045af49658a7a14dc29f89649fdf00fc0434feb92c63faa7f6c97b0a822d9a7f5cb030a82253a7f4c5df1e3d3f9e11485d69f073e0c5394fe585f2080415a4fe38f5612c27f0c34b152d3f7e52c834f133d00d6139803505793f761aa89b09fb70e8435186ea9f2718247c94e8d9d1a12c27ecc6a50ba13f5e35d85830c0e3f5667f859a9fa71a8433b4fd186ae23327e7c0f300513f367858e531f513f2e3e98eb29eff3dfc4ab46db88c61b6c1e684369f931f943e98f169a4f349c1b44e6d8f7239b27e3c357118d3f161a58a989f870d5c46a4fc186962a727dfc35711a53ef63478aa49f7719d42e84fb9894200a27dbc357119d393e3038e4e9f6b0d5c4654fb3820a05fa7d8c2290ba90f0e22b85a9078610da7d6c3a11f5939862a6880910221e943e48e609f5f03340be4f7d8de63c827b9cf731ef93eb635186ec9cf312bc32bc7ab0fad195673c86550cae18047b4cf290a5539e640b8e790f6e3da27d5c6a706813e6e7cd87ba9f3b3e7453b4fa98bc63c7a7d3c6750ce2139a7d2c3e31e253e8e1a18fa1834203740ac4f9f86962a9a7cec38112bd3e6e3d3831509593ac675884ac884f109c21b416f9cde05ba7ccc5810bba18347754f97840216c27cace8d095d3e4e2c28e789f23033c1824f8f894619da692c4911c9634942554f8d894604647424f8b81de03ac4364af595ea2b6a72cc3791cb13e260ea85ae950b19e433e8a849f0f0f8c2d74d6f809a35ba73cc6bb1cf13e1674a859a9f072d641aa89be90c313cc28084f510c13e0640486ae9eff06cc4674f7d94c20df44974f7b8cf63dd27bcc34b15413dde34b86ea91c313ec4704f758d76181c2c18e789ee70de41c0893c9c870d2c55248f98a8e23e26fcc44b1c8536a61018df89aa7063c6a9471f831e1c7a64cc0d71b511e66124879890d732644354ec3809e3b0a71dc1951c75368e1678da29a1f091c6874d438586350a7a9c6071ea534ae1be8d2a8b93032c2e44ef38a623bca42fc19110bd))) (q (q (ReplayFast.packedGroup 6 0x1ac404489b1109310ac5f089b481131bbc35883891cba0bfc1e186db0a0612441758acb10922c142a98d1d0f621e943dc8ef30aea022405f48498dde1ac427783891cba1b6c34b8a8b085633146928be1083a105c2f2855110922cac7bb81050bae34e42d64f0381563c0c5904f2789423f4a781cb5b0db61bbc35888d5106f2c44248842b154e2cbc2a988369d2714144664bb7976e1eea5ccc7ab173139b617589b69a4b14bc7368524999308142d64c2785d619225f9c4a10ced2f563378676943f05cc18f43df8712187c50f8153151604142d485ab07be33b25dbc7a7173102261e380e501112e6645484ac96bf0e2468c8d04951b1edc2934a8b81ee083419148a981ca0c7a41bc7b319911ef624985531a391e7e2158f0a8f130fac2d646db87421b6a289c53d16f510fe17589b88303144c35b40a988c210ca03ac8a914d622a453b80a9115229b44f580ab145e0e245398a6709221404532842b0f1220dc3dd87bd0f721e9c3cf87c7095a15d453a80e5078e3f3421f857314e201d40d68f130da6060241bc38913d610ac3c485011c9633240a1883714ea3f34538869f14d2102c54547898a021bc454687bb0f7a1ee43d387e70f8e15d41e387890afe19c42fd86270dce15442b64a8d8c32392c0a18a1e943703ac77948b98c32287a454c0a911522cf48288abb20ee19fc0558a2f071220743df8a1b09222d7c5ac8b470a0613d45cc8b1319ba050c5988a8d117219fc1848f0316a92e66834814319ba237a5afca1b092202ac517867f157641dc40e87ab203212b40728b590cfe2aec83b881d0f7e12441e38b1319ba02260a18088943702ac59148a99152421c7e048a98152286c454850116be2e641bf900897330dfc24880ab145e0e24834814320ba281c7cd8cdc96bf22a4280867f16be41225b4c5870b592d7e35e80ab145e0e2434190692096419c0a1815114fe288c40e90190f7e0f1c05f855120de4202044c389011122a682c8b431152124435e867f015628bc1c4881d0f7e2c2466e814320d241b2548c40b1fb12a3641b840b0d4a2a2e2eb86fb06e529ee3538a8a94f318647384a1b815629ec7e280ab14361af4517838920d2419c0a182751fee29e458f4a8b8816175a53dc0ab160528be5b48a5c9437286c30b8609145d286e5b1860b1435022641b8d191a2e16bc00c86d3011127ae7fd8a7b13d502fe24887f0811305ec0bf80bf01112a1e2488cdc94ff1a8c1d086f11fb6219431c8d1f0ace138433b4a798856195252eca5d0a7214bc5ae4a5d96be14cc5cc4a438cba3b8250fc8371a3216aa455c6830b0e1d3a454c8a90c12182c50f48a996f2185c5214519840e16c2082c58b0b124262054c61f07c614648358105010202a42d483890b160dbc84c86e11e5d227e8288a7690d32edc302860b14610fbe33c868b0b0a3c9c7d440818a9a187c00d808107de36ea422c2eb1d2520de2c58d16906714dc2988bd490630d541a589a4905f0d544d9410587c604123cec5311a491b762978ba08a1b429484c41058c3e02ac0828519107a1432082c54d0c3e02ac1c485191b761434040807b003a029c68d879d020a2f3c0e38143184e20c441b8833105e13ec141450da0d6153430f83891b76143404086dd01520dba3cec8690696211228cc5890b5114362a6861f1b7614640408f6521310a0e298850c81533e240548283213114661c48675094a16bc0a98d1881570f9c05586ef0a961462286cda10aa639b21e1c43508c2118c5f940ab8712297c2a5907901550a863578d9d1012203c539879d0e122994215864d087e0a844f340ab87863eb4286889f151622ac53c8a7f0a960e2436c8fad0a1a296c454854b098203e407986d90d0629742f180ab1f9e29c42d6869f19fa00a420285d1078a18f421a4a5d8d5e202453987b914d229ac664842b14c922ae5468a5d06a2228a44fc89f151a2a1c27e88aa95170e242a586d90a1a0f0c7d68a6d14f2427453fca91151629fc8498a86a13b19d42468a5b213a02ac84f85aca13b1abc40490a321393a662c286290bf92a2635e86bb1511296e347868d14b50f0e74c861f0712152c1e184c094bf03ec18f48a991520d4452f40ab813e02ac2454fcf8b1616248508fcea14b02a414350a38b5a050c68c489f94da141c27d889ea143340c04f848aa13f29d42f7899f03ea081c6664a8f8bde179c5474a7b8c2e29ea84ec7b914e6299466e8a6a94f314e42978a78a137225c27e8a36a1330e24014909782a6345a848c38920d2054c1c490692096054408f450d87ce1432847ca3f1b4228da843c38920fb0e843518ffe955b1a3c3468a9a8a1b152c7d68aad0a1a422a556c54b211e152c5569091097613cc7d6907d2092421c5654aad99462ab246cc8f30856236246dc5390a5e236a556d091093612347d6907d0cfe425c82890871559425e7d6904899d313ec28388c8979f05ec0bf80bf038d2b2e5e78a9d152e2a6c8498aa495771af435d8be2955b2b0455d8aad1596154c67450958d7a1aec59c509388562f82848cfad20d61bbc845d0491552421e1a488d69b7736ec2234fad8a960e2434183a10d4641a41b781511f5a0a1c8438ed29f5b0e841b7904b01620b847d6908b0ace136425d507da0fa152c5a3908f8dde1462845c49b2115423617086e8a0fb0e242a5907d211a) (ReplayFast.packedGroup 6 0x2f841c486870a6e1a8414d86010c4e18a4593834d869a235a300c6150cf61a6c3f588171fae1fd43f0864905222182151c6870a6e1f1414dc5830c2a2cf45ad87ef162610ac1e58b030546180414b829a8f8b2f841c486a10bba17ac3e28b2790b22d544e18ac1881617442c7858d005203dc10183228f8b160c30a86a10c4e0e8c1c48b3d10b22d542058ac102861f14215883716252b06343884f06e619d437d85d68d371a6c3fa87d10fc63bd414b886090c73f2443043df90c60484350838921060f7a4fcc7b90fc6149c43085510c4e1bb245cc351118d218e6518b228fdf1bc443144a984ea189c2fe4283957619ec141858314aa2f8c1bf88b885070a741bf908f050627e214ec7fd103a1fbc3df8da115810a0e3f787ba824304841418ca316322f545a38a0f16862c9c536861503da3cfc3468b5f0bbe17a45a08b451a660e8454f8d25061212a2141c021050618548088a1485072edc66f853702420a7466282831a4b4024237c4791a490a0e84a85010cf620f45398a5914b629a45358583091e0c9c2158a650506050c5f0854d07120dcc1b88d17074a00647d9846f1d4d0a761c4907d053a339c804429da12a140429b89e714e629d452d85e916be1abc6ce829d1d22203a692c1ed06fe3f8472186db8cf61aec36d4ce78a6e19ec0f6837f1f3e17a47a190151f79337e5db8537024219ec651838916622d6450c8a77091e1aec303858306fe20743fe87bf0fde2aa483481431b422cf2662c6f107120e8435190691fb61ba40a88cbd8c72159a5dbcca302422c8c58a8a6714122c7c79f868d03da18545af85df0bd22c745908d3307423f125afc6af19be3bd2090c1210d0e328c1c48b5f197a1bc44318b43164e3cfc5db4cbd8712328c0908b5f004226fc6628cbc91df141427b88ee998b2d0c5938b4516663cfc346848f0bd214c4357880915971f443d28ef5159612b265ec1211923328c5a34b5f994642445af48638c36218a5afcb2307bf231c1a88a9882430f7c651838921222d7c0a18c910a0232f40904c91828632445544121953a048454d4cbd8a020d4446581211191324629b8b3d11ae2cc42a984910a061fc634a87f087bf42445af814307bd1fc608587f0991b195c7a947f18fe2149a645c3c70afe1672634c42b0f892c0e35d8b0285370a6c788476388161752254c5830d7619ec24787010f9e1d8c75984a906312f861c48023212d2f5682c8a6c976f2ccc3378b0896ff1f4c75b4b05861219ec3f7848d20611fbe18486950fdd2c0e2158f74959703940f0832294bf010c6ee4a498df6174a34dc5830c920a4c14e8f8510c1060634d8180943f3ac443049bf949218143058607149522e66738da08d9307b436448618b0617f2427ced11a2d213635d8cff1e2d21261c48a5e908f1f4c77a48399006160c77443df87be2c5a41bc1510fd11fc67fe84d08fd311ac6de47c59c961ece79485fa8e4f0164393479d976e1fc2370c02709491b7e25786571e2d10f6215843c8db73fd43fe469783c23412337c42b079615d43ce87a902861f9c3f483728b3f1f84785450d8cf640521f7cff116fd0f7e54c88c7162a124c2a987b31b4104161de840e815719ec7eb4089879615d432b859e8103123c59240758aa21342010c0ab00422c7c0108b3907de0204280807481030084044906320d501d6010885300420e24044906b0dde01d40408683020a341468c81fb028642640908f2716590086010808920d61bbc03a80ab07bd138630f8f8687bf211c1ef4021811241ac37780750042212c1ef402180420fbe426808920d61bbc1ef8074866318143058a16824314c42488bb71b410086044906b0dde01d424886bb071241ac377854d0db202041ef801f0042015402b80591a3614347b186e10dbe21842ea885510b2213c42085e30c520fbc648833119790226090838901121b6450f88b881130224090cca300e902265818089024226e41ac88cc878712846764121811204841e18b03137d0f0e1ac88d2824302240908b03136e0d644654121811204840558b0313660d644634121811204845038b030712140421584911a4a15441e18997069e27c21e1c68320d242048378143078e1e72090c08902422c0c1e0c9b106b22312090cb03085612440448501024234942a880ab145e0e2417f83c310fa13842f782eb07823312270c87d087f0d3c45643c38a0210ac7e6868306b221244de88390d42161c5ea4121967602ac5908b1108562354044850107122a2c3418855020a0484834904b2122050c7e984e10f3a0f1c83741218d0619bc41b408981122d1c5a18b3307862c244668a0f08560e2472e8b4505fe1b6c3778697087e0e245458683109a2a7c08286b10cee2c9c0858121191902260448b3d160e232c50683891cba2cec17f83c30d061b6c3778697151639b44258a9d020a19dc27786b1164a042c3e2812181be04823e2cc8d1d1e1074634843b191502260558a2f01122d6405586db163e234c377850309222a943588b2d0aa61f142b64089811202ac5658b22960708146824acb945e1bbc27786b109e62c0c2158be1162902260448ca311ad022678180ab145e0224281838915161a0c5898859085604145f08b310cdf19bc7e94089815628bc04486ef0a061ac4503842b17c2282a044c3891cba1bbc28180ab145e)) (q (ReplayFast.packedGroup 6 0x11d623a8e508cdf160c2fd4601a026279a1d1ca6506ae23121a5c40b0a1e1092151cfc714cd05ee34a8ac10cde05ec53a834b210e2a9a0bdc66f0bd22b044df8389160a05ec2988a6b167228340f6834b16be1a2454e417ba12a17a44df867b02f629cc50a837f03da1ff46ce87d3054505ee2f4817b13ce421c804417ba12a008437983890cf6151c30090150c4e29ac52d883d0ea21a7c7908a690dd215442af9085074606fc52c817b11352c162f48a67163e28240f6834b16be2a64344c68921052b06010854707121a1c55ec6f70c4a37c2546c83706392a0e553835111a9020624880808fe31574791469589060082337c6f70d2a0e245918b3d162619bc5ac46958d020082268ca8d102d05ee298848f0d2a042c3f884d102861ec40bd87a51ddd1bde23b80208a371a7437b851a86e30dc4298853316cd0dc65d0853d16e505461c483a502a20dc253fc3a30c761ba252dca73147e29c2524c49109262e5a51fc5dd0c52180223fc3a3211a0dba236c47f08da02ca47ec8fd09fe2efa4fccf2919b901ee27d807a81133edc537407b8a0e23c2010c38920fa27e4044802100f63de24fcc07b004227e45374089804201ec0444a278a622af250fc67b207922362fd8f290a51211e2998b7883bb1aec299907a80f7211c03d81dd1fa1211e0ee8c908fdf1a9433b86c98b1a3d1214ec58f0446175a03dc07b03ba212453642838a0e13ec44641dd80f61b2414e828303ba4122364c29d05064244824429d85060a7428389f911350a764fc8a73053a01ec14189f903ba0c9e819889a853b0e2483e829d050627e403d8a590d0a296c2c186bd0cf629a42a98493064e10ac53287ef14ea17a435788070f5e347444d41dd9a363c7424d854b0d0a1aa41c490672096211c84081dd09b203e425d8d7f21310c267da8a6a853b0a747da8282853b27e4535428385060e2414e86a921050a7665189f90537422c53b4283a10e0a6c03d854b194627e450d828302860c22141d0510a5e1af4090867b05061b240f68a3709260a72141c1210cca160c1418bca8d9314bc35e9051024219ec3fe8aa9160a2cc2184c9f905360e241b98275143614bc35e807b0a96328c828812114320e2436483091551286e6518a7693f3212403d48558c0e2d7a429c50b1ced211e2a583892096424424d8e7709b2420241bc1f3040600a23cec6a70452163420285d688df0f2c2208f5287bf128454141218c2a181c52a407b824201ec010838920fa0a86550829786a2233a090c07b004202266518b4e80f70224090807b05420e243508fff052d0a861d08297953e0d444664089992201ee090838907be02243ce807b052e279c3508fff20110a5e1d0900913cd01ee1ef879d02420a8430a85010a6e1a8433d8389212a01ec1bf834b0fd620247f48fff0c2a339c6998aa280f70e243508fff011229cc41e83890a6e14042378491212a1a8452c868f052e29d43788d33108e1ba43758a710c7218ec2b28fe9016601ec73042978c2a17a46ce86af16be202414b907113f111be3508fff106d0a861ef85370f3a0e8430a82a108de339a150c3df024202243ce8501074220dc1d183a507120a8453a8479108f29cc3378a6485432964347883d0a6e140441b86bd0c2a17a43f482a0906f3f04535479d9946286409083df0536328c55d808914ee0dfc30a85370cf61ff43d38a1b11ad0a6e6518b3c82e31bc431a8f231c1a1942044c17101120a6c1c4879d14190a6e0b8808905363d6c0a88f630d0e0e2441b87c516ae29fc8254837853618547b1827507121a1c350879d16761bc469987ef0dd22cdc58386270bbe0f2c431429b87121e7414d8b388f3b3d6c0a18f630a0214dc2488d0503aa0a1c170879d1c910a8e32d859a853742542f486151eb6050c7b185370c02189c3148e490aa20a6c05f8d050f760784423429b8df61d8c59b408987420a8c04485010d0e0e2450b87c5141a1fbc3378a06811317a430683a10a02022414d89f085470e8415187c5954a1a6e1a888d285470a8c30a83a10a021a1c29b83890d361f143378d0503c22d7c3478aa70fde2a5a3e2ca9d16761a3c3f786af160e405c404469b854618542808be107121a1c29b86a10bbe17b434d84910cde1f1441b885302862154791879d8aa21e7242ac85515822702429c687109e0dcc33a8a48906f2d4c3f78b0c8f8b0e2434d866f0922189c41b87c5162218d458647c58d0e1fbc42a87c4906f34641b9832304ea039450f469b87460e944258b3b166e3c8c2b1848701650a8e30a83a107460e9415180898bd20e8c1d285011672214c68281e101121fa458742a38bd218542808389054619bc68281e116be1a3c42087e9152d0a8e2f485010c2a2a7414dc68f0d2e2d7a0b8c6870d42328c1c482a31eb63d8c0a1829b14aa28fc303858302e2295c37887ef0dd220dc51341718d4209d429b8143147e124452a860713f21fd437d86870d362c9c72486e90aa2158c36586cd017e109c3dd87d31e2e3bd41e383cb03c2289c1918171088d2c9e52a86071607189c323469b8bba29442058ff30ba90a6e1518ca30d0e1a6c5ac8537053520de3138c688d372d647b186fb17c20e2435088370d363ffc55448378bba17ac5aa8b2708163fca151c2a3194628623e2c3a3106d0a8e65183a115522d64151869b9576) (ReplayFast.packedGroup 6 0x150c28a8e7c983f0f1c83c47b3885618243d98524983b104481b46ff845209c20a3c24d04be09646544145828a051c37f4c1b983a373c60d8291183d373e14a8299186d1656628859518b5310e3b78f74986b20046e7885e983b307461a829f18853cce3388fd687db15241f68f331ce540fe35d86090a821faa5e9c69f2099262e8228f0a92e725ec29b898a928314ec29b8972927f2504577853b127d250629a852f12812dbe81f9042908f2dbc4238bd2810f0aec060808692ff25fc4c3853517a5423e1c581fd05693f9e1c1853b0fd519b62f488d48cd719b4335840b1fcd42360ce8e829fc70c5418b8fe30ff935a66e88062888b11146b4508b8c1a3bae2c08eea909b181c42650858ac6219a841cba50a0e239a47fc5010a0a23fa7b4c5010a0a240a446c11d004608da332c63b0ca117fe446842b0bfe19947b4488d8c1210ac299888ca10318a4323507b8356159a7a2c2e91e893886342838f1c4141c61718d391a0a0eaa837c1e71d8941b63428341068a069c6348f1d023d41ae1d08faa854b0dec1524e879d0e3e02831c03d0119083e310820ea0bb18841058e7099730804656c6210b5531065af802898771a842b286ea847f08fc6208c3a847f32b4122823f196932b665682511971416636986d705713f1e2a58fc6a0a33be42a185092097011425d50498c3e16c281ec54b09813dae1948f6aa0671a1c33b5031994e04d46434f6b859e087266cc5b9059e3362641c4531ed5320632084690dd508f611e825d04ae092c654423d990208f41278cb8990332d41218cac97df08a413549e58a92130a4efc0cd0af9276e33e853f0fd527662f4884c82c7318464081631905209662d8c5318ba114c0e683ad104917964ec85e513ba27942ee89e093b32fbc4ef89db0bc627624efc5df0bd2277a5f7c5e70bda17bc5f745e5a0622fdc2f28bf0a06317842f58bfaa03300b480c502784be019280cc25100b9405628a8f509b3706a409141ad826a06b463e8d9a85db073c14882eca0270b04178417982f2005c69a500983b20b74117413781ba04da1ddc45f0776103a802c5b713021d343ef85f0a007391c1fd8ffd801a004c40f456d88aa15b27fdc2e504693fe60d381228bb71a9420585da9d13154c7444ff78c6a17426efc0471bbe08527fac53b0add3866102831d0daa1b3c70c85aa9fe710641384ff1870a0c8a7f4c41504d93f8607484b09fbf08147eec5871faf0c7436a85aa881b163420685d69f9f17a43068fcd8cf63b7c32d86591fa93f2607d8ea0945328a444885011115291e5198a470a06225a514c5070a0a28a27e3cccd09753f162e684249f83332c1354fbd86fa1faa7a2c5830faa1f9c7a2859a907319ec41c4fb3833203346b84fad88a2381a7cfc0c900a606ac6ea4f9b85ba02ca7c7c44b07620fe27c4c18d021d37ee0ca8dfa9f0f02e40304f858e26369a7bccca310b13dde29c856c9b4305246d04f7586160de41b34f6f99fe3cea7b2c67106891c0635f830b0e011c2e38586ae9ec71bc44324f4590c2078413a82b487a70eb41e94f4387ce3c4a79fc2e11da62afa797c5cd16e5084e1098f2984221c161c5831e817b073438280bc9a870cb46a14a7f8de229fa0dfc083037d19be303866e90c3181c4304a8b871a2a2a4b8d00312e13c5e8028ff89e2318847cb4f0b8c0e3c5a739c61f1ce501b629c806c83f318840fc4f03870a0c7a77bc0d71edd2ad62a18ab49d77009c75d45238d7a148a410c2d310413bd60398ef69acb01346b24e35831238d276ac04d1da920962de882511b938fe0378e3e960b2c140104ef38cf6409a777c5330ff93ba634684ff0d5d3b461c581fd06393ae634f863f0dd13ac62d490391e113a460668d94838318e40e04e8f83fa3412399c535092203a425687331a5539ee73d8bfd0c1e2e3273dc6050c122e3a73bc119188d0c9e33980e285370a6c84583269cdb19c41a14e618b9619da72ac6a70bad07e62c581f90b5539462c58c7297e71aa45f94353933e0d4a721c9a51c570d4443e443f86b210fa709cfdd14c90a9613b82a4997f426c5234b0587122c12657c6a51f1d2df65be8bab0a722d9a5bec5370a7a2df2639c6190b5505f60ae817c98df31bc65f8c77053232ca637cc6f05220a7c6394c6f98de0a546574c29941214dc5074c2585aa0a2209bc1a1023d049e6128137024e30a26dec1a101ba04726a3c1a302b934961da802884ff17e413f4d1d80aa069c06f8fb90249346e1a2834119cf069c08f4cdf8d063c6c1e1c68316be0f0a542c67f15092f861c68be099bb0b8c118499fa082226c1ac899e998b133c71f487b86c221ea5decd47067d29265248bbd17412f865f08cec936b29a41aa89b4905f20bc5334c69868a2f8e06f867697c303c418f4bd58b5616242c58323177f03c40144bb7871a39525b9c2e50461296652d8a5896bf1aa47c74b278a96333401480f309792c162a38e7a80bf014402f435394ee270c1a988d6869b2aa41a689c29583046c74248f99d72098412e824b1879153606d8676837f15347154079837e02cc03c88f8906320c47ef4a5b94b613dc52d850511912af627f88ea94b72c5427f88c689a3124429884d094b32c8c59884f911ad1a562768e1309cd05ee34a817a907b17a47e1417b82f61a14010854707122af2344d049064d)))) (q (q (q (ReplayFast.packedGroup 6 0x1ab42fa81791896132c19589a90302269a2facc6507aa108c63086ad0832317420f8c5b018a1f9462c8053064a380c62885950af2312c69a833d00321adc4ee8b6916e627842da8c668af3064c26590dd049e1cb462b879505ae3eb471e8c6287ab08e46328e0304ae3142062d0e10bea0f5411c8c5318ca0314029841f18b6117420c8c5d075a15e462a8f1505c2316471e8de118c6312c228833319b115e66298c65083231742dc85f5083e316c1ea8239018a014c3ef80ad0e861d343ca8e33098e15e46314d97866637343a68795099638ca3efcc5308ba3a446f0819d0332312c62c8c4d06661d1a2fac41f18ca314c63385b705a20f5411c87df08463184802826918ae1ab42fa87db1ab63dac10c8d97039631623efcc6518a616dc1ea82390c8a315c1348c510b2a26043a687df21be43862118c60a1bf1ab42f943d598a6319406290df18ce0f5462b8d151ab2314401d8241083220921eac3d518ba319432282471c061054802cc510b2a401286fcc5321be315c11d83d598ca091c2118c61083e316c1d685b9058603146ac8e03005631442ca81cd07a9437e16d80c50c9e0c123f2d0e1018a3564171819d018a014c11c826718ae319486f80b318ba11740298c670b6a191471e842308ae318c6308c5f0d5a131c7c787e50be94386171819d00a600e401d8c5b21c208e41338c5718ca437c62e83ad21c73a4463386450be143861718019045e0cdc6258325046216cc02980c5033a02cc224803b18b6437c62e83ad07f638f43c8842318c6341c630819521b9437e02980c5033a0b8c6ec50dd899604cc08950db883631826cbc0bb189e090c04880b500a61d0c10e8c5506520cb462c8c4b1e2a37bc22c8c670f06317239fc193009a0ccc0058d831b0e3634007821e801700240058d968e1f0afc16b82d918a631640e883330cbf087c394865e8887061c0c4843398960cdc62c41ef83de0ed60648c1883df073c0f085cd18ba31942d980b5014a00b412c80611c821c3c62f80cf0e7e315c14881ef0b2a0ed42218432a1b304a408e8c4aa1af16d463250d59aae1c9486a8325066e312c0978112a1ab336c6658c5d0b660ffa869cc610d6e05043568884a1a302d406680c9082e313c60c8c6118ca04f481350cf86da229a866c0cd189d432e3cc8c5284bb097463240118022004c0878729043143263c887931a0e3524087800f04311c76029871c872f0c941ae83a1072e3162863c35d218b057c0ab50c383120b143e54dd184c20fec6e88064a18301c41658d829b930b0c1648c571b92315285fce0705ce319a85ec26118c93a966bf8ea4a177015c600901900ba314401581d3005e00a46bf8c5aa17306a408f50b78b72319285ac259201700b47204f4b83a631447a58f59803235624cccc5518a2315c159829113313d2e0ed81d918aa07840638c5705660a4420a8c650b5a16544ccc253133124c667c900a849f093c4984e0788a23e7c63149319262314c0998f4b1c0e0afc04d82c1058a315462c81d907fe16cc11b83a1114d3d2e3c887951a0e1c5c08881130006023c0c9819500ba31646318c1905c63e7a703c93118a604cc7038c190172406438687250222044c008809907f1381e0998e070132114c228811318ce318c39582e51f3e1e041cc8c589c0f381c20f8c5a926304cc161832d039a3d647a587490e9a341c3ca893102213cb61628c589d3b096c80945f18b6a165475187e50be1203613080628f2f0ec440687971b023a8a6d5c0711e5934f6038807318aa317c22b8ea68f0731943228d0f0b7a114c2118c610d5a17d43ed8d571ab61e0a687c24718c91e0e1fd801311b918be6778c5a85df16dc12387430e9a1e0c31785f91a26317a11dc41918b9072e32285b7048e0b0c0e5800b000a074462a82df050e0a34147836d05de31343ae871100c230646878c6308aa064411d4d0f85be3e7a317c6450b6e0b0c31742ab8c8a16dc123823b00e201bc0058c55189a343c1b682df1b5508ee161804f103e08ec69e81cb03a231441478c5505563a7468b87869a9700040058d4a9a87350c62550b38326312c27281369b7f312c7578dbea1631e4c38a8ea3000e0182857c76105e142b61258c64a157191462b82d90ff542a62de83ad08a61002853c1a700aa335a433c0b308b6219a852c2fb019209ca7ffc6a307420e147ff4af18d762bc2851c31d063e426e021810094cb231453283571625279e84d84db13cd423e30e82f9211d428659f85011635136e84d837b14c1134e26d84d30ced427e84f82349b1302dc6c4509f98fe09ca523cb2312be03bc53b4a299452291a84ec6a909d5426e1bf837913f52bc635e86bf15e14266375909783520d0a849c6f1187539ae094811298fb119c79785cd004e103a5c4cb8917e130f60c384cb022530de2af88669867011c1f94c2d9a0e25d63898062902b115440a493180220fe2438c87112ea03ac498486b90d630b4618423f847e21f2611c4911cd6149211fc9b9036624620a3c23f1866051c611823f1866051c61b4c33847e094c12c82411879308e1238c32835b31f40d68c2283bb18240ee4c1d8b0e18d434f8c1d0ba1424624d9034a09b0f8c8244ff78cea19cc7fb5045891e13dc2565043840a0f9c5b44163892203a4256416182c2058a81bc5471be139f61f390789b9f) (ReplayFast.packedGroup 6 0x7ac0a2403b8bea00ec0cd8c4f01aa306443e8131827e438206ac03b0336313c09d85f510f900ee2fa8c4b0076319c098823501a904c612b8c5d104204c212bcc65173e0c940628c4f0076319c62585f503063d2c12b8c5701760b1c322812b187a044c17887610e5504c65cf8325018a313c01d8c671896060c229813104ae315c05d82c7187a35ba098c0a11eb1035662585f5030630647d680d5016e38fc6308c7d02620b4e683871300c900ee62585f505a600ec410887b825e3062410cc4b018a04ac62742d3814200646ac8c4b18320b4c60c8c4b025238fc43d8c6085a704bc06acc4f033a31640cf8c63033231342fa80ad1cd608c4117803b0b660c946338d5d08aa0b4c39580d50f8602e44104e6b989e067462c8199189a17d40ec8c5506ea0d844d54e3f983217d405b81291c7e319c01d81d318a200b402e870d0e4a39ac0c181a3003e034c0874e3f983204a405b85f5030630b411a8f2f0002000c0168d6518a20b1c1668e6b18ae38fc62a4f2f825217d411a80b703063cbc02e80091db13cbe7d6804b0bea060c05b82351af6357c62682d30346316263ecc1918c240142648c631102319261ec42318c2132c11d4b9f814202b45cf45f5847221fc0508d59007217d4628487f98ca098460c403b815a08c46328f2f18ba08bc19285b30306028401d887f183222046318451187a312c267900a987b11440cd8c4f016e386c20e8c5a910306a40d5819f18963584627487f98ca3564210803916d21654441403b9e5e3174056823118ca318411783250b660284440887f18c606a40cf8c4b189e35842658c3d1ab21cb401d87951c66316a43fcf2f18ba02b41178451098e42bc43f811b1895220663081a70356312c2748c63099221fa43dcc190306074c628802d134e21ec62c819d034e068c0d58c4f1896034c63180b7099201746a6810e90f730640e989a703b231541c98881189e0664626837510f522060ec8c5505960e4c60c81d3134e01c4628802d0096060c05b8d5f1102318c63281a91ac2312a440c56b1102114462e8e1518f942be2648183015a08c41178f2f0b660c9462e900b82261cb43ca8814a00b3184757813d0336313a7d6c13b189e066c662c12f189530b62298931882e3172410c82118ad205626783fe8e3308e440a819d034606ac6278c4d18c61c6403781290852306240ac239030631641698815018a099c6278c6518ae191405d832b05e21d643bd8398902b30640978c1918b20b4c7358c4f0332067c6268c6308aa20540168c5104c6035405c8c56902b06640698239185a38a238cc1a303563134631806f085230640538719102a4012214c45504ce319462b82c70c8a02ec85784288e3306ac63184550346313403780d3030602b460c80b7014e331438c8c5c814f029c6324235864a0284056822f201208d40e98c5518a201c41668ed5102a24c460c4ed5865631626b7ced51ade01c40068c55080216cc76d4e6b98ca358660c826118b20cac60c80b703063584628802d1af60174626870d034a1c946318e6b099e3eb26b0d0dd18ce306405b8c591ac23174805806518c61c340d2872521c7354462650dd9832029c1308c590656316405b81831ac642d63c083989ac309641928c19016e074c62c81830b9a3cbc76b823918ae358c46887610eda3582805c0b70306028405684cf08a2017c16982c50596319c62b8c550c9e098c1548300a00b074c6284ffb8c8a0bc278ac41118b5096662c832b1159035606a806f03060cac6b240a7815e02840538c1901220b3416982c718aa316462b8f15034e068c0d58c4f1896034c63181291c7e3144016825900ba1c3439287f31e6e3eb62648c5d1d7b105c6304e3f9a6e0e7c75e471980de38fc38c84c9005e3184701c41318b50bbe02c80b31d4e0b8c16c8c5518a60bbc62b4d698b6a35a41ff4815833a06ac627881518c524c61118f58803f076462a81d318a2007c70185cd03de24c462e4e03898a009c68e8c5d1bf3133c69ac6e518c53476233840e8b970b040678c56824b026c04882bf00ae0ec42e585b31ff6332c11b8c7f047231540118c51058200b462b80610e1a355c1fc84c5024a312c26780cf19f2318a092c1a70249172e04885cb18ae34dc85a8c508b970ec404d83fb0f2a1c5c0488c01058237e48138c550056076466585cb0b8a04bc6258d1d0ced336666c8c591a6a315404d8091057e033c6e187fb08ba115c62e8c6718be16d41d889a9183237848048d370472402c6284de1866e312c0978dd099b30b141698cd89a6b0b041668cd998ae319c067845d1b85278662d8cef18bd095e063826705ae08c46ac8c65007200ec5b4803b007216546288c4b018a313c133812b04ae220a4d4c267083e033c16b8c651eb208c44d4803918a216545b48257137526a613380cf1ab1269e12a8c508fcb032c6f047df88ce19022f8cc5b075a17c22fac25718c915e662f83d587620fea062c0c521c105e61958c4a818b03140bc826518a2107c62d841918ba0f543f28c5900a615e4625819b02460c840c0829a8af30cac2bc424f8996093a1eac41f018a05e4112841918ba0f54632826504ce315c0298c5b075a17d4625819b21c517d6062817904ca314462d841918ba014c3f28c59064a15e4870417998ca106462e83d50846318406287e518b2)) (q (ReplayFast.packedGroup 6 0x7641cc42b78562037c600833d0cee046401285c7056d0ac606f8023180208dc1588c5d07eb171c2e786768563300406f8023046e0f4c63385b301ba31341fa82b08873116c63143f588a60344011845708b6317c6318c65076214841fd87970f1a315439783b590be0d7414642d38ec2078a158c01d001e02cc1da801d001e02cc05a8c0101be008c11b83d318ce114c11782390b660374626806f03b21c0c00e800f0166061486641ef819a033c0648c4f18ae3064094902683b30ac400781d918ce0b1c62b8cd918c9076615882bf01a2008c0f7846708d2118c62e8c6318be0b4c11b832503b2312c2678dfb1a123e3a0ecc02305620afc16982371802037406f833d066e316479f81d885f7037419b839685a718f40f7c2b10136024415f801d0046003c60080b305a60a3462a82c10596315c62c871d0196306462782fb0b6617142e681ef18ca31746288d37064a1d3c19b8de1027609840708c4b000e35ec62642fb8c820bec11842d3857e007400780b30562008c60082d307a608dc320823105f60e847968c5687a7171473042d3804a0d7415882bf01a2008c06f80e1189610dc6268c5f05a616cc2e68c5d072e30d469a4397952a1bec1ba42d3846e0e8455f837485630074629827f85a2319c007845d1b91095e0a08c60846b0b4426785bd0cbd086e22981eb8ff631720dccc4f016a315c0948187064a003c12d8d630f020e5c0dc82d3021906e6094818701a2000c06990c5037107661658c54839b313c00781871c52043462c832507563c0c651829a833f09147c3419b88ce003c16d871c83330b6c6ca4183816e04f46d3413f8e9a356c3ca870d07f6001c0314131859a09fa096cd4904f1044e6d28c5a817704b463040a780ca1c3439282b080770934632401f84921bf2007c01f18a6319412580a718ca003c60c801f18a600ec62581a718b2044c7b5403b801e3064053803b18ae319400f8c53065a345462881cd0226086a053c74d0f2a31940078c19003e314c2118419083e318462e8c5b0b7238cc26384cb014e318a01dcc65001e30640628c4f003e314c0c18247058602ec2118419083e318462e8c5b0b720eb4801803b08a21d34631879503520ff42658c4a822716e411d40a78352312a007cc65003e314c126800f016e313c0cd8199033a312c6268c5906663eb409f8da31a0e00144ba400f801e007c629824d0306029c62e85b920060b3c62c811305a6095a053cfad014d044e0ce81a7189e04a462540a79a26317c039801f18a609340538c63001e044c63081311b4a380a098c073003e314c38687110e4a3b0c62c81a70346312c1588c4c8227007c629824d014e318c032870d0e221c947618c59034e068c6258c4d0992034c7c4400f803e314c1268093014e318c2288c5d001e1c3403284172009029e00f8c53030606a40d5819f189604c462c403b8136007c62985b908a2087463181a90356312c1998c58801f356c392809b003e314c05385b304320874007803b18960ccc62c819d0356313c63187f309923af201dc0af035200ec63140a78e4a024c00f8c530306044c62c80a718c606a40cf8c4b026317646274113833a069c0d181ab189e312c0698c630fe6113426283bb18bd029e057803b889a344462f401f803e00ec62780c50336331460c403b803e00ec0988c18807704ec00fc03b030607ac39281d918ae099c1318c651832007c440804b0226316463187130e221cf411a8c4f016e06f46b085690ad6312c63081a1189a01bc1e9864f18ce029c22a8d8287a702bc050848b082e107421c8c5d18b616541e94235833605e409f41d983b2035605d80b9189e031460c401f83d61c9406a803b0306069c0d182571896034c62e8719021e319c00f8eaa83b307ac392818303b21d743af87110e7a044c60c80c5189e06f411d80c5189e095c62c823518c615ac87042358352069462580d31c51076617480d5007617d40ec823518ba09cc0e98eab18ca0d6e0f18c66846b076460c81130e22012c0f5872501aa060c056825718b20b1411a8c7f18ca16cc4408c6308a2360c0068dd0846b0ba4139803a83b307ac39280d5007617d405680c504ca313c6328c5103c6319c11a8c5503b2336c62e825718b237ac147828684af060c0d381a30356312c0698ead18c507ae06a803b0bea1c343ac87db02263064062826704ca313c62b8c5103d6332c62a823585820a446f441eb8bea00ec63282650b66108c20f8c610b2a437a0f1c2c71ff5044e632803b0bea044c62b82631c3a3142089c0b9204d035601d80d51832078c1318c5718ca02e4089870d204d044e06a803b03c630641318c57064a060c3bd872502263164162839883c7035460c83250bea314401680630e1a1c940898c5901aa00ec6328221064a02b43bd8725027e313c6b08c4b034231346fa8145957e315209fc19b0332312c6ae8c4c822706740d381a3189e438c62540d5807608a419285f504ca03546258c65030604fc26281130e561db41ad882318c223442f185df11aa233c210905a827f04fc62681a518c6232426784c921b6317209fcd5d0e561db441190e081ab00ec132832104520c940628c4f04ce315c05d8c510bea060c0578c01034e068419e811b18b231340bb8829113623244368105105a23441628c5d07ee0fd46b58e3503c6) (ReplayFast.packedGroup 6 0x53463382db05ce0b841728c5718b2315462980d506c2013c0bb819118ba17146318db918be217c2268d548323007c0a68c6705b6315c1728c5304860b9c62c82e118aa384400f814d18ce0b94629804f01ba313416d8c5701aa0514058806f03b200946c683351b0505de00f814d18ce0b9462982e118aa0b6c62b80d505ce316405880dd189a037c60085b30b86317463282470a45053600f814d18ae0b6416a82d718b2315462981770e8a06442d9832904f106460bb8745003e053462b82d718a60b6462c82d518aa064462e83291009064600f814d18ae037416c86270162009420784df1c9105de06e8c4d003e053462b82d918b20b5462a836105ae314c0e880b103b200946b382810bf20cba0a6c01f0162037c012802318020534629819118ba05dc1fa840f023208ca0bbc19118ba053462981771832096c02580dd189a007c1718c5905ba315406a81450162028c03781d901a200940078227067a103c6c18d5309ba1c440af8c6100ca04f40e18c4e832305dc60c825b0096037462680d5028a01bc0ec84530e421d8406a81e318c905de06e8c4d003e053462982e318b20b7462a836106ea097406a82ed18a209944d5414d9a1e051400f80dd189a01bc0ec814d18c611541dd80d51b56315416f8f2b18b105360a68c2d08a60cf46308c5d0b66104420c8c5b183231943228e370e2a1f74712414d809e03540a280dd189a01bc0ec87210ec2053462c8177183203146278813030b19146324177828a0374626806f03b2007c058802502ee31742de8f2a82ef139420785b31b89053606a82ab18c9051600f80b10146037462681d9003a023c0c88185031e318c6278c5919f2031476082e318ce306462b8c53048a05146418c5c828b003c054c2ef18c9007e00f80a918be009421b40a9829a319c0a2801d001e007c05980b50562314c06e8c4d03b2113c0548c5d0b7a05dc6278185200505de05a80c519063062054c14d18ce113c0a2801d001e007c05980b5015231641588c53009e037462681d9004a05dc20785b318ca42ac77a8633030a1fb46278d8d0fca08640e58c5682ef0534633844f003a003c00f80b3016a0ac4629804f01ba313403781d9098a137c63181910a4202743e0855a829b051400e800f003e02cc05a80a918b20ac4629804f01ba313403781d901a2009401186e518c6064421b8c5f089a027439087311a92217c1ae828d18aa37dc6e64145803e0ac4629827d18c9007e1588c53215a0ac46298145003e3154224804f01ba313403781d9029a3174232845f08ce318c62f8c670322148472285f90e461c343a58256829b0ac46298145003e31540e88449009e0374626806f03b203445ff8c0302ee319c234846318c6317c0c88521076202746c18723103e1cc46c0874b0b7616fc42f814d1f1e10bc216835f06c613342fb8dca82ef074422480dd189a076446e85bd0e9a36ac3ca8191075e318c1d8846118bd051615880dd0862051460c80b9016e315c62784710b910516626845718be116c631852108b2319c06281770baa03146278c5308b231742de897d036a11c45e8401f88920ac462980dd189a07640a28191030a318c627846908ca03146338c5d183216f400f4145889202941588c53009e0374626806f03b202743908d830e6235246c0814518ce0adc22f8c5d0b7a0ebc00988dd0472343c62b900f06090ebe22483fa856f0374626806f03b211241588c53009e0274398814518ce360c6c080d10046317c146835d10be318c2328c5d0b7a0f5212bc449085e0ec41d78c5d18b610542098c1918ca095c1268064828b0344011846908c6318c1da8c5e8153037462680d100460e4c15b84c70e6202a423484630bb2318a054c2b70862037462683930562314c06f8023180202a42d985c318ba319413e81450a47063c0ec80251b560cd6225832f886e317a13ec00f048e093462b871d183102a601285f50152053e67d8c5e8153009415b85f508620374626806f03b2063c1588c53009e037c00e800f016602a43908753098e1dfc398839301a2008c5ff8c01157e315437181d106c2354c6fa827d0cee1c7c0a78383066a0cbc2bf860b0a4517d606e8c4d004a131c398839301a2008c63184370bb3317c42f8361028902a60548c63089a173e6dc8c5e8153171462e80a90896317a054c641090202a22e2c4e51a39131e15b871301ba31340c7806f03b20ac4629804f0862027400e800f089202cc2638c630ebe1d241c980231bae032462b8c19048a0bc432186410b661d0c0a244c788a2317406790d118ad10c600e800f016a365215bc2b718cd0fde3f48430856f0ac462982b7077716dc632421f9c02087a19ec0dd08aa114c2278c6318ba317c26f83ba856f037462683930562314c0118abf18aa0ca413c87490efe37d2158c0dd189a01bc06f81d918020ac4192833718b2063c15b8c5d00a20cf411483d318ce0bec453845318aa0d841fb87210f0237d217ec2fd189d0fde4538c55002e007400780b50166356422b8c1918be42f42fc89ac867b0ac419b833d003a003c1fb80b50166117422d86ec87ef037462682b1064a0cdc62c82b718ba008c11884c718ce08e4028818f023201bc0ec801d001e3a4422e8c4f0166032460c813b11a223241fb8d3a898f01440c7806f03b2114c3908781031e))) (q (q (ReplayFast.packedGroup 6 0x65426781d901a202a40058d8682f300ec62e801f1896034416a82d918aa316419981791bf5043e05d8c57003e312c0ca803b18ba133c04e8c4d03b2034400782db086205346c3810f064a0ccc6278c5901960eac0a981c2829b009403985ce821f02ec62b82db0862007c62581950076317426781d901a2063205dc01f1896065401d8c5d099e076406880d5017630640628c4f029a319c087818d82561e3a087c02300e231540878db6829b035400f8c4b032a00ec62e84cf03b216f468780b8821f0274626803b18ba007c62580d106ba0db462c83331bf61df45c340bb81aa007c62581d9032a1e6205cce471ffa100204ec0bb0172319c04e8c53003e312c0c681d9001e0b6c218810f0e3a1e6460c410f8172319c00f8c4b031a01bc01d8c5d009a0764224846308d21c8c62f8c630f2a0ec426783f88177007c625809d18a60cb462b80bb013a314c01d8c5d003e312c00e800f021e31640a684491c0e02cc0668c190d6a313a0a6cc57021e316406a80b918ce007c625818d00de00ec62e81d901a237e46c3410f8176035404e8c53003e312c0c6806f009a076408790b50e41043e00f8c4b003a003c22480b30192033460c8f31189d02ee06a80b918ce0274629801f189600ec62e802501620b9c1708c5918aa0ccc19a80ba81730274629801f1896063401d8c5d03b216f4229810f03de315c06a878301723064199814d18b107be08780b10076317404e8c530b7a007c625800f05aa0b6462a8c5903a21c3c1998235098a132c63181cb86d63182087c03b18ba027462985bd003e312c087832d0151043e00f8c4b013a314c19680b980763174229801f189606340ec806f009a1c8c3ca87211a92027462985bd043d02a601d8c5d003e312c068801d001e02d4059845b08ae318c71d8c5e813b00ec62e801f1896034400e8023001e02a404e80b501aa315c16b8dc30332375c11b845718ce318c1928c5f18ca16d471d409d815202e400f8c4b013a0b7417182d718aa316462b832b01750276037801f189606340ec804d015202e404e8d07007631740688023001e08dc1928d871bf613142658c6318c2116c1b540b98076317400f8c4b003a008c007844908a611446338c6305ca3a446eb8237016603240dc8c188153050c00f803b0152050c05c82e3021e007c625818d00de00ec62e804d03b20074007845d18ca02cc0f7870d0f96114469a414b8aee071a087c03b003e10c405440b98172319205dc03b18ba007c625806f031a03440ec8d87099631842678c63009a1c6c397814b06c2057c71a8dad189d02e662c81430076007c625801d001e02a417284310172112405980cd03de0324627870d18321c946a88129064a096205cc01f0076050c05482e50862312c0c6806f009a07643908781028a37d41cd8c5506ba229a054c3270ba219d4071403b815200ec0a28c588077007c625804d0076300405c810f18a6072c626818d03b201bc05d87210f8631942e68c670b66003c8558632817702ec05c810f18a6089c00e800f016a37620e5c0e107e9044e00f832d189502ee054801f1896044c05d414d85b20b7c62b8c5501aa09146d541138832306401d80b901520c9400f8c4b009a008c2e68d9f201208bc6338c6518ae3154171864501aa097c62c81931d9e1d84809410f803e312c19680a8807700ec20c8c188077007c625803b025e043a01dc44901520c94011800f0076028c632825f049a315c6e18c52807708e4117803a821f043c0498064821f11240688099003e312c3868725021e1314054800f082e318463284c918c6037462b825f022612142b341138e2a1d843868d5b0126112405c811318a617341ad4113817216cc054801f1896007400783330e8631647538c5481bb007c625801d001e085a05cc01f1896034401280dd081e131420b841918323abc05c80990126043c6a681128173009406e84191832104462d802f082e007c7578c65081e131462580d1003a003c0e58c63032a043c0a68d07016a02e438980b318ae018c16b824d18a5072e06e80a9003e312c00e800f0396315c10bce0d019e31646e1833318a5072e06e84191832319400f8c4b003a003c06a814d030e064c6278c59019a33e41778c66807700ec629414d804a037420784c5003e312c0ec80d10396043c0a6878e8397007c66240dd81520c9400f8c4b004602c411b80bb865a314a054c459003e02a468387130832306405d8c5302ee315c0e58eaf0826037462d41cb81aa409c6324113882e10440894177801e0b5c3fd40bb883230640548d070e261cac6a481d9022202ec62b809302ed02ee0ec803b0175044e7578112817702ec0304111848a067c05dc005042d02a600f8c4b004a003c60081cb18b202ec0ca8187031a318c6278c4d018a038460c8111081e170c06680a918cd044600f8c4b01a2131426b8eaf022102ee00f8c4b01a2043405d887a8397007c62580d10326043405d8c19082e3aba0c8c24d1a96206a05dc0c5083602ec6274177803e312c068817705b60b5c16c82d518ce314c62c8c55082e31942db82791a9210643958c191d5e389a0bcc72904f105de00f8c4b03b2034400e800f01661c7405a80cb1832313c0948187021a35940a6cd0700023e120a2c01f02f1037671b8c64803f0764068802501ba3134037801f028a) (ReplayFast.packedGroup 6 0x16d46298c6705ca3652084cc5d0212312c064823900a6003c0c1817900e201cc4288c5518be115c0598f9b05c217520c1c0c90472014c005800f0892114c0598c6705ca0b846298c55083e1d0c08f8c5b0e9a13143ca8e3282f30314627817918b206241628051019203546328053001e430c3ac81e318ce117405982e52006314a0bcc0c918ca37bc63385b50c8a0b1c22981790eb21e14319410983063164195810904ca3144211824f18c1042662c832b02120cfc4564183818a313c0c380c901aa08e46328053001e34f40c18c5304fe16e41968783217e206a0c1c00f00a6032469e8239018a313c1718f9f0166318c22e842918cd05e606a82f082ef03540de414f832a065c219414d80b631920a5c00f1a1505161ae8b86827f362c631405b98ae097c09f87130ed6016c0518141213e0c94411413f816a04fc6288ed718ae0504813413f805a02d40c18061189e09440658c56825b091416180d50016003c3888d8d00ca044475783250239045662581931b7d044e0a08064821f350c60c400580aa016c06a8c570126024405a800f00c606643fd80d118ce31743c985b51a921f74087811318c209843568d690be600ac002802d0b2608646288c5303a6098c1094113816e313c007857a821f002c0078e048023035462b800f00b6018c3fd8c5d012602446258cc50022133c6318dd700ae098462985b9065a04fc10e4011998a312c06a8c57001e016c03187fb18ba024c0478091021e318c6eb845b00ae314c13e85b9002243241fd410f998a312c06a8c57001e016c03187fb18ba024c08780d1102a015c2dc8c52821f1e443ca8d070e2e3cdc001880c80c7306406a8c570126002c00782db05ae0b546338c5318aa16dc12687430e9a1e540318c5d1d463b1c09f83ad098a316c08f841d1d5d018e60c80d518ae0b5c629824d05b6319c2db82d518aa1d0c3a4877f05b2316403180dd8016003c08f811d09ca0c94631885d0e8e01361ae804c80c7312c06a8c5705ae314c12682db18ce16dc16a8c550e86356c38687491a0e0b6462c812f1c52000c03140a9983202dc62780a918a6035462b8093016a08e400780550332319c2db8f6b1ab61c342bd8c610282018c09f802f1e2a3172068c00f016a035462b819918ce1fec0598c5d08ae3a8c1d88c5e8153035462b80b50472003c02b82d704c6099c6e181990ff6314460c845718ce317401680b718be313c1d88ea30f2a1c5c03181410af6318204ec2d7045e0cdc625812f02ee317411885b3001e0eb4017809d18ce086c1fd87950e2e42f4031409d80ae017e007801e809b0574626403b80b2003c1fb401f819e0662006cc190126026404d801f001e003416d8dd6803f015c865400d989e306462b800d0892003c05986e5037230640948258801b0b941738c531e623162005c0250076317400584490669002e04e8c4d003e312c0ec80d1003a003c0058c63009a02a40068c67029a11a405980cd1bca03246278c57183204a479c400d8016318c054809d189a00740068de518ad003601d8c5d00be314c2de800b18c602a4006804d003e312c0ec801d1a1e02e40c38e3d189d02a6026805f18a600ec62e801f1896076406e80a918ce16f439f8c5905b20b7c62b8c551a1e1d0c3a687951d9242a44f040dd8162013402f8c530016318c01d8c5d003e312c068808f01aa315c06e82db05aa04546338c550e5616f409640a9809a017c629801f1896076406882e705c2316462a81930666374a026c00b18c600ec62e801f1896003c26284cb18c2013400680b106d5013601d8c5d003e312c02f8c530016318c0ec804d030e064c6278c59018a1b9460c8c670492320a026c01f1896017c629832d009a31640058c6301521b94633404d8076317400f8c4b00be314c19980a918ce053485b801f189607640268d831b1a360402f8c530076087c62e40a980be314c01d8c5d003e312c02681d90b7a02a46c18d811b1a087a054c00b18c60094039814e80bf002c631805f05ba315403881d905ae315c06a801f189601341718c5903261f2c39c87210f0202c4068800f0152313c0c68193098a159c2b481bd02160e62054c05f003e312c058800b18c600ec62e80a9098a132c630857719e502a60628c1900be0b5c62b80d5003e312c1718c5903260b7462a80710146002c63181d901a2003c3c7814b1d5d017e0058c63001a00ec62e801f189600740078e3d08b6313c059818701923064094805f098a132c0e5405f807631740ec805e801b007400780b51ba9002e04e8c4d01c200ec62e801f1896008c60084cf0016314c00682e301520c9411b822f07a608e4633810f01aa315c69b826718a2319460c802d025e35a2087c09d189a003405483250046002c62982e3046e3a7c62a80710b66007c625819500763174267804d03b2034400e878f0e461e544008c5f02563ecc62740a98016314c00682e3003e312c0ca803b18ba133c04e8c4d03b203440548d8700e2433c62a40a98076317421880a8801b002c629803b18ba00740078c59028a003405a80d518ae066416b80a998ce435c054400d98b200ec62e80d1003e312c0a28dfb0e5a1e546b6800b18a60654267804d03b2008c6c390c1001a315420082dd0b6608dc05dc6a30685002e08980bb18ae00ec62e810f18ce16f40bc801f1896)) (q (ReplayFast.packedGroup 6 0x116400780b305ce31640cb818f18c642cc626405f830e313a02bcc67000e3174002801f18a6013460c824501aa105c0968c650eba078a02ac00718ba0164002801f18a60b0c0268c19048a0354007844900aa015c08a8eaf18b23a9c62a805f18ce104462d802f00ba1c346328d5b0b6e1d0a02fc05f18c6001400f8c53058603540268c19048a015402b811518b2001c62e805919f1017e002801f18a60b0c06a804d1832091402a8057022a31640038c5d00b2003c22a844d18ce317c1738d7080af001c4984055800e317402c804d1832001400f8c53048a002c007811d023e0c942728c6308aa11346338c5f18ca35c41708c551b9a356c38680519c6e3c52003c00b001e015404c80511c0a001a02ac01f18a642dc00282c3009a306412280d50df9001e028805500ae112c0038c5e80af001400f8c530586013460c824501aa014e85b80b8800f003c6b88005003e314c161804d1832091406a8c8318ce319417085b918aa1d0c3a68d5b0f2a1c341fe8007033d0146002801f18a60134087401f803e00140268c1904b60b946338185057e0b9463382dd18aa014c06a804d1832014402b87591d39015e3c2863080a30b9463382dd18aa013460c80d508a63174208805118c9014e0268c1901aa17e462f8cef18b600bc03087150ec2061474e405198b638dc38a87611d39007e002804d1832014462e825b003d014602b800f1bb1007e02b8c65000a03540268c19001e02cc22e8c6705a642c2002cc57000a3192008d0d9189d001600780050022314c02b814b08b231742da801f18cd0046002800f0b6e16e46338c5d05b61c9a002c005009a30640088055189604bc41a4011800a015c02a9007000a015c0268c1918a60154625812f065a209a002c04d1832098402f8c67009a306400780050022314c2ea82d100a2371c0598c5500c60b643a18c590e92356c3bf870d00ca03746258eaf03260ccc6168190802300140268c190016003c6e184490812317422b845b19b2317c63180531a6e3144047811d0021014e0268c1900e60b5c0078c010452053c38180b705f90016007805318a6052c16b8ed718a2001404781ea800b013460c800b001e30040088005111a047c0a083370d52318462c84d5015202466978230811f013460c802d1c82115c62f405380be319c0268c19001e0b440288dc70166315403182d90e8631643a48d5b0efe1c340298c5d08a61bf2029c04d18320194030802f01ba316c2098eae80a30b440268c19001e02c422480510dfa07aa028c04d1832002c007801101a21e4c6a48dff02390136007805300a2319c02680c9011e315c16d80910c6e02ca047c0c9009a16cc20c8c5d00a2319c63280530016003c22e841f0166316c17282e105ce0eb46298c5518b2108c123874318c21d346cb87951b6a312a026c0c9011e01446338053001e0134049801f18ad024e629805118ce014c0078d9518ca091c20c8c5d0b72014463380c5189e0b841738c5518b21d0c6868812809b106462e8c65011e314c2dc804d0c86024462b8247137902460288c67009a0b6c182408f80a2319c029800f05ca03246ca405198ca01442da823a80a3319420c841f00a2314c0478c5104822092047c41918ba114c632804d083e316c1d683fb0f2635240288c530192014c007878318ae023c62a824b0e85023e6e382d5055211cc18040518122214420c8c5d08a6013420f8c5b075a0fec3ca80c900a20314627800f1db63154166809308861c8c06a8c571b860b5c76b84730462023c0fc83008127013476d8c5518ca38bc7b08c570566314412982911335024620c8c5d08a6013420f8c5b075a0fec6c080510c4e031462780530016003c2ea80910072074c014858d0ba23d043538c4b1a6e402469c818718ae315462c80d52181024631384190baa31742298c65009a107c62d83ad07f636040648051018a313c029800f18a22da404789a920123e6c62b847301aa1914129883b08860b1c6c1408f98ca013420f859518a2106462e845318b60eb41fd878d1ace03240078c551332073c6e182d708ae11cc62f8301051e04c2026c4190472042462b826918a2099c629800f18ca014c0ab801f18ce16dc4c087490efe023c04880c70016024c6e3871d18aa0b6462c83290e8e01341ca409398ba08e40848c5704d231441338c53001e31940298157003e319c2db89810e9a1e5404984570af1055e0848c5704ce314c029827f18ca003c0848c5702ae1c74224826718a608e40628c4f02f2319c0cd846918ba318c2dc818b200505e6632800f0212315c0ab871d0892099c629804f04d2314411c80c5189e16dc4c08d8d02f2360c0c5843882f3319462985b70c4e01cc4288c5f08be17520abc10918ae099c629823918ca031462782bf05b60b6416a8c6718b231542db81891b56114c11d4109883204220a2c14502ad042606480d50472031462780530016003c62e81790212060c633845d01660b9417082e718a6315462c807103a21d0c0c48b710e92114439e8c630376057c7b8875b1899060e62e823918ca19140c1841f0be1060e132878318a5042662e817901aa08e46328109083e316c1d6818318ce078c3c58ea28307107c62d81790192014c007845d01660b941708c5318aa1d0c3a687951c6613f4870417981923194029800f0b72) (ReplayFast.packedGroup 6 0x4fe35f830d0ffd04f627a802a82670d642f6834f116904c607380eb129d04b634f855f025318f43734127a13a3c3c08c8eb4824b247c1bd893c823b19f474641158032008c080411385c6383a088c0f701e21b22087c871021e03a407788a4821f239c0738a80821b1afc7de41099b621baa06ec1a705c60eaa06ac277005d034e7eb85e481a30f2c36f40cb81b63ee2062c5fd0eea0d9205cc37d1cde34aa05bc0d902b102d635086f10dd102a62808d9c814f008c00b8210814b39942d6409f8c0e20e204ec61d03fe40a204dc6f105ea199204cceb1207239947848518812f16c436a8322812b0f2c79d40938b0e1e22047c31d1d06082408c802880e7017c599406f88163ec202fc05f0d1a1d4459240658cba196429f8e6880c71b5418e406188162eca02fc05f166618fc3468b250d1e385454e83a91096335a02ec53f00b9017e3458b3680bb03a4734405b8aca2b0202bcf3d00ae14142838b9080b323fc8414005800a31e4638829118e9015e79e8bc31e7a140c5cb405580aa241447684f511ed015602a88ef11c5015628088e080a719cc1a14051815a08c2026cc05180e05ba025c60d0bba160432387f70b3100ee1e3898a805f181474c402d87c22792015c48f079614f4255401f92e614fc29d8baa802720cc36e8baa80231b343658085088d003e35e867d09a100363388340801718841008e708013049c09981411841001e1738ebe800b001466082991969001614f82951961000e16d864f060500060038c4b003e3b5400f83250022314c00480071896013460c8003189e04a40008005016a028c005800f001a34dc628802d0b96017462a870d0e4a004c06981cc801b007c192801118a600240038c4b009a30640018c4f0252000404d8005016a315c16382c1001a319c62a8c5d18ca332c09285b318be386c317401f800e312c0268c190006313c0948001000a02d4005800f003e315c16082c518aa3164632902700261c346c78c4c80230004005800f059e0b2462c8c5500223134009c36d02b900460038c4b000a00240268c190006313c09480b5014d003600082c518b20b0462a82c718ce0b0c629809b012e001c6258005016a02940268c19001630042e68cdb0672041409784c5217643543864001800a03340008005001a317c0088c5d014600ea006c00718960134227844d001900460038c4b000a01342298451019a0036633800d18c50026026887e8003001404f804d1832002c600801100a2314c000823900120ce412d825518ae31440e98013013a316a004c239009a306469c89a68003001c625804d183204bc0038c4b0002017c001c0cd00090006008805118a600040298c57000e312c00280b5009a30640258d5f0056000c017802d1aca316c628832500ad00060038c4b000a02d4051804d1832003c038806f012a00040048c55189a01741b6870d0e4a37dc0864051809a30640038c4b025e42b400880071896001402a8051030e4332028d0ad00a2001202ac0071896001405a804d183201c4037809518aa31346358d4e80a7001c62580050196313c0c38051816a013460c804b1a7500460088c57003f033c0024011803e013460c801104a209140298c5103a6314a008c005016a013460c804b000e312c62c819300a2360c6c687cb0e1a004462983330221004600f8007189631640c9804d1832012c00280b500a21f2c386801118b60154015802d18a2015e0e980050146027c0268c19001608dc2d980291a4a0ecc62f8c5d1032319202ac007189631640c9804d1832012c00280b500a235da008c04d183200bc0084051803e31640038c4b009a30640388001001231540288c5103aa014c008870d0e4a04bc7144053800a028c0268c19047209141178c528023001405a804d1832002c007805d019a0042028cc59009a30640038c4b025e013460c8009000e312c0c98005016a0cac028401f803e3162028c10d1a9a406200fc01f0012000419280071896064c00280b5009a30640288c570196313c0948ed91b4d014600f806f189a002419280071896064c002804d1832002c00780cd189e04a408689330e56057c3c08144803f0c940038c4b0326001405a804d1832012c3e58d830e7235b40038c4b0326001405a804d1832012c005800f019a033c6278c571aa238d462690c71b11004e0e98ea4800f0014067801f000e317426e804d1832315c0288c53025a1cec00f800718ba139463184dd18c2315c0268c19000a0334627813d031615ac0bb400798ae014462982c3009a3064122801f098a001c3868d571ab642dc10c801307f9001e0268c1918ae01446298245003e131400280b500a6318c26c800680a70b0c0268c19048a0014228805303164332029c005016a014a028cc57003e001405a804d1832002c007811d0d52096c028870d217604ec866405180aa31740268c1918ae003c005811d04b60cdc62c82c5003e131400280b50096355c632805100b631846c58c6308a2053c7af4051801e002c08e801f0d5213140268c190b6608a4028813f21a501560268c19003e001460084dd09c631841fa814c80a311446ab83fe803f002c007811e800f044c630400580aa001c62e8059000a007c62982c3009a306406a804b001e116402b8c6501660b8462a807100c2360c388805080c3015c0038c5d00b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c74a866e859b187c73842cb97a215d45d242658072099403542c98cf619f45d7424f91aa2c845ab8b3b16222574074842b049d0b1635585e904f90b0e28a854309850b0666684c080af2fcc620405580ae0152159c2b30acd003e1be800e857f1bcc75c42b78a6a2c5a133c67504cd0ace37986e8854b13dc28089ce84fb2d345ad85ed138109a606b8d73023d098e25c8cf6800f1bcc7ab80070af9094e46a835714e907a61c581fd0645073e6708d450681060e27b8abc828b098c4b5853b16f504e67d48e53005d04d67f6853f0a7a25b2090c49d093e20dc5db40e78a7a0f2c2208094817f0484526860b17e901c636786d5017d00c6018827d0d9e01c43588b4680e301c43678031054902fe17c80e70ca101c6018825300e22c8c36b8e7d0062094c5a78071164602fc3098138817f094c018814516b601c4591849b0dae02fc5aa88590daa214c285907901ca04d42f089c3090e1044350809b10ce15942734135817e00c45aa8581051e1ae409a818303c207a44e1816b85f2107c1394145806201c41298b23017e2d5436b838f0d7a09f45b781350cfe0ddc0a28b4f0bba307c84541458dae00c403882531cfa2c8a038c6cf00e213cc74585030062235a038c135006209f41c7838b051e01c412986b90292257a038cb6f0d9e1ac424884a70cfe0ddc35c895f10ae291c1348ef1001e3dd472c87a30f5a0b2c3db87370ed2149c725816b028a15542ab85f7036a073c03842b18c1a348a140c1b3050104d612981348503140c39942798cf6183408641578cf6213209ac38b006229da073c38f0daa08047cb81f902ad02fe018838b04a629dc13e8031071e094c81780e70d4a0e2c36786d506ee0a3c33f86b9167a2d1c35f830b029204d45238b23092209a41b3839304f202fc3dd87bf0eca1e9c0a284af03c239c440e8597169d09e62a886ea84d31dcc3bb87a70e6a1efc778816b0ad602fa007c49102921afc0078e690ad602e209ac03104a60a3c35c80e7167a052418586bf04fa19fc1c7902f0d4a1b3c36a8377026a207440b87bf0ede0d9c1c986eb0aa214a45ac842b02733824589413596b2181c3048b4f1626161c77d40e78d9e0e2c1c7803112be1acc49a892f069221b2018c03104fa0e3c14081350d560e2c36b837701ce0a6c704907910a60fa41ab8b6f0d7e1aac33c825f1f6e232c07f8a650292035c3098e8304d2205a073c2b3026a0d5c46382b1026a09f41c78b6f0502039c355838b092204e43d187b70ede1b3c1bb827904bd0ac67da8134806309f41c78b6f05660a0435f813501ce1b5c36a837706aa39f40188b17136e14047cb818d16720f1c5838609023900c636b81351cfa0d5413e838f16de0acc140830b0d7e039c1bb828f0562052401842b1871e1b544a782b11232124410082be80630d5c01887730f4e04e4463403186ae0d542c9830b0d7e19e41b38e590596231c2488501027239a43d687a70e6e1eec725876902da17dc0a280310e810ace09a827d1fa10a061c38de3026b04d41c5827d0d56039c1c783870d9e0acc0e2829b14c229b453586a90a0e06cc0a48d2b05021cdc3e68d2d0aa21bac1d4815b0a16324a159c38b113504e62808ef0826b0e2c1c7892e81cf09f41c7838b05660adc09a80e7125d04d609c88a30a022272073c0e7026a0e2c159889a81cf0adc1c582b30502039a15fc5b11ce216ac1e389590afe1a2c10f42b3871e3e2c15982b78dae039442942b3871e04c609888c681cf0e1c1c7838b127a298407388ba85632554280894e82af030c0ab419d8d4215743758ee5033a0422155c67501c7046407142a98a6a232a152c6b11679075648c85ef12b9014e02982e303a90a7e2ae8db2853307c40ff8028850329ac44d873314cd09fe24d86f484fb1574287838f0dae1b3c2be81c3033a30ea0e1c9df038615f213cc30b02920d9c29383930aa23b72134c3931885099e07186c884c714e42a0898884b31b4412c426197da140c5dd425f925e21b41ab895e84bb2b1c3038ac884b30fd41a2425784ae2424303890e84af18343028906839b07345a142538d9e1ac20c4c089169d03363098188800f0334003416b870205aa0b1c53102c5093e2988c22849b1a14848424b8c160a920bdc59302f505c60b88d3280bf15a402f40dd866e0372123c28f09b5000e067800284831a94206423b8a163a02096c6f3025908d635090848467126c82841a183423502061c0c3088908be30a8a1e844f0e345ea421f8cfa19a210ec6bd0ca9086e30986da84331aec51f42178a7a11ba0b8cceb02e1084e00b8c9883df1a1c78d41eb8c0e218a0f1c6211fc907660218d2882e7069406c817302b10756339834483a33c8c0898d32839b234c0d9895a839714e41e585011d0d06f629c857283770ba432641b98b0204f42ee86570129067e30e8e2083371a0c77f41998d16177c30a8d9c832f183c32341958456077a0c9c67d1cd10646351906907423e8a0c7c40b1f750636100904c831314f480b405d8cfa01720c3c40b0d4a126c273418581d21c2a003c45d000d05ae077853f02d5060e2cd8767028905e635284ec82ef181c811416f8d46346a0abc2bd05660e1c6db414f890614720a6c549097501c60388d92829713b406b8694828b0c2c1bc831881230d0c1a282e30121050621589f90bf5) (ReplayFast.packedGroup 6 0x10de24384368bc334845af45c591a22c744ac835714e23b447ff85c515ad176630a8607149d173e27d85011725173676880208b9740445a545c987b210a22e2c281166d16fe2ab85bb8b762d242f389ba824b04941be838313f516f6013801b042116ee2ef85ed137913d635f84f48b730fe433b45b787520e9c2ca45b5898216ce36b831e83bb05240ee45978d0a0fe43a7459588e609f22bdc3c71c61156e4e384fb1391155e08684730aae08b42ad86a7021a121c2bd9097016515e605381d88aaf156c2ab810d0af241ec699457b83560e9c0594579821a15ce20586350ba915ae05384a48ad30cfc5e7455b9e460432200c01b080115562ad839f0aa9156e1a381371eb5155e241810c8aab0d14295c11f01ae0c7a294c6750b1a12f4272c0fd09c90ece1a083b3072d148e298853715dd142681f832712dd13b619f8ea088d3412c25e426d883e09b2220c1d9098109f624380b282bf13bc2738d330752111437f410d82be04342f485df16a5057e08685e90d5609f40af810d0a560ffe11482410d520d142768526858b137c33a8229081601bc3358e7709de18fc02d84410166019c21280cf0a45057e08685df0bd22d4c0af855484273774271415f821a17a459782c504521a9c0af821306820d140d3811f01ae037c80a421384260ffc08685e914ea3b4428489bf15b6333c35f8b21091e0e52162c66d0219084e41e810c82bf04342ef85e916a60434162810d02be17a45a2415f8aae14ec0af8229021a17a43538679107a29d47688509068a149c667816f137e03d410986d708d21f54578880282bf1aac28e8229021a17a4294855702be1a9c0e28345026e149c273816f0dfe035c47481608aaf0ffc2aa44cb8d7e132a2aac2c502190ffe08683ff0bd225721ffc3ff021a14ae2f482528a5314a45e084ff120514a628384fb11e9149e11484e704dd001e2ae80068a47011c1364521877a1092272c0f5005104365a6810d09c9147e247805c821b17bc4dd810d0a330afc7d583a907f5001e379800687ff1a9c1c68ea1003a0c7411483ff06820d141208ce6821b04345a645178c7e18f4059410d8bde26ec0868089071a178c750831d07fe1e745a4410d969a043428b85ef1375145e04484e50a1334141018ed1070a1a1c3538229068a084c1aa8443077a3952276c1190821139e27782290d4e01a41a08345074e385a086cb4d0bde26ec4ab84e7169a022476889bf167e1a9c11483451da20d041d383a909de11243ce841104260ddc70b80691c5a19e429d84ed0fea04343f584f58d762bda277c4090c7a3ec2276c79d0d4e08a41a281c51da21ab435586ff04de0ba4474841101ae037c08c821302c21b5c28e84c108263ec4313864a89cf2d34272c5e31691138e6348d1a89bf08a453d44dd928214fc4c244db819640d226bc6d30975134620884cf89421102266c2031a323c0c06c8100830b14140c2427f8a1209fa265c37b1de5132630d8c2e88df09dc23744c79da60a2a262c1a9034a0e5c1a344759f420d1a026c0770099115679184551a6511960a4849308c911be21584930292349c295446d833e0082234c32103c2080c0f983f90582322c819446788720c82232c9f91d51118e28f8e4e88c33204374445f8f9e1f844304007800e1b9a22cc69f088619da22bd07f10c911560d590890755114e1c584c10646127c24e820903ee00a217bc2f305ee02ca228c563016505766a3815d0ac23d5a094c6a10ac604a2097cc49025e323a227c51709dd0afe1d382be81070e3c041444d834e13c2225c22100511126135871d04dd0bf6311836c81830454191408b8182022a160c2fd0581099e17e8266800f0bf4003405785fa015a0ecc2fd03b1048617e812085330bf414c444585fa4002052c2fd0149023e17e808e81970bf4065444385fa1b22220c2fd0fdd044617e8110824f0bf4093443985fa3a9221bc2fd10cd10ce17e8e6488630bf47e341c185fa070204cc2fd0131089e17e822687870bf41e1442f85fa2f82216c2fd19bd10a617e8b2688370bf4236441985fa11d203cc2fd00f1105e17e87e888230bf441b440f85fa294a206c2fd1e11100617e8eba87ff0bf46d443fd85fa33b2059c2fd01650fee17e8cd680530bf401443f985fa33321fbc61d02e10fd637886a307423f6c65e86e887ab0e8470a43bb87420ed683483b3826e0d0a062c30d0b0609dc06243b184ee3dea1d7c583027d0eb62f486c50796033432d865d1e023d721cdc53d0796072c32d865d1e023cea066c0cd1f010e660f082df81ca0c82146c28d1b6e0b7c37443958a0a0172041c62301060aea1b6c7090c1a3d14324436787160c721b1c1e106410d86367831c859f10ac167435f85fa1a8c4328e0d0dcd0d765818f7c86b7008c370416d80ee05b21aac2fd151905361ee814c86930db40ad433f85fa03dc5df433d81ae047a19ccbe3023d0cd6615813b191104ae097812b18610cce32c86630e150cbe2478192865b123c09f432b89220172194c0fb20790c9e35e8eee86330e3c04186230579072e30981ca8603184c2c08f6e85fb0bf442086a317b90bf67bc835110550bc63038aca85df181484042ed8a6a0432128c251187d0b8e33d8f9885c314ec6ce42dd8a7e03a482242d38b16074c2d542d18752424a00ec025003a3a846d4831c859f)) (q (ReplayFast.packedGroup 6 0x1aac28e8055209a0d7c21b8a23011a31bc578811d145a178c518442f8d7e1aec50040bba14a070405d40d383de034c206c6330bd9034e02e86190176034c1d484870381034e37886a30dd60904069834287b7045c1a1435f819e0c0a0f1c07103c50b2e379819f0d46090461b8489016507be0f781d500ba1a8c11485870d060a96634879d0b4507be29381d583de15840ea824f8de6067c15f83fa83ab0b2c02e86ab014a267c7ee83db0b4e1b54369824f075222ac10681fb06be1a8c28e81d5054a10141fe80e10ad10a9609e8bb283ab0294355851d00ba267c455905d0b0e07bc15286a30d06023466a81d5038a05841fac54d02010f6e0f7899f014a0a94355805d20ba22ac1af8fdd1e2607ec106846901c20f6c131851d085e0fd2127c0a506be07bc12786a30d961bac374863d1d9a159a127c05d133e22ac7ee820d03f61a8c127846887eb3c1c0e2816103a90d7e7d2805c859707bc2b0426d89e61092127c0df068507be02e85b703dd083e43e85e711a107be60e86a30c32090437886eb04da034e0d4859481771bc41af8650814b1a8c02e85f9014a02ec06985fb07ce025c2f640bb89361a0c2c3904f16be07bc10740a580ba17ec1fa80d30bf2029410285ec814b17ec1fa805d01a619e42fe904d014a10dc1e383eb081a3b4472e8fd71a0a0c8470f8a230a260ddc36a843301ca2bc408c811d103a0b2c3d585510176178c127440d8bf217ec2f683f580ba173c069c5f900ba10342fd85ab01a60b4c21685970875034e2fc85fb081a16ac02e80d307d60fd408c84331fad0fd620685fb00ba17e42d580d31fae16841fa45ab951e1732069c05d0bfa41342fc86a30d5616b42d8858b0d9618843178cdd05fe034c11e85cc85cb1a8c23082e50dd11036351805d0d061aac2c3840b16be2ecc115840d16d210b41a942cb8b56026467a84131f1902ee1658d7516c1029605d863102320cdc05285d980ce09ba289c0590bc6176221bc5130bc610da2fcc5f90bf618ce1ab88d10bc62352318c0bb07520e9c2d690490b6219d436586310ac602cc0348ecb04e518c635186e70fbe3a1205dc6a30176046404c86cb0c3e18be2ad846085cb0b941a345fd8de638540cf83a707f517ee16882410b2917e602e858709be4102220c2d1046a09041f8d0a5016509061d3863b1ec5083e1f88b690882083c1148240841f161c5b485a9041e11022fac3e70be9025e10280968bef0fe425d45f58a2a39d426b849d093e168a2f9cb570c122c422f6ca750bc629c221bc43716ee14f45d245138a262ea429c8b648a2714dc28945d99ed22ea428388ea8b9f161c26f45a3840e07d401445978b4610b22b0c5610b2d17364d085e31345135e2d685b10cea135a2e2c31f0dae0b022cbc5971381025e2d680970b7f16242c584e4885319c433a86830122035c08f80ad034e10a22cbc5e31379034e06983211e660c742c583450daa035c20685b08ac317bc2f38b528ab7028c058848a854b334c2f782a50ab5155e1fc88aa88831a0c2d486d308810fc62c383f10b2d13164f586091f7d030e7cb82f900e2080406182bc88d3103421985a8887704641fa44298b1608c400642b99fde0ae21fac67104d90b4e1fe8589085909b61a2834305a63372117cd210a99067e35183a90ac21baa086c8d106ae29c2075c48f203d0176086848300ba2cfc2ab805d0bbe2d0202ec05d021a1bc42df855701d63f24236826d01121bc40cf85df0bb22d44378819f0a9619e45388a1315ae2cac1bc830b0d1a08bc2978b36845f160c35d8ce5045d09b6378819f1f92152c34286a305a208d424d850b20f2111423483d91bb610a4110826c827b099421240eb81d6017408685bf0aae2d2458d8b4b0d16140429b86bb0b0a17e409e83f516522b54247843b06f20dec5378ed1142110ee33c881703261c040728ea114dd04f608685bf169617e429b85010aae2d2402e86a305a217d42f68b0b119e04f41ab8a6f1da21734153ca1106f62b5209ec6bb0cf21b1c04487571da21734750831d14222b5407281e104ee0474153843b1f2503ae08685570bbe03ac09e43f58d461bc41d08fdb098a0fd2188c52f0a6e2e6a09ec5cf163a2d4459585370d76160c346848f08f22c3409e83cb203e1ea410f83770faa3d4c0f083110b8910de29b853916c103ae08685bf00ba155c2ef85f50bee1a8c16885ed163a2d4458685010a6e2344075843714e23b442e685f194260dec56b443786f22b5c53f843681d70f2c35d821b023a078407585c5863a29c202ec5c5167e171408685bf0cf2255c5a586bb0bf2017459484fb1f6e29bc7688a11119e3f9c0d987c71d122cd202ec5c5021a2d2c4ab805d046a142c70481c5119e2c2c59a84350a0e06cc2f9405d8b8a2cfc2e28957021a17144a085bf16362d2c28086bb0be22ca424785f90bf629bc7688fff024a017446745fb870203bc0c945f98c1211e458545f18b8a043435185bf0aae0b442f688cf06ae17c453745f58c36026c240c2d1046a120405945c58aae177c5a085c5038a17d22fbc6130c0e2e122fac5df021a16fc2ab867911a2256428381b30bea2cac1ab8a711da23ffc509812515ae185435f8ff50aa62cda2fac2350a1638245868b51166e10d42f9c42b194917162ef85bf0aae17122f8c6870bc2428a2f6c6d50136) (ReplayFast.packedGroup 6 0x2aca22dc40b0d3e1094034848b0c7a116c0c744a99bce102c34f86950cea3f643138eec80f73f2403d8687085f341478181f3040603d4209c3f908b1088e1c286871d8a160c0f08ff11e1a03f4221867707f2088c0ef84a90ba50b5683285ab0a822de20e6c1c50d760734608407b80f6104c73a82c30ce619d424f849d01fa00a420882d488270ba42c781f3044617bc0ef42e987d20f6427283f92029061e35f86bb085e302c4a3807715c101ee4df8687026619e4578807b0d4e08a40c38341068a142c0d3852b0672047c36b867501ea0c8426081e1078e0f84210841304e23ec417486271e9a19244b38ee280f704cc578807b137e052c5568b6f1b3901ee279818700f50b5611181df19c6174a0c3c6a704520d041a281a720da163c0c3852b0dae14a20c3c06f0dca061a03dc9bf00f6163c0f982d480f713cc32f807b078e1ae425f86b504060fe235cc0f501fa13941fc8443080a40341e246b589861b5c191465586a2234c46288bb11123aa446545cd8a5a12ec32a84c280f713cc32f85cd029601ea2e6c6790d6a17344ec8ac30a0e22da35ac67906a240b44ec88d28cbf34c40168655893a139205dc0bb122e0e0c4ca42d5844609ac13781df05aa01a4181464b8042279a2f7cce3184a3fa42ea45e98bd2250c1c189fc8bd30dec1be8924860f0c1c56a45e39652411458d44ab80420a9a244c48912920dec495448986fa0e0c501430786fa255a099c48900ba0c1c09985e31546017409985ef060e17a425588788bd33f7c02e81330bd20c1c550407b80f623f231fc54b0cbd0c1e09983070bd20a5a060c1fb0181136e2808e928127081473886d50646024c2c3868300c2088c26d42078d3e081a183c489060e04cc2f18fdf0aad0c1e09985ef1c550ab615683068757143c003409787ce025a099c13300ba2a9c1a8813311a9052e24d850b0caa1a9420586d702960c7a173c50f081638543a882e70c9605e41d542078c7e174a049c2070125060e0c18b950a0a23d2336c66d0a02141c45846ad8d760cba274c53516b911c623884e90b7519be33789770a7a25a2337c53f0a822d8a2f3c5e712f214ec5d445e78a6e14fc4c445bb9c2a397c3a844e9890a102c70a855d0ea2143c6f784e88af311cc24382a189360a822a7c50b1cfd0e461f3905a82ab139418f403585f200d2099c1330a9e12241c881548a9f04cc244815500ba165a099c1550912417409981550a9e122417c81fd211e229c135454f82aa12242a7905d0265153e0aa8e8f09110e961c7807f013900d630e80348723326c2dd420f99361a220aac20f0bce0552150c50b03821a840598e170aca13aa0aac4830542186402e8155041e0dd604c80170cde1a220aac2a10c3211cc107809b04fa0a8430c8479041e026404d9039050e01742bc823702aa153c36c8391040a33c463983c715e204944b286ad04de0c842108f49082a039462390730cf2047440e87bf162a2b3c58c894f1b422c5a0aac3a502aa0dd20e0c6f11876070405a46b18d7e1aec4d646a9874a424a2b0c68b0ac119be10282268cdb22cc2828ab08cbf03ec42945e785420f9c04b8488854315e4150446988d2255a150c05d0bce177c15045e780ba155c551420f8af2017432f85e70956083a334c669124e0df44ff466987060dec4a24665870a081468b80d91fe1197e4de834f1545195e1bd8ad28cab1a94205850b0936052c429464f9c3e07cc2764579890615e2099c05d0266390a2bcc57900ba008416c864e8ca3009425086948c9f15e4010805d0d3e05c431a81d10daa174c4188111063d192e0d581a709d1190e549837b13e117362e6853b0a822aaa31dc63706a221b429f88c68c6f24d429f8a988af33074244805d0af205c436a8f231a6606ac16c8d051e0602dc68c42d99e4634cc0d5863503a20eac2ea82d91fe518ce1a889348c63142c0bcc6a508160a7468b8dbd02f23db4274462f88f22a5a2fcc5f913e6181c4fa45f98c16185456245cb870a341472b836e82ef05dc2e54579891201742bc869f02e218d46998f230daa06ac83885d50ba60c7c202858f09c915e62448579070a17b22bcc4890d0e017434f81710c6a07442e986d50cea163418e8579063d17b618e831f014e426a2e6c9370a7224e22d5d065130d169e6998f2303563fdc24d84098812159a030c6a500c11686585854112ad13764a084dd1745165e84781fd05f23f022b4c6bf0d762bf22b0c68d0d1e2ae221dc0770875155e1a888d08a9b14cc29c8bd08187187406142b985720ad2289cb110a822572255c3511349122602e868888df28445a5827715a911a61c18a10887703a40004437942e0dec56d440d808a0402166c205059907d635f86bb15fd07be33184aa83ab0c3423740bb86fa0dec48a40a58a622cd202ec05d017607541f380a5012e07bc0fa82070aae10320f7c05d01760f9c052809703aa2da420640a583aa02942b041a983a608c2052c6ab00ba029405d81ef03520d4a0f7c3e716d216b42d886750da610a426041d58d461bc412085b7213216520d4c1fb041a155a069c1a90acd02ee0ea86a300ba034c1028e5d0642387c36a8cf1008a040406b8343074e0ea41fd81d501a601741028e5d0daa1a8c1908e1f19e2011408080d706860ea405d83a7078e3b4408a8d05051603941bb81ef014a))) (q (q (ReplayFast.packedGroup 6 0x97629985fe843714f410d422384ba18343028ac4830b01d43444153807a36ea0a2c14507060dec4a3414594020df4494407580ea1aac0608ed102a606142798145024a088c51481cd06f61404569422381f63cd20a2c4f300ea0ddc11182e90d560512174c2230d4a1a1c24d884f1b7a36420c2c1531da201d436283770266061401081d11f92073472e831d063e0a9c0f080e51d8a21543eb865d1dcd0b661028bb6830b3b44060807506ee088c16c41538182054c27981850a8e1a9400341859da2030403a8377024a088c0c241539da2030403a86c506ee04cc0a9812503a239340e682e903c208141538ec510aa1f5c32e8b9885d301d41bb831c839b28241bd8ace82a73b44060807506ee1a1c11181cd1a0a080c68c815309a1088e1ae831c839b01d476880c106ee0612060c07506ee04cc76881cd01823b44010807506ee088c16cc207059b0d44144c86d07062222103c935070627c20fac86d06fa22ea060c07506ee04cc76880c1039b04940e88207039a07d2103c6a704520c7c1a0834501e2339a0fac1250d8a2ab435788090f4a07d41538587040a33241e38bb7040e0dec5678e3115a1081e5048e31141507d655686af1012190c09286c506ee21542c181e1176e081c1bd8acf03ea2b42103c6791412282c19689fa83eb123c17841d1942a0dec56c40c18182296c2798d051e0607cc10183f909ca0f6437a40c19da2030437b80c1059a3b4403a813303a211a41bb8223155a1a5c42a40c180ea0ddc1118ed10266081c060817b03ea2ab435788090f4a1ee47ef86c506ee2c2c58d85e301ca3fc468c8143150e2cd20fac0750d8a04cc5568b4b163e2cb43578587101233243d2857a818301d41bb8223026607d42348587040a03046648ff10cca10320fac1f5155a03345048383129d088e35382290aa9081e4248ed100ea081c8218468840f01d476881d10d8604cc55686af131620241e387d10fc639d4339822283eb25341c18a0683a328541c1895a839b1aac0e68fc914b107360e6837d12a213fc43641cd917613fc568418f959a0df44a64183908e3c2c5b58b7482bf0bcc13541139afe01141f940759da23f7c089815f00e905e624f849d08220c82094c2e91ce9044e089848300e9044e08981790252008431d4129825201d20bcc075022604a41c286ab025205140108133039a05c4301861b097d051601084f302f20152094c0ed08a9044e0898fc916dd044e0898075026604a416c802102e20734301818e82531a7c34384f30b4e05c45e986770da614a2089c07501da0e14010863081db18d40e8876280eb0f5c353822906820d140d38075137e1a1c0998129022614ac08f84e3071a008c00b802501ae037c2bf832103c205140fa818301da411c5a641458a5a14a416084f3028a03b435788090fa20a245a6414587c20512089c68707be044c0fa86a70a5a0eaa0fac64f0bcd04a61eb86a704520d041a281a700ea26fc3438133089204a42958183023e138c1c280d70afe07d419081e10cf23674401868d0faa166c5e3412987ae112434383df0c9e1a9c1148341074e1a1c1a281a707be046485186cf0252081a224c3d70d4e08a41a08345034e01d44df813320da163c089852b023e1b5c1c2801701ae14a40fa82c1064213cc1e381e11b3a34043468bc682271a9c114834520da163408c8112884f04cc6ce43d780ea2a0a1d7c58d1e4d0d763538229068a1a1c08c83df08210b9e5d3853b12ed0a262bf858d0b1e1664272903a840f104422441138822044a0cec9570a6a2cd2089c49b0d0e09345e983210b1a139203ac0750d4e08a41a084ef074e0d140d38f2500d2033c37f408182f62a8203ac11300ea1a7c1c68687004205442a386f31be211fc03dc41b0c4901d6089807b137e0674173820700ea2a642988a9c80eb04cc33c868f14b61abc404880f100e1c243d782890a6201d40408b3880eb2bb445f848f00e9020604083af16690a26099868f0d5e201c3d7880f0e1220243f1877114120a2458d8b1f061a09dc1b48463162d0a265718ae5117a124c03ac10b00ea0d72103c20702661aac02a851d19860f5c61442078df60a2c144858f040d0f5e1eb902104ee148a1ebc42704ee2b942978ae685cf26fc09986ab15e20b9a0cec3d70a5a067422d8aaf0a6e289a0cec6f30a1e067222dd01b1171109e5c58ba687af2bc41c6813307ae109c6ce865d0915109e27984270cd90f5e099868f1b3a13cc1eb84278a8e0f96379819c87af0d441cac4db118d044e03d8113053b0e142668d04830b143c0bc411380f618ec089807b137e061423b829c85cf2ab452c8d9c830b04cc35f86590cc61aec4a38ae9030a230214ec1330d5612fc2798a590de60b9c36b819c822701ec4b88112831f2ab46ce411380f626fc099867915e21fac3fe87f510121f4c22d8395031e0a742798112853b19e43f5880902661abc7e7865d0d1e078454c82df1cd1063e33c87eb10121aac02a8aad0d5d044e34f868708160a741eb842500ce11ac32384270c4e00442ea818f02261ba21ebc3c707ae0f942cc80290afe32ba1cad0a1072a1aba22dc6ab0cf212fc27980550952116a25fc6790ffa1f4c3f588090d5e196c32e868f072a2a6404a8e69115e03a449b43958d1e197455988b5072a24ea245c31d063e07840728fcf0326) (ReplayFast.packedGroup 6 0x17a2128c549088d09161288c45187209146594251996e09446554335808a0fd20ecc04319fa19dc0ec8589042104ae095833484b7009400d810084ab382c191424984b609541248ca882172e5c0858ab6869f3fe46cd8f56863309dc05e42ed84ee28ca173c53f0a62260a0e4c31d063e010c0e442e18b8e0d12166c5dd01cf160407342c78a9a2db42978b76840f1b1410384e912c10ade46584ff16490aa615485410a66248a154c9210a6a28720ddc1bb160e14d44a64297856e253a052c0a516350a4e4ab814916690a26221874e849b1a2c3468b2a83371a8c0cd406580ca3672117c68d09f63672113c3950a0e141458c422385ce14dc29f898682db14fc0b642078c1214220ddc5410a66254a040c1cd0a0202020cdc6f10dd506161ae8d9c82ef367452e86790fd602a429e8b0882db14c44a940c183c2020a040c657141d00ee3e28081115a020401d8505153200ec28384ff01022a6c55a8a9e81030d44040803b072a1aac01d8a59090611c2040c0c10d12025c04040c186a205b44678177030a2ad40c2816d06a2222434480811f92030443688d1055208642418a82830b05b41a888890d7600ec0998679119a13ec4648e09118a14e4286889b1f920a2440180ab0fce0784682865482db1a247688080807705b4456816d00760d644d2416d8076020209fc587049904e62e184f082633e2c09840f381f203cc21940af88d2255c50885a102da2c2a040c34f1c5500ee01d80811549020e0dd8318810300ec0998081015e020c4fb81390d1201d410286bb040e04fc55183ab0d1618dc6ce40838102020c057847d007604cc3448075027f19e449a8207152e2a8c81f88091e3d04e601d80af01021aec344807513e22a8449a82071546066429a8a9c815f04cc01d82970d1201d40c2803103fa02bc3108aa3154e3ea430286290272203c13a87091e0a0ad2057c03b052e1a2403a813304462a8c5538fa9101e1c248404083810200ec09980830d1201d435d89f1153e24d41038aa30c1614ec82f40838d12326c14b868900ea0614018803b010208e40998223051e2a9c54f8aa3154224d43148fa90a76203c408870906da1f24311813e8103061434480750106066c0408205015d020601d819b044e1a2403a808113e22a9c55183c31525089e0cd81850d12020c03a81fd015d066e04185470d120e3437c819b0076061434480831c9a2a6403a8aa30d162a8409980cd0c5d020e34480750d7600ec099822f044e020c01089f70c862a7c54c8aa30d1602a2041c227045e00ec3448075026607f41768aa715461a2c09c829304ea020a09fc8ad107e210c5538a9f027e2a5a113c689058e18641028226858f00ec14b80210c8608bc34480750d7627c454f8a9915462a8429b8198852f1a2403a859685272a7c54c8aa103962a5a117c6890c7e061201dc03b0d35083e074853f0666276a0c5cd211fa504fe7bb8197037a062c326856d058e0f5a084c22f020100ee01d820f0d1e0a4c09f86bb059a0cc431d842680770614149803b0d12081410783b702661a3c09f86bb059a04246ce420f841e00ea149c03b0d1204fc149829712e211f47f54297827e1a2401d820520b60f1c03a85970d1e0a4c16681330d761abc6ce88090c161e9450488891fc2247a149c205072105ee3a8845d0b7504262968e7c815f1a84379855d0b7602bc084413f82661a3c0bd86af101e1c24404803b030a1a2403a82d905da048409f41099a0a042209fc7e30d761a3c0998021027e0a4c14b86050152283c5a080d515a50a5e35d8133142e2d1430580a8852728245908b1d01aa2b3a09fc68f0cf21b0c21b81cd0be2161431481390c920a4c4fd8a0d092204fa0bdc03b0c320dd201dc1330d1e0b84357880902f60fcc4df803b030a0b3435d840c82f70a5c1f9817b05c21a2403a83510aae2a0c44488bb078709dc09c42e1852e0fb41f981330c0e1aec347835107860a2424182e087db00ec3448451052e1a3c099835107d9114637884c88893281c1bd8acc881b04cc4ed80a908e225521f9ced10d110fb606688c484ff14b413d8970807700ec45c41218a8e09ea01dc6891da21aec3478185026605dc1a8829702420f0c14482e1007609fa170c2e11199048601d812087bf159422843d7836e34fa0c2c185154a061434d4329840a413211bc2d7046d0bb61028621044d0b7630c8cf0830b2ab40c281330d5e20243d287d1155a04cc34480c105da2a644568a9b15460b741e18e1f1da2078410285f91d362a82176c7d10cf2155c1a88585118e2324247813f11763b44682888903c208143058e9b052d089e5458226830b06142b081330d5e20241948689012e2a943448fc9078619e43e88aa11d8a181c0f08d0515260bb454e4329830a158409986af1016202433c868906a2155c46985850652025c14b43298d763f2443687d11d8a181c78581e1078e34140fa88bb0ffa04fc29d848d1cea2332090c12106510f0e319886c876f288c1d5ce730b7e0fb21cdcf7f167d0d763258f16800f1a8400343498a020e6a00ec38d00390cb60d1834884c70edc131419f8de6067a164c67905910bce33f8fe2817b1aec73140b98d7e02e2047c38b011d013e02780bc81a3184c06840658ca60192054c53701510bc633a83c2828318240a0409f8d76027a174c5330f65)) (q (ReplayFast.packedGroup 6 0xbd41af40759afe059a003c075027a0e1468281f31e06001c7e480b6800f00ec09e83851a0a07cc1438f031a320364003829d004209441ce8418853b0a7409e42938482120209ec00708f204f213ec1c5073611bc64f422389361b5c33b90790afe399a09ec03b000e090409e81c7846a0b4413e414d8526168416a84a9058d04f601d86a3029a1a1c0c18221038e04f4279803b04420c8418e86d70035071e0038483007605347e48af1024a0fbc02e902d014905360a681e10076017400382231d420394241808195e20fbc51781c7010201620e3c3ef038e0a4e1df8d9c84ff100c1764223807601740a68dc1030e0a4c003812503c20fbc13f84830446016602c84652141088e6e0818703c20fbc0928223077f196c345846316910a4e01d86a3029a080c0f980070d561a1c1498ea101e2060c089807385ce09940394293807601740a68dc1030e078400386ab0906015409283ef12ca088c32d868d0d16118c5e241838d4605bc69084e2829b00ec0038241029a08d416883f0829f1eac32e868b08190536343803b06421a8c70f811b822a02be084825b002e16440b34073829e1092003c0750076001c7e4807309e6017433c86870d46046c78e857f030607840f98203029a0fb42f084670872049457885c50b9a03943638463015d060e003803b02363c742bf849b156a3f2403984f300ba19e4190831d1a0a03941bb86d709760f1c1ee83ed15e20d540c185990d8e02be39b8ad5052602ba1aacaf10f9e1f543f08803127e0b1c4bf851301aa0aa208dc03b0d46001c0398687023607cc09ec2030b721a8c690859107720efc09e8d1a823701cc01d80070d4613cc190831d01ea1b5c68d8221003703d407e8687005235fc224400780ea001a00cc1c30afa046c846400780763ffc01d86a300e613cc34384370032005c00d859106aa19dc36b84a5000e089a21bc9bf00e610dc52d8af1007601cc70f81f303c23a841f986a309e60174343864f00ae032c1de857f1f4e016c2ae856301024284059846308f628ba21bc03b0d4601cc279868702120c7c36b8227000e296a1f9c6a3074e36621d5c19f0aba070a09ec4f3027901ce03a807284a30e1468281f3050e172c1128bbc833b0944014407380763ffc01d86a300e63f2402e868707e607840f9820307f219dc2bf89bf054e067416f8ab516dd05e60bc82c1206634841d543f3807601cc7e4831d137e049402e83dd07e6168425643f3824a06ec1f943dd864203d407e831d0d463f24343825109ca0884704816e84a31b541ee83cd010a09421f9caf10dae26fc02e86790ffa36743e9865b049a307c2cc431187520d0a16fc59b0faa203c12686ae814b09346ce407380ea00ec1f9838d20fa26fc01d83f31c3e078402e82df014a10dc345831100e614c458e44378d5e215440487d11d362f6c2988bb0854f10dc15384ad89ea36743458b48886f10dc32d86590d1617c423144378d5e3b7c40487d1086d0b7e02e82df10123c7c3578b490be215a4255c65b08c50b7e3e882df086f10dc1538eb70be10fce03a803b08ce26fc01d812502da0e6602e86790732202478f86af0cb21ff43d383f289531a2c42a447d8cba064a233c385032110364b884ad16390e663e887a50fd6198435f84f50b360e6420642df80ba19e43e887eb0cc21afc35d84f50b362ba40f082df066505de0bb880883971af435f865909ea2b9457a8adf03962bba206c6bd0cc612b457243f3966e2c74468816312b10e0e4478ef11115053624d814d09ca396a1b9c383143102de68b8287016d0c1e46b847d12bd0a1e0568287060d09865ac8219143102561e58e790129039e13080e686570fcc1958a5086df14f480f418f831e3342183c36f03460dca0c7cf55031e0c1a1e1c3c314ae183452642db85b628621dbc20506410eae34384668247108411b40a190a6048c0bc80ad01420c8425e8c7f08190d461d583b706a1112607e85f6883b15fc231430395f609dc52642ed8b22134a173c3bd1a06041216dc37b15b90ad65dd832f1799085e5dc82ed15d5074620e86b6839b0b6c18141c7895607340e88217089105f60e3817c810f021c15a40eb8ffa3f2c075429785ce2e8429a897a82db05b414b423784e608dc13740eb97722e340758bca87070e0c4af448b87962c8a17ac2f50b2911f60d98b4688d703a4234c33300c904a61fc812888cb1604231418f875a063a231c67b1fa9028605680a10605116e488887711ee23ec461890b11be119444b4451a04a064a223c145120208bc47941b991ee2414476890b121a237c0dc8912884f1af435f8af2876f1844306889313fa28ac51c8a41050224921d5c3ab076d0d4644a892b140628c452282811479088e1118350881b10841384405880a35fc09e85d687e724345da850317d509861308912865726444868bb517be0e0c19540e7971e2fdc5fd80e71775088e26e885504450fb61f686110c1e183451043ed87da292c30b8b8087db184c30a8a2487af264c5dd8be51602244c1408bec8787184430a8bf6876f184430a89088757184430a898d17ce2be45d6828117ad090e65d8243198d0e5670f81f709d90d461a88d9c85c31a1c1fa81c905c10dd64ea89af139a2474442828113ad04ee65784cf005104be624813b025e3bdc653436d8b0e10a21a8c14510aa) (ReplayFast.packedGroup 6 0x4ea001c019000601363778698803b02ac322824a800702bc00c804d00e63b44114900702de007408b81c90d9e13bc27385670dfe000c7904073800e01cc76882da80e7001c057801908aa2d6c026807316b218141c68b230cfa109c454812280e7001c057804d164619f400c845516b6109c0858b590c0a01cc091404d80321a7c0038427015e1a1c04b8ed1045205bc7e482db1fbe138c011801701ea40bc2bf85c5064202fc1e381e107c201340754097815e006422a8fc9000e02bc04b8427205e2d645ad860502162d3c33d88170f6e2b744af8b31168e368459e40af8032146423b80ae8217257c1be8adc815f3b4400c8483025a1a7c003868705b641dc21a8153071a40dc312820516d20b64191834f078e0dc4072810b015d054e00381d4818b0b6c50c8b4f15522b740628b5882370e6c4678b3512ae2b543998b1a813b2c8456d88d512ba2cec1408b44806f1a1c08d40199946006476880370dee027400c41238026015440e84510f6a2adc4768b9717561ef45d04019806e11e4003812300320e347688e5d02a505e628e842482a72c8c59e853104c1048e7e48018816f0cf41a24019803211e401b40199da20062007cadd003e003c4af40af884e1ff43d38b23204a12ba00cc179024602bc003801903c205ec0c14019800e05e414b842702460b241e180af016e1a8c09280370d0e0c8418e825b0daa1b3c36b801907ae0cac5a78f99078e054c08440198aba143c00c4179831602be0578007040a05e406540af816e0fcc01b80070642048c0e383c301ca049421381cf00aa02ba0e7c19f083502be14b80ae838f02dc1ee8036817314d405c418385920f0c0928427052e0f5c5a7832b16fe1ff205bc1c7000e00dc0918183016e0b241e18125039e235c5a385031645073e00f8427103a1eac4af88d71646058c59e40b78a1e02da0e3c1830317382401b418382f2001c0918b4f14320494213902f1de61ec4128417988ee00da091c329006d032e8178260816f15141f2407392be235c0748b22806f01cc7688d05040a00dc1c686870042032c81b40af88a22c8a039ced1194600dc1c680070d0e0b6c09180af0d460fcc72e8ea11f920c7408980f701e22df40f081f3005e071c03940af816e001c1028123043e02bc31f8036815f02dc10281e10246001c21382db20ee00dc5a7867b1f922df402a80ae824700dc1c68687206e3974065c4830c4901ce3518073030502de70f803681433b4405b4037806e027668281f31da23c0c1c280b681370f9c26b404d8cf636ba01bced1013a0134091809b0196027402680a10d421a1c0848115040600da04dc09d009a026c091c3f3038d026e04e804d01421a8434383210136062c20883bd0ca1026e0f986a10d0e062c18f827f08221b54250809b090e16541ef844d0381032e04e804d01960fcc2bc40cb8196013404e80f509361a8428586950806104411a831d0daa429404d82a0819705e404e40a1846a1a8410283b705ba186463980450772429404d903907be070405980cb0752048a026cca30142001c8158261000e02845118205009a0c820bcc5b310a502860bd809c805f0b2421383ef102e200c3f087d5005e0b1c5c48eb717fa2e3c7a98bba805f2fd45fb8bf1014200ba075c3ef024a2e0c5fa8afb131e2f64050814908560872057c0eb09162c4a050c30317e9013607290630099027665180af01ca02843518ed1039e0fcc04e80070d0e05e408a825b19ee19dc2c882051cba1b540fe90a5013211cc06b8311016507f628e805520ee415c0928af107ae11441668217182505e600380a11da202bc351809d0d0e03d407e816f04420b9c27283f9079a35fc1e2858901a61bc42db81298d460d0c85c86ea81a7415c13040af81420fcc3518ed1013a0714003868706420c7c10286cf03060994651845b035a0cdc43286eb08c218e406940a19946001c76881d4813b328c05082ed0d0e02743518183044202bc76880a1000e0b54190409d800e0284176812901ca07540fe838b04aa00f404e82368253001c0f481d48143120c76882ed089e001c34380a101fa05e40c18221025105e622781d48143150c17680a106421a8c0f9820302f10286176800708b6150c16185150142107c00442ed99360bb41f982f5833e0fea176c0071c32075216acdc10565087e2138b7d169e235c5548b5516262c8c56e8b3d168e0f2c2c08693061a1244281821e8317128c0c542b38566235a085c67d021623b2166cabb06e2114440b8ba117722d9c5da87e10f3d042e33e8ba11772042c5b3842b18190b1e2ce8eb30b022fe20eac3731432257c5548b1316622b740dd8b3d03aa2d6211bc23716b50ace50c895f162610ec591404d838a40ac1b9804c855317745aa429d838a19ec1cd8c0e84c32d6c5a7826116a90a1e6718d450dd1003e59e8b23001e2d1a026c04d1431094646b8aa916622cf43de8b4681630a143c38d1f015a02c415986ec840f081c5a74237969e2964103cb5516260b34591404d92be2c4c183804c834b056c0d181a50dd5001e7688006819700a406580d709d500de01b823682cf36ec01e808481b319e46ce86af0cde258c404880b040d001e0038e5d0daa0364678414f829e207209ec2a90149036601d80070d460814190804507e6387c1f3810101ae0d0c1d4841f04e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2425b86770023000c214400f8d0e0242004c01d026e00241c2906680131c1400484790006068c0078009002200b4065401180223e94004401180be071400182ff001e006402a80110bca305c6538cc7047e0154092835112e202940aa4011834619d400484e1041a0064008802501be021430f801d07c636ec36680ab01b1004633a84e1041a00743518687094a01d41e6801101560ce406cc2e5074e105a055c6a3015a0ea4230405f801200740cf82170012068c00180190196007435186870cea067c19c81fd09c10066007802d00131c1400c80090346000c0654019803a068c004800f0cea1a8c19080030d0e0c7c27186d71bba011c26140098156307405580090032000c00e82ff0642370409b81a300aa071400786750d461a1c20284a501c207cc0a640198346127c24e83fd0641002605584831b9e037452c8dc103c2288c001801d05fe003c57886a30de606940928009026a270c5ad8b5901da321460a8c77192a1b1c0b28757003100260d18a23003a1a8c3438675033e0ce40078af10de604942468679026605b418f84e30dae09940e180090aa2205c06c87b70d1a017c46c852481bb0c8c36a8e7081571c1400781a30cea007435180030d0e049405580dd02c2050402a8965038a17941f69031182e02940dc41418482050419041618346127406e801d001e19d435180030d0e0c840b080470425058678c806b807201aa0a6ccc7198631ec0b08295123d0136002804d197d05060d484e281bb068c33a801d0d46000c343832103f60c7c27180530d9e1fe406f81288157120c0d18003040a02ac065c3210b7a15aa055c01d0d461a1c0d18675033e0ce43798003093e0b9411b8320801f1c140d18675001e032c28e80dd015612d4259849d029a0c8206ec6f10c6a0502055c1a301961474578821b003a049424f81c50642078433a86a30d0e0fb418f84e30d9e099409480dd035a233422d88db0266111c11780ab11e1086e065851d001e086c7a140cb8e0a0c84001821d001e3e9418f81a30642120c00e85151b8219d4279848d0daa16a41e380cb03e7017415940cb95e204941598a2302da0364770868d1629003e0d1821f0a3a12cc25a84530346087c28e849f096a12cc24e8321003a000c00780cb029b0c7c36a8dbb08f63612065c1e109e61a8c0f983ef15e204942f2814d0195087e382821e846f1fe468d421f86420814001821d814e16f40d185150949086e36a831e840b068c190801d0d461a1c33a819f067207f60fd80538cea000c34384e300a608c20eacde700e9068e38281a2822f0ea408b8346834700740d181d5040a1a1c5e983210006084402381fc842f0afc20d420583aa068c343801d0d46000c1908cfd0e0a16f41088039008e3c62101c055038a091411f8997192e32741488ca083fb1a1c5e98003042200e4053831f02de1b3c0fe80dd025107f63518259084907ce12081a91a350756343801d0d46075428e86f3033e07cc69781cf0dce157c1b541f38642068c382801d0d46000c0538d1a839f000c34381ce83ab07542da41e98ab63e420eac01d0d461a1c1908cfd0346000c1f48f28839f0f4c5b941a3803a1a1c35186770346162445583210b4a08340e3cf1900d7000c03541a38d0e007435186770b1622ac00181a316e6337443286cd0d9e1bcc191800f0a39068e0d1851d07ce16d20d1c01d03460e9c17a41a38d460d0209bc705026d062e0fa887710de3f3c43a4137803a1a8c0c58385074241a409b86fb068d062e00e86a30d0e3384058867509c502c635186771da602c203ecded057601f41824173800617b2015c9e3138a27744e689d1191a00aa0b1ca55146e1ab4519415581da2d6a0a9c45f1d89034658980d11645054654a81730dd5052e67e8e22828b415c21389af138a27344eb888513aa26744ee850309220dec80f403f807e0ab20a0c69f1e422a4437485d10356102209dc1e104350076001834d087e007209cced3051903ae09983d701d604e42f5891d139a275c442850313ae22144ea81b30e6504e64c78be917b22ebc140890a82472ee452a867d108903b61758a1881d726bc58085eb15f5007e00f8baf131e2f2448580e9065d03160a48493028102fe24b83d081770f2c18040af83ee0552050c8831396274c0b1891a813f04cc57889710d5e202440787a50e12027c6ce84890cd242040a2409f94763bc4434407b826601ea049c13301761ac46ce407b8d7e1aec1998ae880e726ec4d989b9069226c2026c283112213fc51a4021890a356200ec0031c850066496824b1295003e0fd820d07ce0b02003c69f0ea2157409c4003800e3b4400180210d0e000c00c869f02a20e1424186f3206e11fc007820500f5003e6828002800f001c0018385001e0454050400f8d0e00642178002800f3c0c001c019009a001c00183ff0031001e768800300321a1c00383af0c9d001e0398007015e006400180ed003a039450c83d70c22024c164800e81273f7c00c40738006006400387f10ea23854313839301262e74062401d9d4202bc0038073002607a41db8019000603b41e1842705920b6c401875514320f5c5a78add16b209dc04f8363003901ce0018e150de60a7c0d381a300321a1c19081f3040601ca057c0030296006204bc687064219dc0f0841c8127024c00c407384ce) (ReplayFast.packedGroup 6 0x2400e850f0055006e0048061001d004600e86a3027e126c02f80fd002100661b3800f001215cc00d8321022a000c004800f00320a2c4df801d05fe039434383af15e20c7480386d50dae04647a48101007a01146dd816d006e03ac03d82ff024a051c0168144806f007400790070d460d041d390a680370074004800f1e3a163c34383af09ca0c8200cc009003a003c09f85870d461a1c190833500c5003e004801d0d46000c00c800f0036074c3fc8b7310ca1b3c01b81730086096c04740438006006400d81d3003a1fe45b988650d9e0c7a01bc2d302320d0a00dc01d001e006435180030642045466e8b7306c21ba2007c00300323b6c004801d0d463c7424d81db039e08c466e80a305ae1ba436586cd0d9e006c0078e090571003e00e80091e3a076c001800f1bba03f4429400f803a002478e858909ca003a00dc01d0d46002478e81db0936073c0018cdd0dd21b3c36683230a16006a016c9b308fa367200cc01d001217ec00c8009003a1a8c343802d071600dc02181f704160d041a283a703923c742c883bd1afe126c2858127084a03241ef403786ce00b600c8009003a1a8c0018687005a0c6c1a281190392126c0ec402d8006007417f801900121a8c343817b006e17940268115021200b4145803d000a28a2026c0091c12000c00c801d009a00240bd80370d46126c05585e5053a26fc092868706aa0c74111827c806f0c740018009003a01340bd805900320454145825b05fe039435186d50dae0d1408c8f490202011401e8167144600dc03dca291836089c12489c2806f0bfc1228037138501660048e7d0dae0c72026c01900120074351804d06360d1428581c8809b0c74004801d0d461b3c1a08345074e1364373845d0c8100de5788971024a19e40a7809e805b0d444b8801d00060bfc0928399047a0dd200cc7050031009e0e2839b10d6028200cc01d001217ec00e80190012000c19081e1005a009c2f2804d00b2060c113803680b31bcc0cf855d0a8a070a026c01d0012000c2f2804d12ca0fb40928183006e072c02c404d80560c7a013c321003a009c004402d8642078400c8009000613cc01685e50a1e00de1a8818312e20a9a016c321003a00b4004402785a6009c216402d8d460d1408c82d280571b5c36783aa80331c1400c40278d460aac08c815b07520d1a00cc009003a3c74001832103ae003c1088011808e153a007c23b00130074351800907420e141da40098012007435180030d0e003c008831b0086006408083f50392036c1b6805f07ee024200cc04304821bc435180030d0e03d468d81290352074c1d48f230802340c24185668023007400782410012000c0088115003208c4010c31d003f1b540b840198012007400786a3003234cc1d480b68033004400c8009003a1a8c01b40198012007435180030d0e0db427140118012007434380190802004411584e480330024343801d0d46003c07e82410006004411880271a5e12dc0164011803a1a8c00480f51a35003e004801d0d46000c343800f0022006418d804302020fd417081c901b615fc2c38e6d200e0f4c1d483a704ca105c0f0825b186609b40bc8f7d02da00845788c6d0592007c5a78b5b16b200ac67f85eb1d89007e0728133003e062c231806511c9007e097857702550066008801d0006021400c822d114e007c1c5862300f9007e343801d0d4600240078011010a013407280ad12e2000c02a851d137e0bfc092801f137e0494099807b1b3a197434681931629007e4e1842702c6007c15a81e701da32ca056c4770109013630f804c810b0d9c00e8011003233840049063001e096c072800319ee22ac17f8085026a270c5248b4f16b62d642f580d0810b04cc002899706b2222200cc367003101362c383350b5d00860c7810a803300740088009001e0454351800305fe0064010851d040609a48034021833e0cf48034019850a1e1c00c834680230074004800f022a1a8c001801104623374056833d068500460048003003a1a8c343801101b6035c048401182de0072007c687003a00240108401001e0e2c05780108043002407a801d0d46000c3438085009a0082055c6871da604e4366801a810b002407a801d0d46000c34384b7004300440b7809103520066056833c80230d9c007c687003a002400784010d46004433a84e50456138a008c00f001203f407a868708b1003e008801d001e006400182ff001203f435186870bca013402f8d310041013607e849d005b12e40e34021a0c600b4058804c8023007400480f50d0e004420083fd0012007400888ab0972161c0314011801203d400e86a30d0e004433b849d07fa0024343801d0d46004433b826300c5004600e80110011003e23b80210d0e0074004800f0802006437985430d46021433a82870c4a37c418d819509c9021607e80f50d0e103c37a4021801203d4343801d001e1004455826307fa2da2007c003001203f400c86f30a86008400e819f0386157c07a811f0d461a1c082800f04c61092031c0630b5d003e00e86a30006003a00cc00901fa03d434384b700322f4c20940198a2a1a1c00e86a3001212dc279800305fe03f400c85e500be00b435180fd00be03d4343831d02de34bc0ce405f80061a1c6fe402d87da418c09286a3098e061c002813d01a5006600e86870d46)) (q (ReplayFast.packedGroup 6 0xec00386ab06a6006653c8bef045241d413780c70399002600c8009003600842d6401f9f7e29ca00dc3e70033001c355801900363c441a9401b8036006401d80070d5619e483982a314ca043482d85050a7a16c436a907d15e2279c40187e7003e29cc4438a7501aa226200fcfc31176234c06a88888037006401d80070d560d4c1518a6520b600ac7888007021a1a2c099853d0b621b5483e8af113ce367200cc03b000e1aac00c8621003613cc1a983eb013232b40fc867514b6046473b81271d06101c20a81ab05ee09ca00dc019078e001c09986ab05462994086853d0d16006c01586af001e20243d284b10aea0c54535401b800e1aac0b5835280330f1c003801b003e0d7411380070266006200fc0090a8e007c13d8a5a803f006c1e380070266007c4f38018803f0024843803a8037001c83983c700121a0c30c8b0515e2279c2418a2f044e04cc003803b0036003c1268441105d00663558018803705dc35740198546299400d853d001d002601d800702661aac004825f14ca150400c801f0056043434590951b3a009e1bb81911ee5006e3558a650036183c7e1401f8722002601d80070266009c00f800914b600ac12680251ee63fac84a8d9c804b0e1c0c84009800e007c1268feb004e00ec09986ab1ca2030c7c180250d76090411880091ee636743048e12803f1aac003803b004e00b4018801f06a500b60188190803f188478883eb003e021a015c5f30c1e1814587400f8cf2003c40486af0cb2290a007c7a5001d002635183a10011009e01386ab14b2001c3558a650546097c78b8133098a00b2013c0071e2e04cc355802714460a8c12f802b044e00b629f802d0d7621cc199402d8a7e3674032868b021d00ae2388027800e00ec355844106a5009641784f71369008633a80f32079007e4538cad03f235e4006401d8c4239c200dc01b13da185c53e401b8c1e18444f4401989e6026a007c1ef0fd5002623a8a94800f1aac002c0050012006c0038687075e0e52003c01b0032002400e80050d46001c0fb801f0a3a003c088833f0d0e101200fcfc90009006e00e86870012006c1d78005001e044419f822b14f5006e00e86a3000a3f2400c851d0012000c343800f01e203dc088845900ea0d6c25283bd000e08440b782651f8a3d3a00cc009049e0072004c01d000a0e34351800300120e848338edb06810026003801d000a1a8c3438009001e03c400c81f7067e10e41e681be803300743518019000e001400780f7000637741a083a70752105c004c01d0d46001c0018009048206a41a083a90b29004635181168013001c00e80050d46000c00d800f003e07dc00486cd02ea0a340f490588013001400780fb0036001c00f81f70d0e006400e86a3022603dc07280030bca0cfc00883bd0cea02440d0802100b600946f9803f084a13cc004855b035223e4039402581e20e347d7817c804314741348424803f0064002800f01f6039400d80030bca001c0f08081145e0b6c017401b8032001c00e8005071a1a8c00186870de6151c81b862503ee0abc00d80f104f605bc66e81288037151c0bf815d004a03840a54019800e0074002800f01e207ec10586a300061a1c16981d902de014419e80528023001c00e86a30d0e015c28e81d5038e01ac290400f9d420012004c20701cd001e70f8005800a119c00e4005801e00141fb801d0012003c00c80070036000c52f800f00420012003c00f000a007c18f400580321a1c00e8009001e00140158209002209940f0838b00361a8c001802705920fd408082e1039219d42bf8f8d1cee001c2a884f3038a03ac4b88af1025607d4466825708c60e6c2b7402784561a1c013402b86ce001600e8009001e0064008801b0006297c18e801100120074007801b137e049401b82c915e200ac4b888030faa000c07580051452089c5a789c307ae41bc0914005800600dc015801d0012003c008801b007200f40758af112e226fc09282c9103a1eac17f80e5003233845788003000a00b201cc01d0012003c00c801100361a1c1d78ce1137e049401b82c915e200ac4b888030faa20743d581c50dae1b5400182ff01ca1a8c1fa81010afe171c08c8e7701d613cc0168005011a1c1c0b3812b078e04742cc88e4805b049450c838306b200b201bc01d00320044007822b0d0e0024013c3af09c9006e35186870b0e04fc1fa8335041a018a008c705004e000c00d812500220b241a8897101d62bc44018709006e089c4e183d701da193201bc01100360b24092802712e20d4457888030e12000c19080eb03c200e404e864d01da3f3c08d402786420064001801b1bba011c132800f0696002200dc01d001e002445582f106410046007800906421c14008401980360e2c007801d0032072480340198012003c00c801b03ee1a1c1d784e50e0a006e004800f0ae6006400780090006004400d80a72136007401b801b0006002400789bf0032004416481250d462bc44b888030e12009c07580430c4e176c33a809721422d3a021ca29044e270c61383d6804f00dc004800f0032004400e897100360b2400189bf024a2bc440e87ab0d46401c17f81e101d6009c121803992e20b244df812515e220743d589c3012612ac050402792e2000c26a805f012e00e401340378036000c004800f0032029c00890a30057) (ReplayFast.packedGroup 6 0x181c35382290cf6205c3b78341001e0e4c0d380348073205c3b7803594ee08a456e8b5906160d9413b8a1909de139c17b8270802f1e7435380590a5a005c1fc8029006a13041f09056802f08a435380171a3500d606b800e806700cc4f7837b14c500ce1bf8379140900ae2ee85810d221834231803303ca0c3c1588495017d008e2318317032500763518060801f08a48034007800e003a00ac6a307420eca007c00f00ba164c0158045003a00e4011860108ee185415186ab04be3c5c2c9801514ca07846ef8dc100ee0f2c6048d00804708cc77c80ff0046085401a40398d56097c2a0853f005f299470482a2803b1aac022825f001e3c5c015805d0c021854026803905462964031889b14d203a4017801c8073003c30086151e2e017433d803d06121af43fe87650fa600e402f403d801e180430a8f1700ba00f4534868d00a50136355804504be14d4184404780ba367435e88a0808b0114090802a808b003c300805d0d5601140238a590099011e022802b0d560d4c02b84f300760fa4023405f913613fc5344057801e180402e804d807a226c5348ee91012132c0248a60808b011415185310611011601586ab06a600ec1f08a650a660c22015c00f00ba1aac028802b008a3c5c12f853b0c02185402682a3044e018c235889a809b003c30080510d56097c29d805d00ae0134286801e80af003c30086150d56097c29d8f1700ba3f340f08034808b014400780570546089c29b835d001e180430a86ab06a601747e681e10a4e0434022819880af017c015800f06ba015a01ec61506fe00f202fc02b00a21aac02dc5391c12299202bc05d1d2e0f1c0ab801e80570144007805d0d5601d402b8f17038a097c29d86010c2a3f340f6889b005606cc6084057801e01244f3807500a20174300861515e20c242978fcd03da00aa024c6a307120eea01bd01b006d003e003800e806b382400a40118946038a007c6ab06a6003c00880350a1e0b1201ac01108ee043401a82a300221aac1a9848304a61834007858114ca016c29e801503c2017a01ac011156a003a008c00f0d560d4c00882290f3a137c7b2811908860a642ec401180a20174355810d00220a8c1a485010a6e299423c825300d61aac12f805d1e3e2024151800f0062183413c806303222982008c10d00a2003c35583530a16004401a804905f2015c1108d7c80231aac0078e0914ca184c285849b0d160d4c11c828f00ba097c00a81e103e207fc74d81270fae1f543e885510f421f2440787f50d5e141c0088253004b09042bc40118a7201b432681970ae218ac31681af105235aa007c6ab002201742418253004a0a8c52d804b0c1a14f400740258d560d4c01286a700b2004428a80650092015a032c02500221aac1a9879d0d4e0164114851508ee00540ff829907f2401c06b8f50804b093400886ab00ba00941518a5b019a012e23b8a64804b043401280110a2a1aac1a98049008f015c011822102dd009600886ab0906160412f847714ca00542a081e104a6183402e8025008d004602586ab06a608a43ce84ef09ce149c37f829900220bda025c05100ba1aac02582a30692299423c8051054614dc03a86ab0a3a305c126825300ca18340e2825f020636746538169190d012e03a86ab06a6012c17c8479021a017403a8f1f10121f442c086ab06a629943098f3b05be0f1c0f0826b04e600541108067084610c2025c10d00ba3c7c40787090096094a03acce900a101ce112815e80d718342808f1f1012203c3e8870901823a6a02dc12100060174355805a80cb1aac12682a304a6043452d80cd0c1a1abc2c082df14ca203c0f087090105018e098838108d101861d0834080bf01741ea804680b70a8c532834900a100d6001805d04a60434345803509e61abc407870900970bbc00f40358092152c001805d00ae08840f8801f0c52016c025803500b1016e33986710976077c1e3827503d5012603f81ff00ce0fa407c804880b3008c1108d1a80af1724218404f81660ea41ed40479ee62bc4231403b9cea0b0c3398675093e127407c844b20d900de58b852f1631003e1d6800e806b0f1c74b40278d7e0de43f5401580120054013800313760d6446740278012022400ac01506ee0c7400a80270075005600a803500060f0201ac3a3002b00dc8168014805729b41178a68802b001c01b8051002a33a400a804700750056355803b06a6017401b80510a4e04342c0868b06920a8c11c825f0c260c9433c850b00a60134283882d1052232c35e83270d8e3bac231802b0fb21de41e383cf079207b418781e520f200fc4448d230dae22ec24c803502923dd405c8369002a013c12981af036a430431585c080a701146ce40519fa229b2026c89b0a0e29b201bc1bb006e00ec0038ab50d560d4c309805d0cf2011c15b86bd0a4e1fac08684830fea094c016801e808f1aac1a9861300ba149c05280458d7a0c2201bc6ab000e00ec151825f0d560d4c309805d0cf2003c2828527113600dc0864043874234cc35485e102b100fe1d086a320f200fc73f86cd02a100fe34283a10d46126c83c86cd0dae115a01ec1ed1f9900de2c080bb01de00da007c3cb001d00e60f68e3908c60f1c333901d058500de3318094805f1b04199402d8c1e4202015c5df05e5007627c851e8013002400e801b8012))) (q (q (ReplayFast.packedGroup 5 0x4c29685371cfa0a8a00dc3571f861804464837f0c2208ba007c6830d4e1e747d282290b0e003c00d402d8026009600180888027324400986a304820094013c619090e0264239804e8027286c0138ca30cfe008c2e78017194600cc5ce8b5b14322d545ac8add0c52161413b80bd0a5a39f40094027994629dc01286830d46009c01640178d46005a016cca3004a227c33f8b5b14322d5400a853b0a72004c010c25f14ca0f9c01040158c222d6400a86290b0a0c6456e400f801e0d042d180df067500ae35380278452161c271402180424152012cca30047000c5a74017874241f41f986cf08c100361988f468007000c003cca30009000e6518353000e000c0068017020e0ddc0118add0006041c5ac80150742419c83480b5033609d40a18b3d0526189c2a8825d14c9005e003801d001a2d6400b8003004641ac56e4017800e000c0118add16b60ddc5aa80170c52419c13a8153062629da011c37914ed007637786b2801b328c00e848300190076003800300462d5400b801d1646003459e85310d7a19ec05d804a8047093c006401d801a2ad400a800d0906001c006801d00062cc45aa858115ba2d6c00b8b3d16b218a40258003059e03141e3803b04bd007600e80071662001c00682bf025a067c23b8003167a124c5ac8add0cf6299401181dd04bd008e59e842b15ba01e41d88a18803b00340018007167a14d4299825f14ca0f8401d400d800e000c006801d0046005400983a116b21aec01284870381008e003800316b2008c56e86bf003a2c8c009800d004a09041688235088a02cc23c806914ca04ec13940258c0e19ec3f587f510062d545ad8017043218a40168a1914ca00c417e4023800e003400e805516622b745918013091e000c5aa86bf0b020dbc532847916b6005c306802314ed00762c98685004e009437883a1003a11b41cb8043002900960138025004e11e40038003166200d45a3867b14ca184c5ac8427102e1edc77e8b3c804f009c015850b007e0e8400e83d907d23a0c1108119005100ae01380070006003400b8b5b0c1a19ec0158a7715ba2d5435f858105c61b1c23183c70e6e0c5c74b825f060e34ac59e402b800e000c02d8b46804f00540038003001a005c5ad860d094e2d1c11c867b006a235c42b885b14ee2cc456e8b5509fa3d9c01386bf0b020b8c38487c708c600ac0f681bd1eee19340cb81b7036215648304035800e414a00bc2a916b5003600b822909be01bc205866b0cea00343728f8d15820a240338517019e09c200bd06b0d4e08a400b8341001e069c1c980070006004c2138b590c0e19ec01c4017800e005c213800316b2) (ReplayFast.packedGroup 4 0x22006c001001a1a0400c8683040218842fa818d1e2200241e38b311646123c00d838f206d006e5328b230a7a2d6435d8e7b150a291c7ce8f948033003434080178006062200ac10d16a90036000800d0402002c009801500123c441f38cb90afe29245328b3116b62d1c5aa8b59167a18a42a982e8802b00040c6800c80270004006869d03a23c42006c003003a0622000c00d0bfa0004300800d0006022435583530596094c308805d002a17d4009847705460934532853d002e01241238af10149005e02e86af10120a8c3558f1704be018c1078046802b1aac1a985f514b50006000800d0a360d4a000c015001a146c0cf8ab51c2a0e9c20d81210001005600a84830019005600b8683002a1a9c11480190b0e0a9200ac00d0a36006c5918b5514322d6c542889f08ee299429e80148003299450c825f0206291c000401b802e17d40064017801a000c3408b4e80271a0c015400180ee0004383808b1b8209ca006c00d001f328c1a9400d8026014400682410d46009c016400d80260174651801b005a0084007801706ba2bc433c8253021a003400f868b0fd618a405487f5032e00ba010c01b006600b200dc013005a003c651802d003614ec29c8021006d006e009805d0036003412680751512061200dc01300ba006c00b8af08067)) (q (ReplayFast.packedGroup 3 0x3400583a50012080465c8f11086609cc21084151ced002e0008003018600260018107002d000e000800d00620024341800b0006188481b400b8016000400486210402003400180310bea3c4404c810307d604640088e83065a021a005c001031a002600680030a22005a001c00100060024012800380020034001800b002606047888b5b168e00545328b591cf60f1c29c8b3d087a10ac2cf879a802700040c680038006004c5a7400d801a000400c80098402002200cc025001b006400680011972162c788861d05f201c410082bd00821624014826b03c6229c17d8e6d073e01cc2ca4019801a041c0114009a09a) (ReplayFast.packedGroup 0 0x328c002829b000e003c000800305f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28677 : (runProg 6 (evenMask 217) (s28677,get4 s28677 0) p28677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z903,(R Z5231 u117 117),Z903,Z903⟩,⟨Z1791,Z6030,Z1791,Z1791⟩,Z2744⟩,⟨⟨Z291,(R Z4761 u76 76),Z291,Z291⟩,⟨Z1049,Z5377,Z1049,Z1049⟩,⟨(R u104 Z2072 104),Z7064,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z488 u76 76),(R (R Z4885 u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1231,Z5584,Z1231,Z1231⟩,Z2254,Z3321⟩,⟨⟨Z704,(R Z5033 u109 109),Z704,Z704⟩,⟨(R u62 Z1519 62),Z5740,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 Z2509 57),Z3611⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z5262,Z945,Z945⟩,⟨(R u100 Z1859 100),Z6731,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4791 u76 76) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1090,(R (R Z5437 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u121 Z2123 121),Z7440,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R Z543 u76 76),Z4926,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1338 u89 89) u92 92),(R (R Z5614 u32 32) u96 96),(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,Z2310,Z3388⟩,⟨⟨(R u71 Z742 71),Z5083,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1592 127),(R Z5766 u109 109),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2592,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4318 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,Z5292,Z974,Z974⟩,⟨Z1949,(R Z6816 u116 116),Z1949,Z1949⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z363 71),(R (R Z4822 u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5486 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R Z7641 u116 116),Z2187,Z2187⟩,(R u62 Z3182 62)⟩,⟨⟨(R u28 Z566 28),Z4972,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5633 u32 32) u96 96),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u62 Z2368 62),Z3491⟩,⟨⟨Z799,(R (R Z5124 u32 32) u96 96),Z799,Z799⟩,⟨(R u65 Z1703 65),Z5799,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2635,Z3754⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4614,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z990 28),(R (R Z5327 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2018 71),Z6897,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z431 65),(R Z4859 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R Z5538 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2228,(R u127 Z3247 127)⟩,⟨⟨Z653,Z5002,Z653,Z653⟩,⟨Z1461,Z5712,Z1461,Z1461⟩,(R u127 Z2437 127),Z3550⟩,⟨⟨Z864,Z5185,Z864,Z864⟩,⟨(R u100 Z1749 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2670,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,(R (R Z5237 u32 32) u96 96),Z907,Z907⟩,⟨(R u100 Z1797 100),Z6071,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u62 Z2780 62)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4771 u32 32) u76 76) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5393 u109 109) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z2076 104),(R Z7200 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3018⟩,⟨⟨Z493,(R Z4891 u76 76),Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5601 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2269,Z3335⟩,⟨⟨(R u7 Z713 7),Z5039,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1536 126),Z5745,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2541 121),Z3633⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3997 u32 32) u76 76) u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z5270,Z952,Z952⟩,⟨Z1877,Z6760,Z1877,Z1877⟩,Z2826⟩,⟨⟨(R u71 Z328 71),(R Z4796 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z5441 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2154,Z7490,Z2154,Z2154⟩,(R u121 Z3060 121)⟩,⟨⟨Z551,(R Z4933 u117 117),Z551,Z551⟩,⟨(R u28 Z1346 28),(R (R Z5619 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2319,Z3427⟩,⟨⟨(R u71 Z749 71),Z5100,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1598 127),Z5771,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2607 u116 116),Z3712⟩⟩,⟨⟨⟨Z87,(R (R Z4434 u32 32) u96 96),Z87,Z87⟩,⟨(R u28 Z978 28),(R Z5299 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,(R Z6879 u116 116),Z1977,Z1977⟩,(R Z2900 u64 64)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1141 7),(R Z5503 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2196,(R u126 Z3200 126)⟩,⟨⟨Z609,Z4976,Z609,Z609⟩,⟨(R u28 Z1397 28),(R (R Z5638 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u126 Z2391 126),Z3503⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5150,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1718,Z5805,Z1718,Z1718⟩,Z2656,Z3762⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4666,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1008,(R (R Z5343 u32 32) u96 96),Z1008,Z1008⟩,⟨(R u71 Z2023 71),Z6906,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2948 57)⟩,⟨⟨Z453,(R (R Z4864 u76 76) u117 117),Z453,Z453⟩,⟨Z1182,(R Z5547 u117 117),Z1182,Z1182⟩,Z2237,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z664,(R Z5008 u117 117),Z664,Z664⟩,⟨Z1472,(R Z5725 u109 109),Z1472,Z1472⟩,Z2454,Z3570⟩,⟨⟨Z879,Z5197,Z879,Z879⟩,⟨(R u100 Z1753 100),Z5841,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2677,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,(R (R Z5241 u32 32) u96 96),Z913,Z913⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6343 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z305 7),(R Z4777 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5413 u117 117),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z7292 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z517,(R (R Z4899 u76 76) u117 117),Z517,Z517⟩,⟨Z1293,(R (R Z5605 u32 32) u96 96),Z1293,Z1293⟩,Z2274,Z3353⟩,⟨⟨(R u7 Z720 7),Z5049,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1547 u96 96),Z5754,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R Z2556 u117 117),Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4014 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z966,Z5274,Z966,Z966⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6791 u116 116),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z332 71),(R Z4803 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,Z5466,Z1121,Z1121⟩,⟨Z2162,(R Z7510 u116 116),Z2162,Z2162⟩,(R Z3118 u116 116)⟩,⟨⟨Z555,Z4947,Z555,Z555⟩,⟨Z1355,(R (R Z5623 u32 32) u96 96),Z1355,Z1355⟩,(R u62 Z2354 62),Z3446⟩,⟨⟨Z765,(R (R Z5116 u32 32) u96 96),Z765,Z765⟩,⟨(R u1 Z1672 1),(R Z5779 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2612 u116 116),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4451 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z5305,Z982,Z982⟩,⟨(R u7 Z1995 7),Z6887,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2926 u116 116)⟩,⟨⟨Z387,(R (R (R Z4833 u32 32) u76 76) u96 96),Z387,Z387⟩,⟨(R u7 Z1148 7),(R (R Z5512 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2212,(R u126 Z3206 126)⟩,⟨⟨Z628,(R (R Z4982 u32 32) u96 96),Z628,Z628⟩,⟨(R u28 Z1404 28),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2401,Z3521⟩,⟨⟨(R u1 Z823 1),Z5163,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R Z5818 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2660 u116 116),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5347 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6957 u116 116),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u121 Z2955 121)⟩,⟨⟨Z472,(R Z4870 u76 76),Z472,Z472⟩,⟨(R Z1207 u32 32),(R (R Z5562 u109 109) u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2241,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z683,Z5014,Z683,Z683⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5729 u109 109),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R (R Z2478 u40 40) u64 64),Z3591⟩,⟨⟨Z891,(R (R Z5209 u32 32) u96 96),Z891,Z891⟩,⟨Z1758,Z5855,Z1758,Z1758⟩,(R Z2689 u36 36),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5245 u32 32) u96 96),Z940,Z940⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6713,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z315 7),(R Z4785 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R (R Z5433 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u57 Z2102 57),Z7412,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3046 121)⟩,⟨⟨Z535,(R (R Z4908 u32 32) u96 96),Z535,Z535⟩,⟨Z1313,(R (R Z5610 u32 32) u96 96),Z1313,Z1313⟩,(R u100 Z2282 100),Z3382⟩,⟨⟨(R u71 Z733 71),Z5067,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5761 u109 109),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2581,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4138 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,(R Z5286 u109 109),Z970,Z970⟩,⟨Z1924,Z6802,Z1924,Z1924⟩,(R u127 Z2859 127)⟩,⟨⟨(R u7 Z340 7),(R Z4811 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,Z5476,Z1126,Z1126⟩,⟨Z2171,(R Z7586 u116 116),Z2171,Z2171⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u28 Z562 28),Z4959,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1385,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1385,Z1385⟩,(R u62 Z2362 62),Z3469⟩,⟨⟨(R Z779 u32 32),(R (R Z5120 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1695 65),(R Z5784 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2623,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4462 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R (R Z5314 u32 32) u96 96),Z986,Z986⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6892,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z418 65),(R Z4850 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5517 u32 32) u96 96) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2222,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z4986 u32 32) u96 96),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u28 Z1414 28),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2406,Z3545⟩,⟨⟨(R u65 Z849 65),Z5178,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1740 100),(R Z5826 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2664 u116 116),Z3787⟩⟩,⟨⟨⟨Z287,(R Z4753 u76 76),Z287,Z287⟩,⟨Z1038,(R Z5365 u109 109),Z1038,Z1038⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6990 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z484,(R (R Z4880 u76 76) u109 109),Z484,Z484⟩,⟨Z1221,Z5574,Z1221,Z1221⟩,Z2246,(R u126 Z3304 126)⟩,⟨⟨Z700,Z5018,Z700,Z700⟩,⟨(R u62 Z1507 62),(R Z5734 u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u104 Z2489 104),Z3596⟩,⟨⟨Z897,Z5220,Z897,Z897⟩,⟨(R Z1787 u36 36),(R Z5864 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2735,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,Z5232,Z904,Z904⟩,⟨(R u100 Z1793 100),Z6031,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2772⟩,⟨⟨Z293,(R Z4762 u76 76),Z293,Z293⟩,⟨Z1060,(R Z5378 u117 117),Z1060,Z1060⟩,⟨(R u104 (R u100 Z2073 100) 104),Z7078,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z489 u76 76),(R Z4886 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1232 u96 96),(R (R Z5598 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2255,Z3322⟩,⟨⟨Z705,(R Z5034 u109 109),Z705,Z705⟩,⟨(R u62 Z1520 62),Z5741,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2512 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,(R Z5264 u117 117),Z947,Z947⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6733,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z321 71),(R Z4792 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1093,(R (R Z5438 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u121 Z2125 121),(R Z7442 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R Z544 u76 76),(R Z4929 u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1340 u92 92),(R (R Z5615 u32 32) u96 96),(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2313,Z3390⟩,⟨⟨(R u71 Z745 71),Z5085,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1594 127),Z5768,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2593,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4319 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),(R Z5294 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 Z1951 104),Z6818,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2878⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4824 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1135 7),(R Z5490 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,(R Z7683 u116 116),Z2188,Z2188⟩,(R u62 Z3192 62)⟩,⟨⟨Z599,Z4973,Z599,Z599⟩,⟨(R (R Z1390 u89 89) u92 92),(R (R (R Z5634 u32 32) u96 96) u117 117),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u126 Z2386 126),Z3498⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5125 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1704 65),Z5800,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2651,Z3756⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4637 u109 109),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z997,Z5338,Z997,Z997⟩,⟨(R u71 Z2019 71),Z6898,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z436 u89 89),(R Z4861 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1172 71),Z5542,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2230,(R u127 Z3254 127)⟩,⟨⟨Z654,(R Z5004 u109 109),Z654,Z654⟩,⟨Z1464,(R Z5713 u117 117),Z1464,Z1464⟩,(R u127 Z2444 127),Z3563⟩,⟨⟨Z869,(R Z5188 u117 117),Z869,Z869⟩,⟨(R u100 Z1750 100),(R (R Z5833 u109 109) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2671,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R (R Z5238 u32 32) u96 96),Z908,Z908⟩,⟨(R u100 Z1799 100),(R Z6095 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2781 62)⟩,⟨⟨(R Z297 u69 69),(R Z4774 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5395 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z2080 104),Z7240,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z503,(R Z4892 u76 76),Z503,Z503⟩,⟨(R u57 Z1242 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2270 100),Z3337⟩,⟨⟨(R u7 Z714 7),Z5040,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),(R Z5747 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2542 121),Z3642⟩⟩,⟨⟨⟨Z35,(R (R (R Z3998 u32 32) u76 76) u96 96),Z35,Z35⟩,⟨Z958,Z5271,Z958,Z958⟩,⟨Z1879,(R Z6762 u116 116),Z1879,Z1879⟩,Z2831⟩,⟨⟨(R u71 Z329 71),(R Z4797 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,Z5457,Z1107,Z1107⟩,⟨Z2157,Z7497,Z2157,Z2157⟩,Z3071⟩,⟨⟨(R u28 Z552 28),Z4934,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1347 28),(R (R Z5620 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2320,Z3428⟩,⟨⟨(R u71 Z751 71),(R (R Z5102 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u96 96),Z5772,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2608 u116 116),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z979 28),Z5300,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1990 7),Z6884,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2902 u40 40) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5504 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2198,(R u126 Z3201 126)⟩,⟨⟨Z620,Z4977,Z620,Z620⟩,⟨(R u28 Z1398 28),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2393 126),Z3505⟩,⟨⟨Z811,Z5151,Z811,Z811⟩,⟨Z1729,(R Z5812 u117 117),Z1729,Z1729⟩,Z2657,Z3763⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4710 u117 117),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R (R Z5344 u32 32) u96 96) u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6928,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u121 Z2949 121)⟩,⟨⟨Z456,(R Z4865 u76 76),Z456,Z456⟩,⟨Z1195,Z5549,Z1195,Z1195⟩,Z2238,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z675,Z5009,Z675,Z675⟩,⟨Z1475,(R Z5726 u109 109),Z1475,Z1475⟩,Z2461,Z3585⟩,⟨⟨Z881,(R Z5204 u117 117),Z881,Z881⟩,⟨(R u100 Z1754 100),Z5845,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2679,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,(R (R Z5242 u32 32) u96 96),Z914,Z914⟩,⟨(R u100 Z1846 100),Z6477,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z306 7),(R Z4778 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1078,(R (R Z5418 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u57 Z2095 57),Z7303,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3033 57)⟩,⟨⟨Z518,(R Z4901 u76 76),Z518,Z518⟩,⟨(R u28 Z1299 28),(R (R Z5606 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u100 Z2276 100),Z3355⟩,⟨⟨(R u7 Z722 7),Z5054,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5756,Z1553,Z1553⟩,Z2560,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4018 u76 76) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z5275,Z967,Z967⟩,⟨(R (R Z1920 u69 69) u117 117),Z6793,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4806 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1123,Z5467,Z1123,Z1123⟩,⟨Z2163,Z7518,Z2163,Z2163⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u28 Z556 28),(R Z4948 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1358,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1358,Z1358⟩,(R u62 Z2356 62),Z3454⟩,⟨⟨Z771,(R (R Z5117 u32 32) u96 96),Z771,Z771⟩,⟨(R u65 Z1689 65),Z5780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2613,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4454 u32 32) u96 96) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R Z5307 u117 117),Z983,Z983⟩,⟨(R u7 Z1996 7),Z6888,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R (R Z5514 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2217,(R u126 Z3207 126)⟩,⟨⟨Z631,(R (R (R Z4983 u32 32) u96 96) u109 109),Z631,Z631⟩,⟨(R u28 Z1408 28),(R (R Z5644 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2402,Z3524⟩,⟨⟨(R u65 Z840 65),(R Z5166 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u36 36),(R (R Z5819 u109 109) u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2661 u116 116),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4747 u76 76) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z5348 u32 32) u96 96) u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6978,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u121 Z2956 121)⟩,⟨⟨Z473,(R (R Z4872 u76 76) u117 117),Z473,Z473⟩,⟨Z1209,(R Z5564 u109 109),Z1209,Z1209⟩,Z2242,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z685,Z5015,Z685,Z685⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5730 u109 109),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R (R Z2480 u40 40) u64 64),Z3593⟩,⟨⟨Z892,Z5216,Z892,Z892⟩,⟨Z1763,(R Z5857 u117 117),Z1763,Z1763⟩,(R Z2690 u36 36),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,Z5258,Z941,Z941⟩,⟨(R u100 Z1853 100),Z6717,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4786 u32 32) u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1084,(R (R Z5434 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u121 Z2112 121),(R Z7421 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z538,Z4915,Z538,Z538⟩,⟨Z1331,(R (R Z5611 u32 32) u96 96),Z1331,Z1331⟩,(R u100 Z2285 100),Z3384⟩,⟨⟨(R u71 Z736 71),Z5068,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u63 63),(R Z5763 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2582,Z3671⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4179,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R Z5288 u109 109) u117 117),Z971,Z971⟩,⟨Z1931,(R Z6804 u116 116),Z1931,Z1931⟩,(R u127 Z2860 127)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,Z5479,Z1127,Z1127⟩,⟨Z2183,(R Z7628 u116 116),Z2183,Z2183⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u28 Z563 28),Z4960,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1386,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1386,Z1386⟩,(R u62 Z2364 62),Z3471⟩,⟨⟨(R Z782 u32 32),(R (R Z5121 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2629,Z3737⟩⟩,⟨⟨⟨Z141,(R (R Z4463 u32 32) u96 96),Z141,Z141⟩,⟨(R u28 Z987 28),Z5318,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6893,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4851 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R (R Z5518 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2223,(R u127 Z3242 127)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z4987 u32 32) u96 96) u117 117),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5650 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R Z2427 u63 63),Z3546⟩,⟨⟨(R u65 Z853 65),Z5180,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1741 100),(R (R Z5828 u109 109) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2665,Z3793⟩⟩,⟨⟨⟨Z288,(R Z4754 u76 76),Z288,Z288⟩,⟨Z1041,(R Z5369 u117 117),Z1041,Z1041⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z7032 u116 116),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z485,(R (R Z4881 u76 76) u109 109),Z485,Z485⟩,⟨Z1227,Z5575,Z1227,Z1227⟩,Z2248,Z3317⟩,⟨⟨Z701,Z5019,Z701,Z701⟩,⟨(R u62 Z1509 62),Z5735,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u104 Z2498 104),Z3606⟩,⟨⟨Z899,(R (R Z5222 u32 32) u96 96),Z899,Z899⟩,⟨(R Z1788 u36 36),Z5866,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2740,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z5233,Z905,Z905⟩,⟨(R u100 Z1794 100),Z6041,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 Z2774 62)⟩,⟨⟨(R Z294 u69 69),(R Z4766 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1070 u69 69),Z5380,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7124,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z490 u76 76),(R Z4887 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1233 u96 96),(R (R Z5599 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2258,Z3325⟩,⟨⟨(R u7 Z707 7),Z5036,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1533 126),(R Z5743 u117 117),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u57 Z2518 57),Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z948,Z5265,Z948,Z948⟩,⟨(R (R u100 Z1868 100) u116 116),Z6744,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R Z2821 u117 117)⟩,⟨⟨(R u71 Z322 71),(R Z4794 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1098,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1098,Z1098⟩,⟨(R Z2131 u109 109),Z7475,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3058 121)⟩,⟨⟨Z545,Z4931,Z545,Z545⟩,⟨Z1341,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1341,Z1341⟩,Z2316,Z3422⟩,⟨⟨(R u71 Z746 71),(R (R Z5089 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1595 127),Z5769,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2596,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,Z5295,Z976,Z976⟩,⟨(R u104 Z1963 104),Z6835,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2885⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5495 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R Z7721 u116 116),Z2189,Z2189⟩,(R u62 Z3193 62)⟩,⟨⟨Z602,Z4974,Z602,Z602⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R Z5635 u32 32) u96 96),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u126 Z2388 126),Z3500⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5146,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1706,Z5802,Z1706,Z1706⟩,Z2652,Z3758⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4638 u109 109),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z999,(R (R Z5341 u32 32) u96 96),Z999,Z999⟩,⟨(R u71 Z2021 71),(R Z6899 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,(R Z4862 u76 76),Z440,Z440⟩,⟨(R u71 Z1174 71),(R Z5543 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2233,(R u127 Z3257 127)⟩,⟨⟨Z657,Z5005,Z657,Z657⟩,⟨Z1469,Z5714,Z1469,Z1469⟩,(R u127 Z2446 127),Z3566⟩,⟨⟨Z873,Z5190,Z873,Z873⟩,⟨(R u100 Z1751 100),(R Z5835 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2673,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z910,(R (R (R Z5239 u32 32) u96 96) u109 109),Z910,Z910⟩,⟨Z1805,Z6209,Z1805,Z1805⟩,(R u62 Z2783 62)⟩,⟨⟨(R Z298 u69 69),(R Z4775 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5401,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2083,Z7242,Z2083,Z2083⟩,(R u57 Z3021 57)⟩,⟨⟨Z514,(R Z4896 u76 76),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R Z5603 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2271,Z3351⟩,⟨⟨(R u7 Z716 7),Z5044,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),(R Z5748 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2547 121),Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3999 u32 32) u76 76) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,Z5272,Z961,Z961⟩,⟨Z1893,Z6780,Z1893,Z1893⟩,Z2832⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,Z5462,Z1114,Z1114⟩,⟨Z2159,(R Z7499 u116 116),Z2159,Z2159⟩,(R u28 Z3091 28)⟩,⟨⟨Z553,Z4935,Z553,Z553⟩,⟨(R u28 Z1349 28),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2348,Z3430⟩,⟨⟨Z758,(R Z5111 u117 117),Z758,Z758⟩,⟨(R u1 Z1663 1),Z5776,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2610 u116 116),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4442 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z5301,Z980,Z980⟩,⟨(R u7 Z1992 7),Z6885,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2904 u40 40) u64 64)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1145 7),(R (R Z5510 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2200,(R u126 Z3202 126)⟩,⟨⟨Z621,(R (R Z4980 u32 32) u96 96),Z621,Z621⟩,⟨(R u28 Z1402 28),(R (R Z5640 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u126 Z2394 126),Z3506⟩,⟨⟨(R u1 Z814 1),Z5155,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1730,Z5814,Z1730,Z1730⟩,Z2658,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4738 u32 32) u76 76) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1019 u116 116),(R (R Z5345 u32 32) u96 96),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u104 Z2058 104),Z6942,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u121 Z2951 121)⟩,⟨⟨Z458,(R Z4866 u76 76),Z458,Z458⟩,⟨(R Z1203 u32 32),(R Z5551 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2239,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z677,Z5010,Z677,Z677⟩,⟨Z1487,(R Z5727 u109 109),Z1487,Z1487⟩,(R (R Z2475 u40 40) u64 64),Z3586⟩,⟨⟨Z882,Z5205,Z882,Z882⟩,⟨Z1755,Z5850,Z1755,Z1755⟩,Z2681,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R (R Z5243 u32 32) u96 96) u117 117),Z915,Z915⟩,⟨(R u100 Z1848 100),Z6517,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z308 7),(R Z4781 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5428,Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z7349,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3034 57)⟩,⟨⟨Z519,Z4904,Z519,Z519⟩,⟨(R u28 Z1300 28),(R (R Z5608 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u100 Z2279 100),Z3357⟩,⟨⟨(R u7 Z723 7),Z5059,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1574 u32 32),Z5758,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2576,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4030 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,Z5278,Z968,Z968⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6794,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u127 Z2856 127)⟩,⟨⟨Z334,(R Z4807 u76 76),Z334,Z334⟩,⟨Z1124,Z5470,Z1124,Z1124⟩,⟨Z2164,(R Z7520 u116 116),Z2164,Z2164⟩,(R Z3120 u92 92)⟩,⟨⟨(R u28 Z558 28),(R (R Z4953 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1359,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1359,Z1359⟩,(R u62 Z2358 62),Z3456⟩,⟨⟨Z773,(R (R Z5118 u32 32) u96 96),Z773,Z773⟩,⟨(R u65 Z1692 65),Z5781,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2619,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4458 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),(R Z5308 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),Z6889,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4835 u32 32) u76 76) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5515 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2219,(R u126 Z3208 126)⟩,⟨⟨Z637,(R (R Z4984 u32 32) u96 96),Z637,Z637⟩,⟨(R u28 Z1409 28),(R (R Z5645 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2403,Z3531⟩,⟨⟨(R u65 Z843 65),(R Z5170 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u36 36),(R Z5821 u109 109),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2662 u116 116),Z3780⟩⟩,⟨⟨⟨Z247,(R Z4748 u76 76),Z247,Z247⟩,⟨Z1023,(R (R Z5349 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u104 Z2064 104),(R Z6980 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z2961 121)⟩,⟨⟨Z476,(R Z4873 u76 76),Z476,Z476⟩,⟨Z1215,Z5572,Z1215,Z1215⟩,Z2243,(R u126 Z3301 126)⟩,⟨⟨Z696,Z5016,Z696,Z696⟩,⟨(R (R Z1499 u89 89) u125 125),Z5732,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u104 Z2485 104),Z3594⟩,⟨⟨Z894,(R Z5218 u117 117),Z894,Z894⟩,⟨Z1779,(R Z5858 u117 117),Z1779,Z1779⟩,(R Z2691 u36 36),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5260 u109 109),Z942,Z942⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6719,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z317 7),(R Z4789 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1087,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1087,Z1087⟩,⟨(R u121 Z2117 121),Z7430,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z540 u76 76),Z4919,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1336 u89 89) u92 92),(R (R Z5612 u32 32) u96 96),(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,(R Z2291 u76 76),Z3385⟩,⟨⟨(R u71 Z739 71),Z5071,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R (R Z5764 u109 109) u117 117),Z1590,Z1590⟩,Z2585,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4262 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),(R Z5289 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1945 u40 40),Z6807,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u71 Z361 71),(R Z4816 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1128,(R Z5481 u109 109),Z1128,Z1128⟩,⟨Z2185,(R Z7632 u116 116),Z2185,Z2185⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z564,(R (R Z4966 u32 32) u96 96),Z564,Z564⟩,⟨Z1387,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1387,Z1387⟩,(R u62 Z2365 62),Z3472⟩,⟨⟨(R Z783 u32 32),(R (R Z5122 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1700 65),(R Z5794 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z3738⟩⟩,⟨⟨⟨Z162,Z4542,Z162,Z162⟩,⟨(R u28 Z988 28),Z5320,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6894,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z424 65),(R Z4856 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R Z5519 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2224,(R u127 Z3244 127)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z4988 u32 32) u96 96),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1447,(R Z5709 u109 109),Z1447,Z1447⟩,(R u127 Z2433 127),Z3547⟩,⟨⟨(R u65 Z856 65),Z5181,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z5829 u109 109),Z1743,Z1743⟩,Z2667,Z3799⟩⟩,⟨⟨⟨Z289,(R (R (R Z4755 u32 32) u76 76) u96 96),Z289,Z289⟩,⟨Z1044,Z5370,Z1044,Z1044⟩,⟨(R u104 Z2070 104),Z7038,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z486,(R Z4883 u76 76),Z486,Z486⟩,⟨(R Z1229 u96 96),(R Z5577 u117 117),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2249,Z3318⟩,⟨⟨Z702,(R Z5031 u109 109),Z702,Z702⟩,⟨(R u62 Z1510 62),Z5736,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2503,Z3609⟩,⟨⟨Z901,Z5229,Z901,Z901⟩,⟨(R Z1789 u36 36),(R Z5869 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2741,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z906,(R (R Z5236 u32 32) u96 96),Z906,Z906⟩,⟨(R u100 Z1796 100),Z6043,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u62 Z2777 62)⟩,⟨⟨(R Z295 u69 69),(R Z4768 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5388,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z7168 u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z492 u76 76),(R (R Z4890 u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1234 u96 96),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2261,Z3326⟩,⟨⟨(R u7 Z710 7),(R Z5038 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1535 126),Z5744,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2535 121),Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z5266,Z950,Z950⟩,⟨Z1874,Z6749,Z1874,Z1874⟩,Z2825⟩,⟨⟨(R u71 Z327 71),(R (R Z4795 u76 76) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1101,(R (R Z5440 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2136,(R Z7484 u116 116),Z2136,Z2136⟩,(R u121 Z3059 121)⟩,⟨⟨(R u28 Z549 28),Z4932,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1344 28),(R (R Z5618 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2318,Z3425⟩,⟨⟨(R u71 Z748 71),Z5093,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1597 127),(R Z5770 u117 117),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2605,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4430 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,Z5296,Z977,Z977⟩,⟨Z1975,(R Z6837 u116 116),Z1975,Z1975⟩,(R (R Z2899 u40 40) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4828 u32 32) u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),Z5496,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z7728 u116 116),Z2194,Z2194⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z605,(R Z4975 u117 117),Z605,Z605⟩,⟨(R Z1393 u89 89),(R (R Z5636 u32 32) u96 96),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u126 Z2390 126),Z3501⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5148,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1712,Z5804,Z1712,Z1712⟩,Z2655,Z3759⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4639 u109 109),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1002,(R (R Z5342 u32 32) u96 96),Z1002,Z1002⟩,⟨(R u71 Z2022 71),Z6900,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z452,(R Z4863 u76 76),Z452,Z452⟩,⟨(R u71 Z1175 71),Z5544,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2236,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z663,Z5006,Z663,Z663⟩,⟨Z1470,Z5715,Z1470,Z1470⟩,(R Z2449 u109 109),Z3568⟩,⟨⟨Z877,(R (R Z5195 u32 32) u96 96),Z877,Z877⟩,⟨(R u100 Z1752 100),Z5840,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2675,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R (R Z5240 u32 32) u96 96),Z911,Z911⟩,⟨Z1817,(R Z6341 u116 116),Z1817,Z1817⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z304 7),(R (R Z4776 u76 76) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5409,Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z7288 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57)⟩,⟨⟨Z515,(R (R Z4898 u76 76) u117 117),Z515,Z515⟩,⟨(R u28 Z1290 28),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u100 Z2273 100),Z3352⟩,⟨⟨(R u7 Z719 7),Z5045,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),Z5750,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2548 121),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4010 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z964,(R Z5273 u117 117),Z964,Z964⟩,⟨Z1897,Z6782,Z1897,Z1897⟩,(R Z2847 u63 63)⟩,⟨⟨(R u71 Z331 71),(R Z4802 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R Z5465 u109 109),Z1119,Z1119⟩,⟨Z2161,Z7508,Z2161,Z2161⟩,(R Z3092 u64 64)⟩,⟨⟨(R u28 Z554 28),(R (R Z4939 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1352,(R (R Z5622 u32 32) u96 96),Z1352,Z1352⟩,(R u62 Z2351 62),Z3443⟩,⟨⟨Z762,Z5113,Z762,Z762⟩,⟨(R u1 Z1666 1),Z5777,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2611,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4450 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z981 28),(R Z5303 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1993 7),Z6886,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1146 7),(R (R Z5511 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2207,(R u126 Z3203 126)⟩,⟨⟨Z625,(R (R Z4981 u32 32) u96 96),Z625,Z625⟩,⟨(R u28 Z1403 28),(R (R Z5641 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2396 u109 109),Z3519⟩,⟨⟨(R u1 Z817 1),Z5158,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1731,(R Z5817 u109 109),Z1731,Z1731⟩,Z2659,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5346 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u104 Z2059 104),Z6955,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u121 Z2952 121)⟩,⟨⟨Z459,(R Z4869 u76 76),Z459,Z459⟩,⟨Z1205,(R Z5559 u109 109),Z1205,Z1205⟩,Z2240,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z678,(R Z5013 u109 109),Z678,Z678⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5728 u109 109) u117 117),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R Z2477 u64 64),Z3589⟩,⟨⟨Z887,Z5206,Z887,Z887⟩,⟨Z1757,Z5854,Z1757,Z1757⟩,Z2684,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5244 u32 32) u96 96),Z938,Z938⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6695 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z314 7),(R Z4782 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1081,(R (R Z5432 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u57 Z2099 57),Z7407,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z531,Z4907,Z531,Z531⟩,⟨(R u28 Z1302 28),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2280,Z3359⟩,⟨⟨(R u7 Z725 7),(R (R Z5060 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1576 u32 32) u63 63),Z5759,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,Z2579,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z5283,Z969,Z969⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6795,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z2857⟩,⟨⟨(R u7 Z339 7),(R (R Z4809 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,Z5471,Z1125,Z1125⟩,⟨Z2166,Z7584,Z2166,Z2166⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u28 Z560 28),Z4955,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1384,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1384,Z1384⟩,(R u62 Z2360 62),Z3458⟩,⟨⟨Z776,(R (R (R Z5119 u32 32) u96 96) u109 109),Z776,Z776⟩,⟨(R u65 Z1694 65),(R Z5783 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2620,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4461 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),Z5310,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6890,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R Z5516 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2220,(R u126 Z3209 126)⟩,⟨⟨(R Z646 u69 69),(R (R Z4985 u32 32) u96 96),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1410 28),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2405,Z3534⟩,⟨⟨(R u65 Z847 65),Z5176,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1739 100),(R Z5825 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2663 u116 116),Z3782⟩⟩,⟨⟨⟨Z267,(R Z4749 u76 76),Z267,Z267⟩,⟨Z1032,(R (R Z5350 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6988,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨Z483,(R Z4874 u76 76),Z483,Z483⟩,⟨Z1220,(R Z5573 u117 117),Z1220,Z1220⟩,Z2245,(R u126 Z3302 126)⟩,⟨⟨Z699,(R Z5017 u117 117),Z699,Z699⟩,⟨Z1500,Z5733,Z1500,Z1500⟩,Z2487,Z3595⟩,⟨⟨Z895,Z5219,Z895,Z895⟩,⟨Z1782,Z5860,Z1782,Z1782⟩,Z2729,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,Z5261,Z943,Z943⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6720,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z319 71),(R Z4790 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5436 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z7432 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z541 u76 76),(R (R Z4924 u32 32) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R (R Z5613 u32 32) u96 96) u117 117),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,Z2304,Z3386⟩,⟨⟨(R u71 Z740 71),(R (R Z5075 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R Z5765 u109 109),Z1591,Z1591⟩,Z2586,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4317 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R Z5290 u109 109),Z973,Z973⟩,⟨(R Z1948 u40 40),Z6814,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z4818 u76 76) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5485 u109 109),Z1129,Z1129⟩,⟨Z2186,Z7639,Z2186,Z2186⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u28 Z565 28),(R Z4971 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z5632 u32 32) u96 96),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u62 Z2367 62),Z3489⟩,⟨⟨Z788,(R (R (R Z5123 u32 32) u96 96) u117 117),Z788,Z788⟩,⟨(R u65 Z1701 65),Z5796,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2633,Z3739⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4578,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z989,Z5324,Z989,Z989⟩,⟨(R u71 Z2016 71),Z6895,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z428 65),(R Z4857 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),(R Z5534 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2226,(R u127 Z3246 127)⟩,⟨⟨Z652,(R (R Z4989 u32 32) u96 96),Z652,Z652⟩,⟨Z1455,Z5710,Z1455,Z1455⟩,(R u127 Z2435 127),Z3548⟩,⟨⟨(R Z859 u89 89),Z5184,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1744,(R Z5830 u109 109),Z1744,Z1744⟩,Z2668,Z3800⟩⟩,⟨⟨⟨Z290,(R Z4759 u76 76),Z290,Z290⟩,⟨Z1046,Z5371,Z1046,Z1046⟩,⟨(R u104 Z2071 104),Z7049,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z487 u76 76),(R Z4884 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1230 u96 96),(R Z5581 u117 117),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2252,Z3319⟩,⟨⟨Z703,(R (R Z5032 u109 109) u117 117),Z703,Z703⟩,⟨(R u62 Z1518 62),(R Z5739 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2507,Z3610⟩,⟨⟨Z902,Z5230,Z902,Z902⟩,⟨(R Z1790 u36 36),Z6029,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2743,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28677 ok28677)
