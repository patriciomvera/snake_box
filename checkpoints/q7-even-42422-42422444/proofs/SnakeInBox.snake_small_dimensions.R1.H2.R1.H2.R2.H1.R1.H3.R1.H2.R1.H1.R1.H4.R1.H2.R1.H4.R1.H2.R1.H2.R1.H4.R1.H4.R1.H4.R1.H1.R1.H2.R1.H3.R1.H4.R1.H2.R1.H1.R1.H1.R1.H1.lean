import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s39461 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 6272613645666841002010) (lf 90117)) (node (lf 86322065875085) (lf 136347898544139) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295802051) (lf 8265105214304626065460) (lf 14295802051) (lf 14295802051)) (node (lf 141302345441489) (lf 1130493676490096662) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10268778629) (lf 136348502523915) (lf 8781442903887011250214) (lf 10268778629)) (node (lf 810742502000967812) (lf 810733698323644444) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113263322349706) (lf 1035927978309894198) (lf 113263322349706) (lf 113263322349706)) (node (lf 925773) (lf 1130512369932877872) (lf 925773) (lf 925773))) (node (node (lf 11879587985) (lf 94567328989228) (lf 8781587038866296668234) (lf 11879587985)) (node (lf 3288703017) (lf 819749693805658152) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 8486529211176512684116) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 6051198665889813790732) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 1080976068271767563) (lf 1253401) (lf 1253401)) (node (lf 991285) (lf 1117018059967332392) (lf 991285) (lf 991285)) (node (lf 136903762043093) (lf 1080987064327864416) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 8781650055176219508748) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3440987) (lf 7969786158045244817434) (lf 1138823)) (node (lf 6375596059) (lf 1116976278524985368) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 8855446060660679245876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1035953273856082082) (lf 1130507970409906202) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 81000833945388945089052676) (lf 83571339624459) (lf 7674737340853250474026) (lf 81000833945388945089052676)) (node (lf 1035927981061849222) (lf 8412526031313100505116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936861435992506508) (lf 1026922976333479994) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 1130534361507938372) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 1080962874132037639) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 1008905279020367912) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1080981565830021206) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130777) (lf 7231799293808627335180) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214797321) (lf 1035945571099918422) (lf 2214797321) (lf 2214797321)) (node (lf 105015911276699) (lf 9150404810258172526636) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 136347898544234) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227943) (lf 8191210134026410508308) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 8781587012478017601562) (lf 1409392645)) (node (lf 123705863905425) (lf 837753100688637976) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564335815) (lf 1080962875072053300) (lf 14564335815) (lf 14564335815)) (node (lf 16040911015) (lf 1130522264463933472) (lf 16040911015) (lf 16040911015))) (node (node (lf 253963) (lf 85771236130844) (lf 8191327243009885143088) (lf 253963)) (node (lf 90068884532267570048622602) (lf 837755301054070812) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 1035930177333149754) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 5460866824533992112136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136283283) (lf 1008906378532012043) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 100064014286888) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1080981566769725526) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 6272613637970259607564) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 131948912263179) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823216705567) (lf 9150593961442522431532) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826911) (lf 1130522262853320712) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 7674566193072293806102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1105927) (lf 3408249) (lf 7969876233336327274528) (lf 1105927)) (node (lf 15235080355) (lf 1008889885857890328) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 8412670160794827784246) (lf 1663051) (lf 1663051)) (node (lf 16712081637) (lf 1130512369261789222) (lf 16712081637) (lf 16712081637))) (node (node (lf 2214731789) (lf 125351036780555) (lf 8781587035567761784900) (lf 2214731789)) (node (lf 792728653582860428) (lf 1008892086894460956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078771728) (lf 1080976068272013388) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023603) (lf 7969741112153366380552) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 102263910252602) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 1008923970718318632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061472918) (lf 136347495776346) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 7453277316283856453644) (lf 3195149) (lf 3195149))) (node (node (lf 102265051635850) (lf 1117018061242564708) (lf 102265051635850) (lf 102265051635850)) (node (lf 5570617411) (lf 8855274923874838855732) (lf 5570617411) (lf 5570617411)) (node (lf 123160269340878) (lf 1130525561656688652) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178821) (lf 7969849206241004863510) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3375445) (lf 7674566195271317061658) (lf 155659)) (node (lf 121506840682637) (lf 8412417942723020161048) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369609413) (lf 8855401024664405458996) (lf 15369609413) (lf 15369609413)) (node (lf 8302034753247350751392) (lf 1130507970141470742) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 106507) (lf 810731504870522904) (lf 8191246172719034187814) (lf 106507)) (node (lf 56628003282983) (lf 963856087935942684) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 9150666024534118629430) (lf 44535388921869) (lf 44535388921869)) (node (lf 630829) (lf 1130525564072607792) (lf 630829) (lf 630829))) (node (node (lf 1204243) (lf 819754097556504628) (lf 8781623070961850581072) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 94564040146984) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 1026937271729553492) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7010429357724455305228) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768329) (lf 1008922873824018516) (lf 18143619768329) (lf 18143619768329)) (node (lf 991273) (lf 126452293746728) (lf 991273) (lf 991273)) (node (lf 123709622509721) (lf 1117018059967381604) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 8191029990041315360788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3162463) (lf 8781505947684724785178) (lf 1204363)) (node (lf 1318945) (lf 9150359763266782461976) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 1026919678201331764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 1130517866014703642) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552868493) (lf 819740903416971292) (lf 7969930282029413957674) (lf 112711552868493)) (node (lf 3288670247) (lf 9150395794262824747036) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 1116994970223067194) (lf 1695823) (lf 1695823)) (node (lf 131957436235982) (lf 1130525565549002822) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 29139004497941) (lf 98965107228724) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 1116991671687872552) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 9150593984532266614870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 5903651734897633214476) (lf 2105595) (lf 2105595))) (node (node (lf 88520954929301) (lf 1080981565829988363) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372998078618) (lf 9150422824656682041388) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558297154224275530) (lf 1130485978969063432) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 7969930269934786052116) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3211631) (lf 7010510433512864399392) (lf 4630814725)) (node (lf 123156108116112) (lf 8855355973274968883224) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564253833) (lf 837769592289312822) (lf 14564253833) (lf 14564253833)) (node (lf 127008828350631) (lf 1130496975964553252) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385055) (lf 98965375057960) (lf 7969885257028256448574) (lf 385055)) (node (lf 102266125508746) (lf 954848890023739420) (lf 102266125508746) (lf 102266125508746)) (node (lf 14966972619) (lf 9150666026733141884986) (lf 14966972619) (lf 14966972619)) (node (lf 141303419117745) (lf 5903624711100845686792) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516071190661) (lf 100064887128118) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228309031) (lf 102261695397928) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 1080987063388209242) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 7969714092754625363980) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 9329164378) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564858) (lf 1080958476085968940) (lf 1564858) (lf 1564858)) (node (lf 69825498701911) (lf 1130484879725854732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359035) (lf 7010510428015306260502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3506553) (lf 7969885240535582031904) (lf 581639)) (node (lf 1351717) (lf 1008889886529028120) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 963870384271835190) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549855972) (lf 1130525563401519142) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 3288473609) (lf 126453166161960) (lf 7674755370644922777670) (lf 3288473609)) (node (lf 96768634421388) (lf 9150611967044938924060) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101206735) (lf 8265105231896812109908) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 8191147077034557440008) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 102263641948218) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107989974220062870) (lf 117656200593448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 136347898544218) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211535) (lf 7453376395475658784780) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1117019159478976523) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 8412634130898297126964) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 1130491477332590612) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 7453367393773962166294) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3539285) (lf 7010528444612839030810) (lf 548883)) (node (lf 990878240020267148) (lf 810731499300388888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543813) (lf 1026919677798596660) (lf 15369543813) (lf 15369543813)) (node (lf 9445746396616225063072) (lf 1130522263792844822) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1155211) (lf 918817891967762443) (lf 8781650069469870669862) (lf 1155211)) (node (lf 88859811120682653817520134) (lf 1116978477548240924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082885) (lf 918836585679126586) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 1130514569895690302) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570224147) (lf 98962086723595) (lf 5570224147) (lf 5570224147)) (node (lf 131953275011216) (lf 1080958476085461032) (lf 131953275011216) (lf 131953275011216)) (node (lf 963886882651390098) (lf 1117009263874359380) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16712130743) (lf 7674512144379207122956) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346057) (lf 1080980466318344203) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 1117024657037197352) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1117018060370149476) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 7674566191972782178324) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7453376403172240179226) (lf 1597587)) (node (lf 53328528777233) (lf 8855247886883911794712) (lf 53328528777233) (lf 53328528777233)) (node (lf 15503843527) (lf 1035926877456089140) (lf 15503843527) (lf 15503843527)) (node (lf 65428391780423) (lf 1130493677161185312) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 6346382602072256233604) (lf 85771235835932) (lf 7969876242132420296752) (lf 6346382602072256233604)) (node (lf 26940786647049) (lf 8855256896282189807644) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 1008908579568877626) (lf 7449747535) (lf 7449747535)) (node (lf 131957436235982) (lf 1130525565817438282) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46732801122309) (lf 837769595577647158) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824083) (lf 954863182198259752) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 9150611998930776129622) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 7010456379322219577356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307817394327) (lf 123151745499147) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 1130494775062216712) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 7010456384819777716246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 7305703374689027883040) (lf 13221568645)) (node (lf 2885984291) (lf 8412670144302153367576) (lf 2885984291) (lf 2885984291)) (node (lf 14027366537) (lf 9150422830154240180278) (lf 14027366537) (lf 14027366537)) (node (lf 135805189808295) (lf 1130514568150859812) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187979) (lf 102258474024971) (lf 8781623061066245931070) (lf 1187979)) (node (lf 26941055131685) (lf 963856090620674076) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 963882476483821644) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 5903633718300100444168) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136348821) (lf 1116992772475125814) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 1080976068271767592) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1080989262411497562) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 7010528436916257636364) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 1080987063388209163) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 6863008549512073887796) (lf 516129) (lf 516129)) (node (lf 105784551419033653416149022) (lf 1130493675819008012) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 6494019608349008805910) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3359103) (lf 8781587015776552484896) (lf 1630343)) (node (lf 88255274378863047984037892) (lf 1026904285038542872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385855918090) (lf 1116992771199811638) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1130511270018580522) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 136347495235595) (lf 7969930297422576746566) (lf 5436219409)) (node (lf 7449485359) (lf 1035913684658733084) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 1008922871206723668) (lf 132506252353741) (lf 132506252353741)) (node (lf 2040053) (lf 8191246156226359771144) (lf 2040053) (lf 2040053))) (node (node (lf 118207768879251) (lf 1116994971498381370) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691421721) (lf 8456454184) (lf 3691421721) (lf 3691421721)) (node (lf 66526426882073) (lf 1026943868799320160) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326223) (lf 7674755338759085572108) (lf 3326223) (lf 3326223))) (node (node (lf 10477894764999764770828) (lf 131950724382826) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161633475) (lf 918833288486420532) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 1130507970007253012) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 7969885235038023893014) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8191120065332397817882) (lf 1138821)) (node (lf 4228128799) (lf 963853888912687128) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 98964502954036) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 1130493676758532122) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155085) (lf 1008889885857349643) (lf 7969849217236121141290) (lf 1155085)) (node (lf 100066766635142) (lf 7527082315773431414812) (lf 100066766635142) (lf 100066766635142)) (node (lf 112713566560397) (lf 9150539925943575281722) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 1130534361105285182) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 1026919677798285323) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 918833285130780712) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 1117009264277127252) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1117028512710705334) (lf 5682272791614206427148) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48930482233365) (lf 117656804606038) (lf 48930482233365) (lf 48930482233365)) (node (lf 1414164371814629402) (lf 8412526040109193527340) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564368537) (lf 1080990362862747750) (lf 14564368537) (lf 14564368537)) (node (lf 3178789) (lf 8781397857995132813332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3424615) (lf 7674755346455666966554) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 819738702179123224) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027382981) (lf 1080962874132480052) (lf 14027382981) (lf 14027382981)) (node (lf 16040911075) (lf 1130507970812559392) (lf 16040911075) (lf 16040911075))) (node (node (lf 139275) (lf 1080949679992307723) (lf 8781541988576371720240) (lf 139275)) (node (lf 58827831877675) (lf 837755298638151708) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1026922978078392378) (lf 6375989319) (lf 6375989319)) (node (lf 7584210993) (lf 1130534362313244752) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516071190675) (lf 963870384875814966) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387137825643986964) (lf 1026920777309929512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 1035945570495938646) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018097) (lf 7674539165976971395084) (lf 17249018097) (lf 17249018097))) (node (node (lf 119307817394313) (lf 126453166162010) (lf 119307817394313) (lf 119307817394313)) (node (lf 8523341871) (lf 9150548925446248644652) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1130511267736879112) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 6272613643467817746454) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 8191210140623480274976) (lf 11074183301)) (node (lf 12013838499) (lf 963853889181499416) (lf 12013838499) (lf 12013838499)) (node (lf 1777873) (lf 8486421108292781178934) (lf 1777873) (lf 1777873)) (node (lf 1892581) (lf 1130496976098770982) (lf 1892581) (lf 1892581))) (node (node (lf 1695879) (lf 6040125451) (lf 8781541999571487998020) (lf 1695879)) (node (lf 97318390292645) (lf 85770363420700) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418129) (lf 1026932872340865100) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 7969687068957837836296) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309074) (lf 918836587893719098) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 116555346772008) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1080990361923141722) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 7969759128750899150860) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 1035953265466703883) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 819754095341912116) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 1130507969470382092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375425) (lf 7969786155846221561878) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9739988966106397196292) (lf 3473791) (lf 7969849213937586257956) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1116976278525526040) (lf 99517413499013) (lf 99517413499013)) (node (lf 927853687049044106) (lf 8855464076158700388406) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876645) (lf 1130522265135022122) (lf 876645) (lf 876645))) (node (node (lf 14026940557) (lf 819749693805658123) (lf 8781623065464292442182) (lf 14026940557)) (node (lf 4228243495) (lf 9150666010240467468316) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 8412724220483030745172) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 8781623031379431981064) (lf 2023543) (lf 2023543))) (node (node (lf 963853893275631750) (lf 112159514902604) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 991287) (lf 1117015860944044072) (lf 991287) (lf 991287)) (node (lf 66526963769369) (lf 1080987063388291168) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 7969930265536739541004) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305586188) (lf 9329164394) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042021381) (lf 954862084163272756) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345490649) (lf 1130525562193559572) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260747) (lf 8191291199919214952470) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 6493974574551758274586) (lf 155653)) (node (lf 121506572230805) (lf 702645107438092312) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369543875) (lf 8412679166894570913844) (lf 15369543875) (lf 15369543875)) (node (lf 123709622460577) (lf 1130494776001740822) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10268844169) (lf 702645114081869848) (lf 7969849215037097885734) (lf 10268844169)) (node (lf 1026915284114751620) (lf 819740897712603164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1080963973644107830) (lf 1679437) (lf 1679437)) (node (lf 925741) (lf 1130514568956166192) (lf 925741) (lf 925741))) (node (node (lf 14027071633) (lf 1080958477897957420) (lf 8191327257303536304202) (lf 14027071633)) (node (lf 62125695672361) (lf 837764092583575592) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107603027) (lf 1026937270387376212) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 6124985642184786214924) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768341) (lf 1117004866834595916) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557105689) (lf 125352782102568) (lf 3557105689) (lf 3557105689)) (node (lf 119311441764505) (lf 1117015861346893920) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244315) (lf 5903633724897170210836) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3473755) (lf 7453340374375221149722) (lf 1204359)) (node (lf 4228112407) (lf 83571339755544) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 9150593965840568942644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 1130511268944838682) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 85764591550475) (lf 7969885246033140170794) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 8486313007608072929308) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989769868) (lf 1035930175722438714) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 110621361578709332567638062) (lf 1130514570432561222) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 1080962874132037643) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 1026919677798285352) (lf 12550840499) (lf 12550840499)) (node (lf 9003002018649834406084) (lf 117656200626262) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249018073) (lf 7305586270103599759372) (lf 17249018073) (lf 17249018073))) (node (node (lf 48930482233353) (lf 1035945568885194763) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015911211163) (lf 7527109346167288709164) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 1117024657439916144) (lf 16711884953) (lf 16711884953)) (node (lf 3260711) (lf 8781505944386189901844) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 8191327230915257237530) (lf 2483134469)) (node (lf 88521156264080) (lf 837753102030815256) (lf 88521156264080) (lf 88521156264080)) (node (lf 1712327) (lf 1116991672091082804) (lf 1712327) (lf 1712327)) (node (lf 16577781927) (lf 1130525562998865952) (lf 16577781927) (lf 16577781927))) (node (node (lf 385035) (lf 94560953106443) (lf 8781623053369664536624) (lf 385035)) (node (lf 90068884532267569981440010) (lf 8265060165114212745244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1080966172667363386) (lf 14966989007) (lf 14966989007)) (node (lf 17248952529) (lf 5682227753418909384712) (lf 17248952529) (lf 17248952529))) (node (node (lf 86321931657349) (lf 1008906381418037302) (lf 86321931657349) (lf 86321931657349)) (node (lf 134152566636692) (lf 102260621656104) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881991) (lf 1026943867054456922) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195139) (lf 7231844329804901122060) (lf 3195139) (lf 3195139))) (node (node (lf 972865490711134344) (lf 131950724382810) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 96114251522628260181950494) (lf 1026915280154820652) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034775) (lf 1130525561388253192) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506485) (lf 7969714098252183502870) (lf 3506485) (lf 3506485)))) (node (node (node (lf 73735) (lf 3424633) (lf 8191237162221244547104) (lf 73735)) (node (lf 12013887651) (lf 83569997987864) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 954863183674900534) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974501) (lf 1130514568285077542) (lf 1974501) (lf 1974501))) (node (node (lf 3288473613) (lf 125353654517800) (lf 8191327254005001420868) (lf 3288473613)) (node (lf 96768634470564) (lf 8486529180390187106332) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027448525) (lf 1117004865827848268) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 8191102041038283653128) (lf 2056419) (lf 2056419))) (node (node (lf 30238650343447) (lf 1008908580441292858) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161190) (lf 1026938369496236072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 8456585306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 7453340366678639755276) (lf 3244301) (lf 3244301))) (node (node (lf 837755303000948874) (lf 125352782102539) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 13356277955) (lf 7822338320538517733428) (lf 13356277955) (lf 13356277955)) (node (lf 14967029966) (lf 1130534357749841932) (lf 14967029966) (lf 14967029966)) (node (lf 3195205) (lf 8191210135125922136086) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 8191075029336124031002) (lf 286731)) (node (lf 720662262378037388) (lf 702645111867277336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758931077) (lf 9150548929844295155764) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191840) (lf 1130512368188047382) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 221195) (lf 819738704125280280) (lf 7969930279830390702118) (lf 221195)) (node (lf 56628540153895) (lf 1008892084880736284) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 1116992771602710582) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 837768496066019380) (lf 8781650092559614853200) (lf 1543675923)) (node (lf 132503030833297) (lf 1008900880973791272) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 8855473099850629562452) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7231790286609372577804) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797335) (lf 1008922871206674443) (lf 2214797335) (lf 2214797335)) (node (lf 991257) (lf 131948912394280) (lf 991257) (lf 991257)) (node (lf 16711885015) (lf 125352782151780) (lf 16711885015) (lf 16711885015)) (node (lf 3391773) (lf 8781325800401094754324) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3277151) (lf 7305793443383040573466) (lf 1335435)) (node (lf 53328528793629) (lf 7527082313574408159256) (lf 53328528793629) (lf 53328528793629)) (node (lf 14430036163) (lf 8855464075059188760628) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 1130522264061280282) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 837755301926486044) (lf 7453340386469849055280) (lf 112710479093893)) (node (lf 26940786663433) (lf 810733703289798684) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 102263037837370) (lf 5436465227) (lf 5436465227)) (node (lf 16108085478) (lf 1130534361642156102) (lf 16108085478) (lf 16108085478))) (node (node (lf 46731190542357) (lf 98964502642699) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 98964502642728) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 1008923972731666518) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056413) (lf 6125012663782550487052) (lf 2056413) (lf 2056413))) (node (node (lf 84122774184073) (lf 1117010364392734806) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998013082) (lf 8412634126500250615852) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558297154224275482) (lf 1130488177992351752) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 8191291198819703324692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 7969741125347505913888) (lf 9463472261)) (node (lf 123156108083344) (lf 9150503878454858579992) (lf 123156108083344) (lf 123156108083344)) (node (lf 1630345) (lf 8264979114614571089974) (lf 1630345) (lf 1630345)) (node (lf 135805726941383) (lf 1130500274499485732) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 100064618266664) (lf 8781541996272953114686) (lf 647199)) (node (lf 837764100167843978) (lf 8855392004271011168284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 1080966173606936634) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731607728) (lf 7010429355525432049672) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117108257235077) (lf 1080963975187660854) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309015) (lf 1080966172666970152) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 123153758814298) (lf 122609976631495) (lf 122609976631495)) (node (lf 3318163) (lf 8781370831999322030092) (lf 3318163) (lf 3318163))) (node (node (lf 50029859676187) (lf 1026943867054456843) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564854) (lf 1116987273641803820) (lf 1564854) (lf 1564854)) (node (lf 53332690001951) (lf 1130485979237498892) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391803) (lf 7969741119849947774998) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3187075) (lf 7674755349754201849888) (lf 1122439)) (node (lf 55528357437477) (lf 8855446045267516456984) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 1026920777310224438) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960523) (lf 1130534359494672422) (lf 7449960523) (lf 7449960523))) (node (node (lf 5435957257) (lf 9329000488) (lf 7969903275824812474438) (lf 5435957257)) (node (lf 3288719403) (lf 1026906485403975708) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 963886875604074580) (lf 15101206733) (lf 15101206733)) (node (lf 1859763) (lf 8781442887394336833544) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 102261695397899) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 125351037190184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 1026943867457142880) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244303) (lf 7674737324360576057356) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 126452897923174) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 8486421107193269551156) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 1130494775867523092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 7305676349792728727578) (lf 548899)) (node (lf 990879889489035404) (lf 819738698689347608) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377247941) (lf 98963160776756) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 1130525562327777302) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 954846692946640920) (lf 7305703380186586021930) (lf 1269899)) (node (lf 88859811120685952419553286) (lf 85770363011100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301387) (lf 918836587021303866) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574767) (lf 1130517868430622782) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 1008905281637974068) (lf 10134659219) (lf 10134659219)) (node (lf 131953275011216) (lf 1116987273641295912) (lf 131953275011216) (lf 131953275011216)) (node (lf 1744981) (lf 116556689129556) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 7969660049559096819724) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893719) (lf 1117009264881107028) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 131949851967528) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930389) (lf 1080990361923174502) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 7969714097152671875092) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3440993) (lf 7674737332057157451802) (lf 1597603)) (node (lf 6509830173) (lf 9150395792063801491480) (lf 6509830173) (lf 6509830173)) (node (lf 15503909063) (lf 8855473082258443518004) (lf 15503909063) (lf 15503909063)) (node (lf 61029808136231) (lf 1130494776672829472) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 7674737344151785357360) (lf 7526974222789667537028)) (node (lf 2751766537) (lf 9150404801462079504412) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 1026922976736215098) (lf 5302214727) (lf 5302214727)) (node (lf 16040902862) (lf 1130534361910591562) (lf 16040902862) (lf 16040902862))) (node (node (lf 83417800140907063963435012) (lf 918834388870463542) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 963870381587218472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 1026938371241181270) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640414) (lf 7231817308207136849932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119307280507017) (lf 123154631229530) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341815) (lf 8486457131592242069548) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 1130496974085505032) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 7674539171474529533974) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 7969786161343779700768) (lf 10000375941)) (node (lf 2886000675) (lf 954846691000483864) (lf 2886000675) (lf 2886000675)) (node (lf 1777861) (lf 837769594705231926) (lf 1777861) (lf 1777861)) (node (lf 9076870067985174806694) (lf 1130517866685792292) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187975) (lf 112159246352424) (lf 8781650082664010203198) (lf 1187975)) (node (lf 26941055131661) (lf 1008892084881145884) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1008918473160212556) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 7010438362724686807048) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 100064618856502) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 963886874261880872) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976533143) (lf 1117018059967332442) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 7305676342096147333132) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 1117015861950873696) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228259873) (lf 819754094268170292) (lf 4228259873) (lf 4228259873)) (node (lf 105785658228184424664121374) (lf 1130494775330652172) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 7010555464011580047382) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3383707) (lf 8191327234213792120864) (lf 1122313)) (node (lf 99517413499043) (lf 8855464059666025971736) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 100064014581814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 1130512369530224682) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9731940489) (lf 136348770959400) (lf 8191291226307494019142) (lf 9731940489)) (node (lf 3154468903) (lf 1080949679992946716) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1026937269984641108) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007269) (lf 7969930263337716285448) (lf 2007269) (lf 2007269))) (node (node (lf 118209782161559) (lf 102263642112058) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120623157) (lf 1026943867054456872) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 1035951066711900256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 7969903243938975268876) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635348) (lf 136347495776267) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15235375299) (lf 7896161325630509187124) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401054597152) (lf 1130512368053829652) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162443) (lf 7674755344256643710998) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8781415875692177211418) (lf 1204357)) (node (lf 6375612447) (lf 1008889885857480728) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 8412724202890844700724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603))) (node (node (lf 24740152582149) (lf 83569997447179) (lf 8191210146121038413866) (lf 24740152582149)) (node (lf 126455045701766) (lf 7896017197248293535772) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793849485) (lf 963872580879171642) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438324271) (lf 1130512371275055172) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10403111059) (lf 98963160465415) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 954862082686615592) (lf 3959857203) (lf 3959857203)) (node (lf 1531270608053633044) (lf 1026938369496268886) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039929) (lf 5903633720499123699724) (lf 2039929) (lf 2039929))) (node (node (lf 1677893641) (lf 1008923973335646294) (lf 1677893641) (lf 1677893641)) (node (lf 1414164371814563866) (lf 810742498040643628) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 136903762026649) (lf 1117019159881777254) (lf 136903762026649) (lf 136903762026649)) (node (lf 3309861) (lf 7010528441314304147476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 7969903251635556663322) (lf 1409359877)) (node (lf 88521223381137) (lf 9150404799263056248856) (lf 88521223381137) (lf 88521223381137)) (node (lf 14564253893) (lf 1116991671688314932) (lf 14564253893) (lf 14564253893)) (node (lf 15504007335) (lf 1130512368859136032) (lf 15504007335) (lf 15504007335))) (node (node (lf 253969) (lf 1080949681804935196) (lf 7969903263730184568880) (lf 253969)) (node (lf 58827831894059) (lf 8412553052910864777244) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1035930175990972474) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 1130525566756962392) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235091) (lf 100061598367755) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 100062672109608) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1080981565830152278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 7969687071156861091852) (lf 17249018081) (lf 17249018081))) (node (node (lf 720660063086346376) (lf 7114276871) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8523341855) (lf 963864886713696300) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 6493974572352735019030) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 8781505950983259668512) (lf 13221666949)) (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 1712265) (lf 918834386655871030) (lf 1712265) (lf 1712265)) (node (lf 16712081639) (lf 1130500274633703462) (lf 16712081639) (lf 16712081639))) (node (node (lf 113259362467974) (lf 123154362794024) (lf 7969903274725300846660) (lf 113259362467974)) (node (lf 97318390292621) (lf 8412724189696705167388) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 8855464088253328293964) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056439) (lf 7010483398720960593928) (lf 2056439) (lf 2056439))) (node (node (lf 7822230218758660702340) (lf 963872580610506763) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 1080980466318344232) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 1117019159478976602) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 8191120057635816423436) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 125351439925259) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 9150404814656219037748) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 1130512367516958732) (lf 123160269340878) (lf 123160269340878)) (node (lf 3408193) (lf 8781442895090918227990) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 7010555472807673069606) (lf 9740061023700435124228)) (node (lf 125906229502117) (lf 83571340296216) (lf 125906229502117) (lf 125906229502117)) (node (lf 927853687049044106) (lf 9150611981338590085174) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876621) (lf 1130525563669954602) (lf 876621) (lf 876621))) (node (node (lf 10805715081) (lf 837764092583575563) (lf 8781650087062056714310) (lf 10805715081)) (node (lf 7449468967) (lf 1080949680932519964) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 1008922871877861460) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523817079) (lf 5534689831825006821388) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026202252887867526) (lf 1008918473160097803) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120623145) (lf 123153758814248) (lf 8120623145) (lf 8120623145)) (node (lf 12691792317210438565912) (lf 1117015860944126048) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277079) (lf 8781587004781436207116) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 1117024658043895920) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868503918561476612) (lf 8855392017465150701620) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025179297) (lf 1130534358286712852) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293515) (lf 8781587010278994346006) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 7010483408616565243930) (lf 286725)) (node (lf 121506572230797) (lf 6641530511643681980440) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311491) (lf 8486466143189543338036) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345375905) (lf 1130496975025029142) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 684626317392527492) (lf 83571943735320) (lf 8191210143922015158310) (lf 684626317392527492)) (node (lf 1026919682161262724) (lf 837755296490520604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921925) (lf 1116992771199942710) (lf 44535388921925) (lf 44535388921925)) (node (lf 827469) (lf 1130517867491098672) (lf 827469) (lf 827469))) (node (node (lf 14027202705) (lf 94566456066059) (lf 8781623067663315697738) (lf 14027202705)) (node (lf 7583703085) (lf 918828887084204072) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 8855464092651374805076) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 6272559594774731063308) (lf 8523800631) (lf 8523800631))) (node (node (lf 13745439023113) (lf 112158642372619) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120606761) (lf 126450951569448) (lf 8120606761) (lf 8120606761)) (node (lf 15101272279) (lf 8855473108646722584676) (lf 15101272279) (lf 15101272279)) (node (lf 3277083) (lf 7010438369321756573716) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3490139) (lf 7969849208440028119066) (lf 1335431)) (node (lf 6375596055) (lf 8412490000317058220056) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504384708614) (lf 1008905281033994292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1130512368456482842) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098442) (lf 810733703893778460) (lf 8781541985277836836906) (lf 81000834017453136398098442)) (node (lf 2751782949) (lf 810733701947621404) (lf 2751782949) (lf 2751782949)) (node (lf 990904631520952460) (lf 102261695660090) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 110621361578709332299202606) (lf 1130517868967493702) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 1116991672695062580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 98963160465448) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834406036) (lf 8412724221582542372950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284696) (lf 7453160222693544607756) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5972959257) (lf 117654858416139) (lf 5972959257) (lf 5972959257)) (node (lf 102816351084699) (lf 837764094731173932) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187843240088) (lf 1130480481410842632) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 8781623041275036631066) (lf 4630618117)) (node (lf 1008894837687255184) (lf 7822338305145354944536) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027382921) (lf 7527109351664846848054) (lf 14027382921) (lf 14027382921)) (node (lf 15503777959) (lf 1130534359092019232) (lf 15503777959) (lf 15503777959))) (node (node (lf 647179) (lf 98965106622504) (lf 7969876249829001691198) (lf 647179)) (node (lf 102815948431523) (lf 8486421093999130017820) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 1116994970223198266) (lf 16040730831) (lf 16040730831)) (node (lf 17248952497) (lf 7969624018563054534664) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516339658901) (lf 1026920777309929483) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 1008908577555300392) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1035951066443415642) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 7453205258689818394636) (lf 3227907) (lf 3227907))) (node (node (lf 972865490711117960) (lf 9060728922) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819316918) (lf 8855464070661142249516) (lf 12819316918) (lf 12819316918)) (node (lf 69825498701915) (lf 1130534357481406472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178809) (lf 8191075027137100775446) (lf 3178809) (lf 3178809)))) (node (node (node (lf 188423) (lf 3449251) (lf 8781532972581023940640) (lf 188423)) (node (lf 15235113123) (lf 83571340165144) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 963870381855916086) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040037) (lf 1130517866820010022) (lf 2040037) (lf 2040037))) (node (node (lf 5435957261) (lf 126452897726504) (lf 8781623064364780814404) (lf 5435957261)) (node (lf 96768634470540) (lf 1026906484061798428) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709085573325) (lf 9150666036628746534988) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 7305703361494888349704) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 1035930177937129530) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161174) (lf 1035945568885194792) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 1117024657037197402) (lf 1777753) (lf 1777753)) (node (lf 3326221) (lf 7969849200743446724620) (lf 3326221) (lf 3326221))) (node (node (lf 102264984453258) (lf 1080990361923141643) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 918833286070501428) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 3227973) (lf 8781505945485701529622) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3424597) (lf 8781370839695903424538) (lf 548875)) (node (lf 990879889489084564) (lf 8855139800492854706200) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369674949) (lf 963869284760207412) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005126304) (lf 1130514567211335702) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 352267) (lf 819738698689216523) (lf 8191327237512327004198) (lf 352267)) (node (lf 88858040197222780681601030) (lf 85769020833820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436448837) (lf 918836584605384762) (lf 5436448837) (lf 5436448837)) (node (lf 62129856929895) (lf 1130511271360757822) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 918833289090400308) (lf 8781650096957661364312) (lf 1812111379)) (node (lf 11879678096) (lf 1026915279751708712) (lf 11879678096) (lf 11879678096)) (node (lf 14430134467) (lf 9150621005030519259220) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 7305577262904345001996) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233367) (lf 1026937269984591883) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120508441) (lf 136347495776296) (lf 8120508441) (lf 8120508441)) (node (lf 14564384921) (lf 9150666049822886068324) (lf 14564384921) (lf 14564384921)) (node (lf 3440925) (lf 8781343814799604269076) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7674728324857902694426) (lf 1597579)) (node (lf 2214830105) (lf 8412526029114077249560) (lf 2214830105) (lf 2214830105)) (node (lf 15503777987) (lf 9150611980239078457396) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365607) (lf 1130525562596212762) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552835717) (lf 954848888546885643) (lf 7969849220534656024624) (lf 112711552835717)) (node (lf 2751782921) (lf 6863008536317934354460) (lf 2751782921) (lf 2751782921)) (node (lf 5436465223) (lf 1008908578226700346) (lf 5436465223) (lf 5436465223)) (node (lf 131957436235982) (lf 1130517869235929162) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46732801155093) (lf 837769590141796359) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 837769590141796392) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1026938369899003990) (lf 1761367) (lf 1761367)) (node (lf 2105565) (lf 6272586616372495335436) (lf 2105565) (lf 2105565))) (node (node (lf 119307280507029) (lf 117656804900950) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126002723126591642) (lf 918828889097732140) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224209946) (lf 1130491476527284232) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 8191327227616722354196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 8191102054232423186464) (lf 10000343173)) (node (lf 1335331) (lf 7896161310237346398232) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 8486340043499488362550) (lf 14564335813) (lf 14564335813)) (node (lf 135805726941351) (lf 1130507971080994852) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647215) (lf 100059182333963) (lf 7969903271426765963326) (lf 647215)) (node (lf 102266058326154) (lf 963856088204754972) (lf 102266058326154) (lf 102266058326154)) (node (lf 14966972615) (lf 1116994970625966138) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 7969660047360073564168) (lf 974931) (lf 974931))) (node (node (lf 117110136316053) (lf 1080963973643681803) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691307031) (lf 102263037575208) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631447) (lf 1035953265466703962) (lf 122609976631447) (lf 122609976631447)) (node (lf 3350935) (lf 7453232280287582666764) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 123152416636939) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819316918) (lf 9150666019036560490540) (lf 12819316918) (lf 12819316918)) (node (lf 69825364451415) (lf 1130488178260787212) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440955) (lf 8191102048734865047574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3219847) (lf 8781559994178788212768) (lf 1237127)) (node (lf 55528894308389) (lf 9150593950447406153752) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 1035927976699183158) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960491) (lf 1130500274902138922) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288604689) (lf 131950455947304) (lf 8191264204709729747014) (lf 3288604689)) (node (lf 3288719399) (lf 1035913683316555804) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 8855401042256591503444) (lf 16174948557) (lf 16174948557)) (node (lf 1728691) (lf 7969849198544423469064) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 102263910383674) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450613) (lf 7114276904) (lf 450613) (lf 450613)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260687) (lf 8191246158425383026700) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 126452293746699) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 918833287144243252) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1130496974890811412) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 7453376400973216923670) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 7674611231267590848538) (lf 77978150488493595035746308)) (node (lf 2214846491) (lf 918817891967893528) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 1080962874132348980) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 1130534358420930582) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 963853892201398296) (lf 7453340383171314171946) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 9150359765465805717532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8412670162993851039802) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 1130522266477199422) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 1008905279020367883) (lf 10403094675) (lf 10403094675)) (node (lf 16107577488) (lf 94566456066088) (lf 16107577488) (lf 16107577488)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8191020978444014092300) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 116557293273172) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 136347898544168) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 126452293779558) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244321) (lf 8191075026037589147668) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7969885237237047148570) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 810731504266543128) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044291) (lf 9150620987438333214772) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219142) (lf 1130496975696117792) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7527046280383705464964) (lf 85769020735499) (lf 7969885249331675054128) (lf 7527046280383705464964)) (node (lf 3288670217) (lf 819740902544556060) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 8855464078357723643962) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 1130522267685158992) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 954863185621057590) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 100061598367784) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 8855473100950141190230) (lf 52232641470535) (lf 52232641470535)) (node (lf 1720444884563640382) (lf 7305604284502109274124) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954912905) (lf 125351037190155) (lf 88520954912905) (lf 88520954912905)) (node (lf 8523341883) (lf 954857686116761644) (lf 8523341883) (lf 8523341883)) (node (lf 15101305037) (lf 1130500272620437512) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 8191048005539336503318) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 8781442900588476366880) (lf 11074117765)) (node (lf 11208532131) (lf 8855392002071987912728) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 7896125297933001785398) (lf 14564237449) (lf 14564237449)) (node (lf 16175128805) (lf 1130525563267301412) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695889) (lf 116557292929064) (lf 7674737355146901635140) (lf 1695889)) (node (lf 3288703013) (lf 1026906483659063324) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 112158642487372) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 7969669054559328321544) (lf 2056437) (lf 2056437))) (node (node (lf 6641530511650192507012) (lf 100064014286859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841239) (lf 1008922871206674472) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 125352782102618) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 7453250294686092181516) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 123154363039840) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 401441) (lf 8264961099116549947444) (lf 401441) (lf 401441)) (node (lf 105785658228184424395685918) (lf 1130496974353940492) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277119) (lf 7453277321781414592534) (lf 3277119) (lf 3277119)))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 8781623044573571514400) (lf 22541666230281)) (node (lf 125905692565667) (lf 9150611964845915668504) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1008906380545622070) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164155175485482) (lf 1130514568553513002) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715085) (lf 9060728872) (lf 8781587036667273412678) (lf 10805715085)) (node (lf 4228243499) (lf 1116978477548781596) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 116555346821204) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007253) (lf 8191291192222633558024) (lf 2007253) (lf 2007253))) (node (node (lf 118209782145171) (lf 102263037575179) (lf 118209782145171) (lf 118209782145171)) (node (lf 450601) (lf 1035951066443415592) (lf 450601) (lf 450601)) (node (lf 53332287332377) (lf 8855473106447699329120) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 8191264172823892541452) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 136348770959466) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8338874188302428700867) (lf 8265096207105371308084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212121) (lf 1130514567077117972) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195211) (lf 7969903249436533407766) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7305703371390492999706) (lf 1335429)) (node (lf 2080595991) (lf 1026904284635398168) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8486511179185817124916) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1130496975293464602) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 1116976279532273688) (lf 8781505956480817807402) (lf 42334217805837)) (node (lf 1035927981061849222) (lf 810733700873879580) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 963872583295090746) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 1130517868833275972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013723795) (lf 98965107064884) (lf 12013723795) (lf 12013723795)) (node (lf 3557187619) (lf 963869282075574312) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522401300) (lf 1035945568885227606) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307161176) (lf 6272568601973985820684) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 1008923970718318603) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414162721943142426) (lf 8855247897879028072492) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711950553) (lf 1117024657037197418) (lf 16711950553) (lf 16711950553)) (node (lf 3162407) (lf 8781442893991406600212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 7969930273233320935450) (lf 2483101701)) (node (lf 123705863938201) (lf 819738703521300504) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630405) (lf 98964503085108) (lf 1630405) (lf 1630405)) (node (lf 16577847527) (lf 1130514567882424352) (lf 16577847527) (lf 16577847527))) (node (node (lf 385041) (lf 1116978478555529244) (lf 7969930285327948841008) (lf 385041)) (node (lf 90067113590792198824411146) (lf 837755299711893532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 8855473085556978401338) (lf 7449862223) (lf 7449862223)) (node (lf 16175194321) (lf 1130534362850115672) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339626131) (lf 100064886997046) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751396) (lf 1080963973643681832) (lf 134152566751396) (lf 134152566751396)) (node (lf 103367511432038939215151126) (lf 1117010363385987158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952545) (lf 8191048000041778364428) (lf 17248952545) (lf 17248952545))) (node (node (lf 7969714099905612644488) (lf 7114276875) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705591) (lf 94565114265644) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832738461) (lf 1130514566271811592) (lf 14832738461) (lf 14832738461)) (node (lf 3309873) (lf 7010483406417541988374) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 7453367399271520305184) (lf 13221798021)) (node (lf 11476983971) (lf 9150548914451132366872) (lf 11476983971) (lf 11476983971)) (node (lf 1777801) (lf 918834387998048310) (lf 1777801) (lf 1777801)) (node (lf 1974503) (lf 1130507971215212582) (lf 1974503) (lf 1974503))) (node (node (lf 1187857) (lf 123151745089547) (lf 7969930296323065118788) (lf 1187857)) (node (lf 95119232770189) (lf 1008892085552283676) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 9150611993433217990732) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 7969714090555602108424) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 102263641817146) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 116556688949288) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 126452293746778) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 8781415867995595816972) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 1080989262411497483) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 8412553066105004310580) (lf 5033730115) (lf 5033730115)) (node (lf 15034212566) (lf 1130514566540247052) (lf 15034212566) (lf 15034212566)) (node (lf 3506497) (lf 7231979443291280621590) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 7969786164642314584102) (lf 9740061028098481635332)) (node (lf 125905692565637) (lf 9150666008041444212760) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532298) (lf 1026920779055136822) (lf 113263389532298) (lf 113263389532298)) (node (lf 876589) (lf 1130534359763107882) (lf 876589) (lf 876589))) (node (node (lf 11879456905) (lf 837764098019508268) (lf 7969930299621600002122) (lf 11879456905)) (node (lf 7449600047) (lf 1116978477951549468) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 8855446078252865290324) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870386017198214) (lf 1026932871938015243) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 434217) (lf 125351439925288) (lf 434217) (lf 434217)) (node (lf 123709622509781) (lf 123153758896224) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293463) (lf 8191327223218675843084) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 131949851967499) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940561512599404548) (lf 9150539922645040398388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025113761) (lf 1130488178931875862) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 8191327228716233981974) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 7305631313796454940698) (lf 548869)) (node (lf 88521223348365) (lf 8264843990133075312664) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295867589) (lf 963869283418030132) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 1130500273559961622) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1138699) (lf 83565568262155) (lf 8781505954281794551846) (lf 1138699)) (node (lf 1368103) (lf 954848888546983964) (lf 1368103) (lf 1368103)) (node (lf 5436448843) (lf 100064014712886) (lf 5436448843) (lf 5436448843)) (node (lf 827437) (lf 1130522265537675312) (lf 827437) (lf 827437))) (node (node (lf 7674638256168252833928) (lf 819754097288069172) (lf 8191327260602071187536) (lf 7674638256168252833928)) (node (lf 7583703081) (lf 963864884028997672) (lf 7583703081) (lf 7583703081)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 6493920523659648335884) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910037) (lf 963886877550231636) (lf 1677910037) (lf 1677910037)) (node (lf 335897) (lf 1080990361923141672) (lf 335897) (lf 335897)) (node (lf 136904298930391) (lf 1080989262411546724) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 7969669061156398088212) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3539291) (lf 8191210137324945391642) (lf 1597575)) (node (lf 6375858207) (lf 8855211858086892765208) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504854511622) (lf 8486529193584326639668) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369543845) (lf 1130514567479771162) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 819740897712504843) (lf 7969903260431649685546) (lf 95118293082253)) (node (lf 22542605918217) (lf 8855247889082935050268) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989720716) (lf 1080966172667232314) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 110621361574202983892762670) (lf 1130522267014070342) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 1116991672963498036) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 1080962874132037672) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 8855446079352376918102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056379) (lf 7674521151578461880332) (lf 2056379) (lf 2056379))) (node (node (lf 5972893705) (lf 1080981567373705302) (lf 5972893705) (lf 5972893705)) (node (lf 1126004372998078634) (lf 837764095804915756) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 1130484879457419272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 7674755343157132083220) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3162479) (lf 8191093047033168429088) (lf 2483200005)) (node (lf 123156108116120) (lf 8265060162915189489688) (lf 123156108116120) (lf 123156108116120)) (node (lf 1777863) (lf 7896044233139708969014) (lf 1777863) (lf 1777863)) (node (lf 131407143526599) (lf 1130494776941264932) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 98959536488459) (lf 8781532989073698357310) (lf 385031)) (node (lf 94569476931722) (lf 8412670146501176623132) (lf 94569476931722) (lf 94569476931722)) (node (lf 13893198023) (lf 102263037968442) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 5534689829625983565832) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525703317) (lf 1035927978913873974) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405351) (lf 1035930175722176552) (lf 3691405351) (lf 3691405351)) (node (lf 135804250415303) (lf 123152416637018) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 7674566187574735667212) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 8456454155) (lf 1269787) (lf 1269787)) (node (lf 12819316918) (lf 9150611975841031946284) (lf 12819316918) (lf 12819316918)) (node (lf 53332690001999) (lf 1103463281961631756) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277113) (lf 8781370837496880168982) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3473785) (lf 7674737335355692335136) (lf 319495)) (node (lf 8338730055520019054755) (lf 8412724187497681911832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 963870382929657910) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040049) (lf 1130522264866586662) (lf 2040049) (lf 2040049))) (node (node (lf 2214731785) (lf 126450682626059) (lf 8781650085962545086532) (lf 2214731785)) (node (lf 95119165653132) (lf 8855464061865049227292) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595533) (lf 963886874530332756) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056371) (lf 7969786148149640167432) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 102261695397895) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986125593821334) (lf 117654858416168) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 131949851967578) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162383) (lf 8781505939988143390732) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 1117019160485757030) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 8265060178308352278580) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1130488178797658132) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 7305793441184017317910) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 7969741122048971030554) (lf 286739)) (node (lf 990879889489084556) (lf 774702701744554008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295801989) (lf 1008905279020679220) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397715736690848) (lf 1130517865746268182) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 614411) (lf 837753102903230488) (lf 8781623047872106397734) (lf 614411)) (node (lf 88859811084653856798556166) (lf 1080949679992406044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 8486421110491804434490) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 1130512370872401982) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 963869285364187188) (lf 1812127763) (lf 1812127763)) (node (lf 16107577516) (lf 94565113888808) (lf 16107577516) (lf 16107577516)) (node (lf 14430134419) (lf 1080980466318524500) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 7453151215494289850380) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910025) (lf 116555346771979) (lf 1677910025) (lf 1677910025)) (node (lf 11511308763640348606488) (lf 8456585256) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 136903762043033) (lf 1080989263351119972) (lf 136903762043033) (lf 136903762043033)) (node (lf 3490077) (lf 7010483405318030360596) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3375457) (lf 8781532969282489057306) (lf 1335443)) (node (lf 53328528777241) (lf 810731502924365848) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430101703) (lf 1026919679543509044) (lf 14430101703) (lf 14430101703)) (node (lf 56631493189671) (lf 1130534358689366042) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552966797) (lf 85767946993675) (lf 8781505959779352690736) (lf 112711552966797)) (node (lf 3288670245) (lf 7527091322972686172188) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 9150593969139103825978) (lf 6376005711) (lf 6376005711)) (node (lf 16108085454) (lf 1130522267282505802) (lf 16108085454) (lf 16108085454))) (node (node (lf 46732801187861) (lf 837769590141796363) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 918834384642424872) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 8855464093750886432854) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754267570396) (lf 6493947545257412608012) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 88520954929289) (lf 117656200593419) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227823600260169882) (lf 8855355984270085161004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558295504352788506) (lf 1130493675550572552) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 8781650059574266019860) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 7010528447911373914144) (lf 11074084997)) (node (lf 2617548835) (lf 8265096191712208519192) (lf 2617548835) (lf 2617548835)) (node (lf 1712325) (lf 837769593363054646) (lf 1712325) (lf 1712325)) (node (lf 131407143297191) (lf 1130512369127571492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 100064886702120) (lf 8781560010671462629438) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 8265105201110486532124) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 9150539935839179931724) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8191020976244990836744) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 1116992772206690358) (lf 99516339626117) (lf 99516339626117)) (node (lf 7986405415) (lf 1026932871938015272) (lf 7986405415) (lf 7986405415)) (node (lf 118211661586583) (lf 125351439925338) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 8191102043237306908684) (lf 3449251) (lf 3449251))) (node (node (lf 50031738724379) (lf 123154631311456) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 1116987274044571692) (lf 516145) (lf 516145)) (node (lf 69825364451407) (lf 1130491476795719692) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473723) (lf 8781397859094644441110) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3416479) (lf 8191291205416773091360) (lf 1368199)) (node (lf 88253503491431971867082756) (lf 1008889887871205400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 100062672404534) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 1130507971483648042) (lf 7181262891) (lf 7181262891))) (node (node (lf 5436088337) (lf 136348502523944) (lf 8781560015069509140550) (lf 5436088337)) (node (lf 4228259887) (lf 8855473069064303984668) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 9150548947436481200212) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056518695862450) (lf 8781505937789120135176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 100615582834835) (lf 1080966172666970123) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421737) (lf 136347495645224) (lf 3691421737) (lf 3691421737)) (node (lf 53332287348761) (lf 9150612004428334268512) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 8781541968785162420236) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 131948912394251) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 8855355988668131672116) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315920) (lf 1130500273425743892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 7674737329858134196246) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 7969759136447480545306) (lf 1106053)) (node (lf 2214846487) (lf 954846689523728408) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 1116991671688183860) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1130491477735243802) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 1008889888475185176) (lf 7674701312056231444522) (lf 1663115)) (node (lf 127005875298467) (lf 6715425576528734748700) (lf 127005875298467) (lf 127005875298467)) (node (lf 121509793849541) (lf 954865382698156090) (lf 121509793849541) (lf 121509793849541)) (node (lf 61030076833839) (lf 1130525565012131902) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 1026919680147488820) (lf 12013707411) (lf 12013707411)) (node (lf 131953275011216) (lf 819754091852234792) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522516036) (lf 1080980467258097748) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 8781316788803793485836) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797333) (lf 116556688949259) (lf 2214797333) (lf 2214797333)) (node (lf 1414164371814629418) (lf 7822230229749414133804) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885013) (lf 9150666050922397696102) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 8191102047635353419796) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8781541976481743814682) (lf 1089541)) (node (lf 6509830161) (lf 6863008534118911098904) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 1035926878798266420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 1130500274231050272) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046286980976582794) (lf 85771235967004) (lf 8191246178216592326704) (lf 7527046286980976582794)) (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 9150611983537613340730) (lf 7449731147) (lf 7449731147)) (node (lf 7584211025) (lf 1130525566220091472) (lf 7584211025) (lf 7584211025))) (node (node (lf 86321931657363) (lf 954863185889493046) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557072917) (lf 1008906378532012072) (lf 3557072917) (lf 3557072917)) (node (lf 65427317907527) (lf 9150621006130030886998) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563509310) (lf 7453178237092054122508) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119307817394325) (lf 126452897726554) (lf 119307817394325) (lf 119307817394325)) (node (lf 8523341879) (lf 9150539918246993887276) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 1130507969201946632) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 8781343815899115896854) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 7969849211738563002400) (lf 13221601413)) (node (lf 11476967587) (lf 9150539907251877609496) (lf 11476967587) (lf 11476967587)) (node (lf 1613961) (lf 918834385582129206) (lf 1613961) (lf 1613961)) (node (lf 16711999717) (lf 1130534359360454692) (lf 16711999717) (lf 16711999717))) (node (node (lf 1695883) (lf 117656804573224) (lf 7969885260326791331908) (lf 1695883)) (node (lf 11068262641749675245580) (lf 85769021243420) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 62128917192781) (lf 1008918473831350348) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 8191029983444245594120) (lf 2007251) (lf 2007251))) (node (node (lf 7822122132367603810436) (lf 100064887291958) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 1026937269984591912) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 126450951569498) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 7674611223571009454092) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 123153758814219) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926021586976) (lf 8412535051706494795828) (lf 175926021586976) (lf 175926021586976)) (node (lf 105785658223678075989245982) (lf 1130500272888872972) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 7674638250666331865110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 8781650066171335786528) (lf 79790579942186610048679940)) (node (lf 125906229436579) (lf 1080947480969691160) (lf 125906229436579) (lf 125906229436579)) (node (lf 113263389532354) (lf 1026920777712959542) (lf 113263389532354) (lf 113263389532354)) (node (lf 925803) (lf 1130517867088445482) (lf 925803) (lf 925803))) (node (node (lf 11879456909) (lf 8456044555) (lf 8191327255104513048646) (lf 11879456909)) (node (lf 7449468971) (lf 85770363551772) (lf 7449468971) (lf 7449468971)) (node (lf 16175079633) (lf 1080980466318393428) (lf 16175079633) (lf 16175079633)) (node (lf 2007221) (lf 8191327221019652587528) (lf 2007221) (lf 2007221))) (node (node (lf 819738705199775878) (lf 102263910547514) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 450585) (lf 123152416636968) (lf 450585) (lf 450585)) (node (lf 66526426865689) (lf 9150621011627589025888) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 8781559983183671934988) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 8456585227) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 8412670159695316156468) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1130517865612050452) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 7969930271034297679894) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 7674638252865355120666) (lf 1597573)) (node (lf 4228112411) (lf 1080947480969150488) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 1008905279691817012) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007331) (lf 1130500273828397082) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 83571944439832) (lf 7305793452179133595690) (lf 80999653353768227677749252)) (node (lf 126456052375686) (lf 8264952078723155656732) (lf 126456052375686) (lf 126456052375686)) (node (lf 990906280989769924) (lf 1008908577555562554) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438291503) (lf 1130525565414785092) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 98963160465419) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 98962086723624) (lf 3959873587) (lf 3959873587)) (node (lf 119311307415701) (lf 117654858448982) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018103) (lf 6493929530858903093260) (lf 17249018103) (lf 17249018103))) (node (node (lf 5972893717) (lf 1026938371845161046) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276715) (lf 9150395803058917769260) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272217) (lf 131949851967594) (lf 15101272217) (lf 15101272217)) (node (lf 3211559) (lf 7969849205141493235732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 8191291202118238208026) (lf 4630585349)) (node (lf 123705863938193) (lf 837753099614896152) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277897) (lf 9150666023434607001652) (lf 13356277897) (lf 13356277897)) (node (lf 16040911047) (lf 1130517866417356832) (lf 16040911047) (lf 16040911047))) (node (node (lf 647185) (lf 85770362912779) (lf 8781587024572645507120) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8855274910680699322396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 9150620990736868098106) (lf 14027448523) (lf 14027448523)) (node (lf 16175194289) (lf 1130534363252768862) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525670547) (lf 1008906381149601846) (lf 117108525670547) (lf 117108525670547)) (node (lf 134152566751380) (lf 1116992771199516712) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748167) (lf 9150666042126304673878) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303889133792) (lf 8781343810401557757964) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 972865490711134356) (lf 9329000538) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823216705583) (lf 1116987273641672748) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008927826794610844) (lf 1130517864806744072) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375413) (lf 7305631311597431685142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7231862348606289805445) (lf 3375481) (lf 7674728328156437577760) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 963853891597418520) (lf 12013854883) (lf 12013854883)) (node (lf 972891882010476680) (lf 8265096208204882935862) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2040039) (lf 1130511269750145062) (lf 2040039) (lf 2040039))) (node (node (lf 1140957193) (lf 125353386082344) (lf 8191291225207982391364) (lf 1140957193)) (node (lf 97318390243469) (lf 8855446047466539712540) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 1035940072937799756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 7969732104954111623176) (lf 2023635) (lf 2023635))) (node (node (lf 7822230220957885309060) (lf 102260621656075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135801968320663) (lf 117653784674344) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 131948912394330) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 7305703363693911605260) (lf 3178765) (lf 3178765))) (node (node (lf 85772310036618) (lf 1117018060974129252) (lf 85772310036618) (lf 85772310036618)) (node (lf 5033746499) (lf 837768493851426868) (lf 5033746499) (lf 5033746499)) (node (lf 15034212558) (lf 1130517865075179532) (lf 15034212558) (lf 15034212558)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061028098951421958) (lf 102263909990407) (lf 8191147093527231856678) (lf 9740061028098951421958)) (node (lf 125906229436549) (lf 774704900767809564) (lf 125906229436549) (lf 125906229436549)) (node (lf 112163810721930) (lf 1035927976967716918) (lf 112163810721930) (lf 112163810721930)) (node (lf 925797) (lf 1130507971886301232) (lf 925797) (lf 925797))) (node (node (lf 14026940553) (lf 1008900880973791243) (lf 8191291228506517274698) (lf 14026940553)) (node (lf 1450033) (lf 810742494416699432) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 5903624713299868942348) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 112157300195339) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 434201) (lf 1080989262411497512) (lf 434201) (lf 434201)) (node (lf 14564384981) (lf 9150666047623862812768) (lf 14564384981) (lf 14564384981)) (node (lf 3326231) (lf 8781623033578455236620) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682651) (lf 136348502573176) (lf 121506840682651) (lf 121506840682651)) (node (lf 13758931139) (lf 963869282344288308) (lf 13758931139) (lf 13758931139)) (node (lf 123709890896033) (lf 1130491477466808342) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178833) (lf 8781650060673777647638) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p39461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49f46fe82151bfd1a7690380670eda1e8c067869d0529476e06791db0f554a9643587a8a54703cc04252a19cea457c73951f384a647ca94fc2530c660a5294ec06723760a4c3198e72a53721743d052999c0a37b46d99297830a059294ac0e901c63692949c85d0ead49ee03382ab24f54a463388e62a51f12dc25d8e6322be3982946c065019e483c0b6528b8a5a14e42f18e68a51303c4067528790e61f22942c1030c06092a941c3e5094d4a061a68c7ea4ff025c8af847d1bb61254752527d842e087470b527b807601da93cce630c663a8a93bc86d0ec149d63938d6719960ae40e891b7a36e0c22939ce1b1c4e18cc8af8e24a4e31d9c3d480cf03a20b0a937cea524c23ada936cddb24c23782935c6910d1a358a934c0f924cf0154058526590da1eaa906d20d0f41498e0339238a4c31334913525f8d1e357292ec21503d6033c050925b8ece21ac3af525980ae02d292bc091009602c292ac72719821a3c65d52538e4e356465e81cf15dd4946395804b009a08423a0c039240201ec147875300261d043f38422a38b12fc8e2524f896e12ec751474ba49e48e43d292010e9636f43f79236a49f1c9c70d8e630ce20f7c65d8d57084607443a6c7f1019e1d343b852018f3a1e943a0874b0ea61fbc90047478e8e49363b580cea3fb47f4178872723fe38747398e771b6612ec35d8d59197a0744925c0cf0ece1dac3a087470ea61fac900d20100f549261ed9247819e4916211876b248721743f5524185ba0b2291fc7a5105a1fba91ec06700d239826c9c08d05e21c9c91e84b10d76364c6ac8cbd05720c243dc87410ece1e74067923903a2386a91ece651d4a48e425d87a50e961fbc211842707be14b475684c90bc548ee12682cca473094c147523787be108a91ac4c3244a019c8e28e830bc6489c2968e810c6648ce1ef8428a463110c74051c5812247128ccc727233148be1ef8539085148b601782cca457019c393828d237609341668e6ca45347bc71b52278aa6178a912c4b70976488e741915f1d0146e604991b8a443063c8fc521fa2be3aa290ec77902c9486e0879208a433019407482b5031e033c3b3876b0e821d1c3a98779242f01dc0018164a42b025c25f80daa427483c0675209a412033a908c85d0ef1483e3bc920d90ba1daa905c3d51c2d48263b69207a2b205923dec74b0f79481615a8daaa40708741108e12a403001c21151ff8116023470e51fd81e203a46df51b18122081c8d851fb90d61dd28fcc07723ef033c8dad1b50ea51e164268784a3eb15640bc51f385da019c39380cf0ed61d1c1e387a1068a0a328e5d1cb0f3947c610e8164a3df07f48eb51ed835e02128f5c86b0f3947a60358084a3cf21b43c051e3812a478a8f2c2e923c7095c166513d8906457c24c84951d563a8475c8069095a0f6c8ef8ebf0992177c2f185e50a5a44f28f0c86b0fcd477e25680690442033c3b3876b0e821d1c3ff87eb09b6170c21051dd819e1e048edc86d0ed147661a283cca3af1c9c8eac09303c146ce8d981eb0122378a8cbc6e70db601b40378367232d474e0898176a3a31dec42687a2a39f059403b91cd8eea472e4358752a33346641e351c9812a0b228e3c0ef1d71471624a847ca2a7025c8a951c38e961e928e0c875107b21bc41e51bf8f4a033c3a5876ea3731c9c8dc51bd812646e28ddc253051946e608d81e4a36f033c3dc91b590d61d9a8d9c1e703d207ac6fd8de32363014c05851af897212d48d6ceab22be3aca8d5c06f2353095414c51a780de095414d51a58df61cd488fd11f0e39468e33b8bcca34303ec042519f8e4e467604981e4a33713342f151998dce1b6c1b351978e4e0f1a8cac7270791464e37a84070b72148a8c8c6f50b021c928c7c25f04c21bba8c6c3990d9e16aa8c5c17306cd462637d8736a30f05148c2c6f723091d3e419874f10c61c728c2c321067d460e225855e8fb3096c01a47518ea21f628c0c5f10a0220cc8bfc80d0a3145f602a8282a2f71c1439b5179828a45de3788323067d45d637a85070b0616ec0a38524a2e71bc4392485990b21b423c6c78d101b2194406481d903a21cc3c45171904a20dc3e8516f901245b6439881ca2d72074439885ea2d30404186481390e6204a3e0c8650f81096612c82570759459e1d69165812a095c16351638aa6152c092516180d603f4042447987d611e28afc097098e0fac24043ad8e4e0eb28aec0d50489456e3f69159909a1dea8abc3230679455606b80d90069096e12c825b0ddd454e2648480a2a31c3c2ee514f81f606bc121514d89a2036a8a5c1190a213e967d68f890a663e928a4c4ab09bd451e01883e707d2057419d86ee905321ac41451458226055a8a1c5b5094d45060698248a27f1c9c663513d8842136c89dc7e7227321ac3ff4561827209cc01a4479812e131c23c455b8ac21b7c2ad46058e521cac30845ff8c0a17fc39751379b7a169c6e151358872156a897c09707ca44ba899c5fd2263130c2ef512f892212fc23c512d84fe09dc01a512b8dca1b5c894c5bd0e5d449e37286d7224b16d439751238c9e4442890c4e909f2036a88fc85f223b21cc438511b8246077a88cd11919fa15a469351198ada15cc67651178a12142c01a511584f62c9a889c31f07660e5a888c25d0541443e2e185050b512cf61bc83891679) (ReplayFast.packedGroup 6 0x9349d2d32705794e8e00e829aa743067c95a8e2ea73f37746f185a7273b19c4239539b8e62169c56c533d85ea4cf29ccc76b10ba1fac1ec803300c64cd42115397890239d2982c5eb26094e569498802a7270b04344846ea7230bd41ca80110026076c23582c2a71f0f4471b538d821e0d2c0b2538b8a721cc464e524b80c6492a9c4d15f1d614e1e29c928ca43b217490e524fa49e3aac2598eb2a70b018c01e82b100ee1d5c42e87bb06120f4c1688e6ea7071d9c0675381a38a3a429bfc06300fd4df69a382ef1cdd4dee8db83d31cde0b4472653798c7e3a029bbc395193d4dd68af8e8ea6e74dcc17d82fd1cb94dce73582f91d31487e90f8eb0a6e30f4c71a536f8b4e4cba9b6c0cf26d71d9c435875300f54da673c84411ced4d9e7378e750e62169c6ae4e5f8116397c6e9803f03d602829b0c67126c14d963388ca4a6c7111c2ae51bfa37e0a3a9b0c2bf0d1211c29afc18f239d4cb625b84bb26594d763388e6e90af21bc42b86d0a6b7063c9534b2d876a2cb29acc253072a0b3c15e53578d8e0c52997c727265e0ecc1db8caaa6ab018c153803d00ed47de8fb807ea6a714b42f285dca6a3062407382ab05da473a9a7c62b0d654d3673e8e411cad4d2e0318078a6931cac36d87290dca0234044808f1c6a375473a92a122be471429c85630c1a39dc2f5899ca68f0bd41758e7ea68b0f4472153438c9e1aca9a0c6711d610e6601c803b1ba60e646f5533f80c600fc03c533d85fa39f299dc34b1d214ce61a58e6ea66f0f446ff53358c560a6a999c5eb09c14cc635a8314a42f190435951cf80c6485c41687a5051a003c00291cea42f018c3ad877d242d46be25e91aea41b4834149532f8e4e31cc1da8c48a65b38f48af8e3aa65721343ea53298d8e0c42993c2cf06194c9625a80cea64739fc1a88e06a64348443c1531f905a1ec298ec6bf0d554c6e3938e4b23c639b298ad3151c5d390612b8e40a6331fac210531780da15140bc5315872a39f23f2c85d0fc94c4e3eb87f0a6231afc18a530f81221c9c16d82c8a61b1afc357530ba4b6033a984c86d260f1da40675301819e4c0426d5305819e1384980d1390ecd4bce73683951cfd4b8604a8de69c831c9c04a82d9059537067208dc0a5bf018c06f809f00f24b669498762a54f043c0b2520b872a0af2902c5c31ae1468604682bc9bd3467c08a8212833b06740c88de49bcf1c9c97947cb90ea078643787ca832b024c39381e10e56467c08a8213013246e46f48de5032a37fa0cfc19f23724b846374cad87920d920cfd2d9195a387c90291a11c2e482c6568e1f033e379c395872900d6013404292a301fe083c9538e291c5e1b2c35d8a77045a2bca8d0d20b033e379c96f8dab00d601348d0520b995a387c0cf8de725b2482c0da9204a41732b49058e1ea5bf4b6465682b51c3d32b60cf8de718de1b9c36d8cad00d6013407e808503564b7a656ccad1b554bde3f58422995b32b48ca930125ed4c0e37386db06c54c061c392d8a5ff201c97ec7d70ec94bde0cf8de718de1b9c36d8e21148206b41b24a418e4e2902656d1951c5631bc37386db1c4232b41b1806325fa4bdc97f81a700f132b6715872b0e521c9c08281011c52385c30885ed195a0ed46be52ff8eae2174401875310d6211c037819f1bce0c5418686b50d8e1afc7148e2f05fa12c427086a10bca17b43158e170536095412e8249040e0b9a97bc0dd01d64bdc18a52fd807200f46e68e1925f703dc16f830ca5ef1b1c714419fa5b20df40cf5267812203dc16f9266833f049c37386d5067e067c96c92f7071230ea97cc59f0b1a177297bcc13187a1b5436d87290e4a163c2d08c070bba1734716419f824e1b5437392f7067e067a97bc37d25b1290653d83b514814bd6035872b0422494495152f384ba0b32529ca53025204b45644a5394a604bc505419f945e066c0cf8dab08ba38aa978ce130e623852977c6db0dca158c0d88558a5db033c8dad1b500f14bae00d804b0426078a720ce411bfe068c6d44e41832206346d64dc19c2239040c48dc0a5d31fac973c3df084131be3e48c6ea5cb1b0435752e38c8a0a7a96ec875103f21bc40f4c6fa5b21c9c1e386d50db61ca41c48375070e32146438c6f14721c942c785a118ce17742e68e96a5b31b54373872711d64b740f2811525b22cec1b6833f16494b6696c816125c31b9c36d92dfa32a0d9296ecb8f0e4e2d241da83c91c41218e4328862a5b71dbc06752d98e4e2d245c783b507924b5e71091b91c114b4e40c883710f5202e437880aa27f38e41ea8e7e8f931c9c3e492d3227d1f261d983b5190d1d463a887c8a5ab140c28c52d3876e313a968c38119894b3e95f8e20a59b1c0c2e48736a5973a4425b8e98a593024c39382cb258f00bc8cf52c5849a0b2a961c11503c94b0601f807aa57f0f3c70f439981261c9c1cc52bd81261c9c01c803b1bb237c41ccc1150402078a18fc31f077a0e6295dc0f5236137a60c481851bd247bc6e452b9898a1af435752b790e621c48c452b59c3a19c471351ed81f647b289bd1371b554ace26280daa563001403d52af89a2177a956c3df00294a9e02692a6a5570ac472352a981e6495a0f7c115233d07b60f681ef1b9207a46e641ef83de07ac6f341ed9bd2385c0f68dcea54f01ac04280d524fb1acc32e86aea40f)) (q (ReplayFast.packedGroup 6 0xd149fc8e6306b24d6c9e453f980c60ab48dd52e38b4e3acc17b8221072a1cc41e1834525c60e5411082f70e620f0c2d38a858692398a0e9c0d901ae00842d38eb3235e088404580630e4e379c1668e63005e093412b82fb1ca2033c153803d0ece1dac435885d0ea61e8403b828d03020d140bb83cd27920d44748402183a6008404b915f099611f42408ea909060f645428eb7255b025c2658481004e4fe43574a85895a03ac35786b30d6a18ac26e913b0395008695c81d31d623adc2558727282a008473d8a85043e4ab2542c1d31d622a14a0bd1951d2d48de2558063246d2a16359862b095603ac045806305ea033c3b4876b10da21743c087ab0fd64e440e5863f1d51072e031842280431abc35a81d31d6e03ac010808b00c61c9c04a8de705920b3473482cf004a095c06d8e5506160a9c74482e905da46dc05381cb150950560e98eb11d6e1c9c95681d3099e3aa41ef80d501ae12ac07580210116018c10f936b1cf60bd406787670ed21dac435886d10ba1ffc3d587eb084618ac35586b509ba120c233848509120b0474f8de124b30b3c92c536b80c61c9c6f382cd1cd2095c17c936b1ca9504e31594118d7a1aa2a07c0e901be375a97bc06325ed477e23e848109060f648ef540b819e1d9c43593ff8ffe13729f6c2ab237d4e5e33e82c283a749f40e985a7099650029c2c3c91cdd074e95c81d2a6f7025c240802727f123f63938095059a00949ff41d391fa0ec439581d3056e0bd49bd809722be132c23e84810d5e1acc2418033004e007c1ec83e50d6a036c25380dd01ea02a407b86410caa0a0ca058e4f1c1638ec740818927094dee0e982f511fa169c11080210116018c9e48ead021e03ac25780cf0ece1da43b5886b10da21743ff87810f561fac3d081d526f61abc35986b50c56502475193431cc60d441298294a6f73ab425780eb01ae036406a84cf1d464cd49f682bc83a7169c110808b03a64e5c04b84cb004e120247ec5a700421c9c036937b098a1abc36093ff27f239d4741940d01b602446ee82e505a623f2a06ce830206501e1e98e3ca7f3025c9fc847ca7ff1c9c04a82c9059a036c12b93fea6f701b41d882210042022c031872b272e0adc17a9407012e457c265847d0902036c35786b3090600cc00f83d907ca037435a84a701ea02a407b86410caa0a0ca058ea51cc238ec74084af05564deaa05c2210116018c25c91df1ca6399471f8e85054e4deaa03c5a70442022c0318ead01d612bc06787670ed621ac42e87ff0fd6501c35786b30d6a18aca04863f1d45502625780eb00c613842e18426a80f022c2d38ead01d6088403184af019e1dac42e87eb0ed221b43d587810ece21ac3ff875300da035c06a84cf1d464cd415e93ed03aa04240088003280b108403c93f18a5a06040bc533580c60934009825308464cd473153ed83ce1cac16793ed016202dc02b849ea7db3ab4257872b0e4e128c6ee809d1926171426d53978b4e088404581d327fa4a849f893ec83a73ab425793ea804307440e993970e4e0084956c3c91d2d00863938395255a39ec01280210599500e01380daa72f4e5c265927ca72f4e5c2d394018e4e4fd61e48e90a72f169c393839527ea0094010802701b20b349cb52ad81161c9c1ca8e7b012a379c16493fd059a39a4758824d04ae0be472a82a7007a4ab475b84c528014ab603180eb095646fc067862b0ed21acc43684cf0e864ab475453f989ea036a9fac5a703a2022c393839527ea4ee404a8de705920b34126825727fa3a8c9fc84c128031abc06d86c127ff03e417453fd8e4e4fee04a82cd0066132c24053f980c63a8c7568e631ca2133c07584af05f20a9c9fbc6b30c5646fa9fac39503a24fb495c93f0a7e7025c06d53f18972169c045872b27d6025c265847d09020f9425393ef81ea036a9f5c0630e4e39d475680951bce03ac9f553eda57212e42d3808b0e561c9c9f68097099611f4240848300660f641f284a701324fbc8ef82cd27b9477e04580eb23bd4fbe39382ef01b60b3407b8e6ca7db018c3938e3d1cea039c04a8de727d70b34731825705f24fa6728936b819e0a9c01e936aa7cf1abc9a18e810d823a929f2cebf0a7238529dbc6e50db610742b18e971c123a647498dd90a7247149db8d1ea7c71b9436d841d0ac639bc7028e7b1cfa14e43988d22a7c337848e28eb6a7171c9c9c553df9bc6471475c53819d2e3a4c6ec85a727014f7673d8dd51cee169c8e28e74a7b739b43608e76a7b31cc43358d62a7af0e540ed53d59d5638ec92784b103d649fa9e9ce091c1a4e449ce53d180c6001c03c53698eda21344158e6f1ce638d473d8e7d0e62174c2f585e926d14f3e3989340a79b1dc406753cb872a4e4e338939127254f2670985a71c194f1e75f85a723594f1670a84b71c194f0e9708e7326864ef29e0d3c105ea0bdc74793431d314f069708e6f1ce64d0c99e53bf90ba1d129ded2a1096e39f29dad33d27694eee7478e9722be169c74853b9a542169c73d53b78ce23a429dace6f05ee3a629ccd39909014bc68ff8727276a32ac0ed810f25e14ed698a83951c0a39ec39885390bad4ece241847c83d338d40f48deca763061403c53af8906136a9d6c18502cd4eae031818902cd4ea632e8314a74f018c067876b10ba1fac3b4886d0f560f6c211862b0536) (q (ReplayFast.packedGroup 6 0x4f7e01091af0e8e074c4b9927527be3a629fcc09700c64ebc34693f8a75f025c03193aea7bf4e14045822105ee1c9c9ef915f2806018c067876710d61ffc3b5885d0fd6025c35b93f989c213742e1848308420f6423f53df87923a4a93ac22101160e54037809724ea037407480df01d6036c9ef84bf0e623a149fc80eb012e01bc06e80db097e1c9c315829b169a09541598e52a7f3037439393a9198149d617a806f056e025c8d78063019e1d9c3b5886b10ba1ffc3f5927527ba1cc49fc9409097e11f4277c4ef01b550261e78e84a7f31c9c663915f012e46bc031872909aa1b2c665868d0d763a049d7c1cb084e0f642e193af08fd4f761e78e8aa6f70b4c25f92f7a766508293ad1af00c6033c3b7882d109e1db442687d500de49d439883c3068a4bdc03786a50d6a0c5407b91a905ce0c3a93ad385235e018c067876d109a1f543b5885d0fd61d9c43587ff00de457c7558eb91b2a0f0c1a2927525ef18ac14f527580c6033c3b5885d0fd61d9c43587ff012e072ca0483d90d6a120472fc0d5062925ce4b98e5f23e7037c07591952701397e3a3802112e63a6417b81d322be025c8d782210116018c06787670ed621ac42e875f0ffe1e849ee91f326f649d4a1391c5225e12fc23e84810906009c1ec80db25ee040c3198e5f1c6549d68d7808b04423a6417b8063019e1dbc416884f0ed621743f5876710d61ffc93a8633281219dc35352758e5213543658e9905ee022c0318e5b0d76367c15a9274a6f71e843f580970b8a3654a1384bf26f611f4240802707b2036c97b84f30d2a1a446bc51f39d1e39848f98e80a7bb00848d7808b04421d1c4b98e9905ee018c067876b10ba1e843f5876710d61ffc0e9915f270a50b49fc808b04420bdc03180cf27ba50aa9fcd15f0e4e36549fc542da84e3a929eed3dd280550ae3939429879239729eec76f105a213c17b863327b94e1604b9384a84f0bdc03187271cca3a4c1298633079a0d1414a54038e4e4fe61e48e8e92e7008436d81d322be1b8c32987470442022c393839505ea4fe43988cc1198e1a34665937b12e603aca1349738e621c9c66386db22be1b8c3298cc10d1a332c394937b0d9646bc03180cf0ece1db4435884d0ffe1f544b983c2a6f712fc9bd49738e621c9c66386db22be1b8c3298cc10d1a332c4b980970e56500c23e848101b64deca0ec3e501ee129aa01c7310e4e1b6c8af86e30ca633048d780d5097e507431994031cc950761a48e60a8071c9c663868d0c66138499985e50b8638cc12592ef19394fe69fc80df01d64f7a9fcce6b04a60bd404b91af00c6033c3b387690ed61db4435886d10ba21343a987ff0f561fac3ea82bd27f23a2c8ef82d307ca378c24c847ea7f3457c7558097235e4fe46ca8eb9270b12fc0829253a80612026cac063012e17342e2842109b60f64241847e8e8f1c9c6ca874715e34b849c247478e8e00846ca8e9903a61c9c89e8af107924dca578c0970e4e0b34019847f0906120425f825705920b3c36d915f0dc6194c8d782210116018c39480cf0ece21ac3af87ff2842507424c930f015e1b2c57885c5284a494c26f94279cca18cc75254258d1e1a4492a81cf15d93a668ca8e988e8f36540e9915f004246bc110808b00c639f472c8e6f05f644f43a387a105f61c9c1e68345055a4a72578c72b0e521c9c25386cb015e2bc40e78cc719821a3466551df80c639ac7458ea105564b026cac1d3012e00848d782210116018c89e8d9500de4b849dc933d019e477c25f9398a3bf4b8499e80971cee508c06a91dea81b0c5432e940ca8474b8473b91af01160884031933d019e1dbc416884f0ece21ac3ff8e7d0e621ca49ee862b281a1b2c73686bb1b3e507e33d84dca81b01bc04b829b006611fc24183150d6a13729eed40d0d4d44f604b872701ba03a406f80eb27ba0b3401280db097e3a149878dde9b2b00841d893730db6074c8af86e30ca6025c8d782210116018c3948727019e1d9c435875f227a1cc46ca82c9059a0b3c0198257090211fc25f8483283e073c6638cc10d1a332c365930f283a508601c80a2a83f120c1678063019e1d9c435875f0db61b8c3298729014a507498780af0d962bc657d8af70d1a2bc2a0ecdd31bb63744a0dc633054e492a6cac731004246bc045822107624dcc03180cf0ede20b442786db03a6457c3718653277239643198d95281b19dc352513d812e022c3938e7d05920b34167803304ae11fc72b8483227a00f40518de2a7f30d241e141d383a600842d38eb327f2506ca008e750e4e0e54398897712e6036c082940ca837169c0e99401282b5054a0cc3cf1d05505606a9356a72f3acc37186db0e4e4e5a9fcc0210b4e3acc8d7822101164b8c07480df1d064c3c6ee51f3855647ca9cbc65324f233020e9c5a71d5a03ac0108eb3235e0884045806303a64b8c73a82f7019e1da43b5886d10ba1eac3d0939700de50047568eb30e521c9c1ca873112ee036c9f481010d963a0c35d8ccaa7d33ab439587290e4e183471e85eb19614e5e17b87271cc64e5c74883cd068a4fe29cbce6304a60bdc045839526b74e5c15e52e380c61c9c04a8de7059a398c12b82fb27d1074e2d38ead01d6008475991af0442022c031872701b2134c20e81d31cea0bdc067876b0eda217442687790f421f5497193bb079a) (ReplayFast.packedGroup 6 0x18c067876b10ba1e84a1a8e631d060aaca20c349237550f613882f50116087c03180cf0ece21ac3ff8021287a50b475984d10d5e4ae42ef86b51d5a50fe2f284e0a85b01bc13882f50116087c03180cf0ed621743f5876910da1eac3c0876710d61ffc1ca80210e4e4e44a169237251e1084315848308ce122429693a312da0b042f182cf01aa134405a8de2a87b0084a1a89651d6550d613882f50116087c03180cf0ed621743f5876910da1eac3c0876710d61ffc1ca8021272250b4031928f0842119c29682c30bc6094c2688e6aa85b018ca1a93c58986134475c528f80c610849a984da84e3087c010808b0e4e09c404b84c9090200cc94782cd277b025c26485df08fa118495084ad09d639da947c4c9012e12040198727059a4a3a956c06308414a3e26485df0bca025c24083d908fa120c2308063254250e43f387eb10d621743ff876b09b6033c73b92ad267909c610f8021227a50b413884bb249e12c425b93bd00e2498475680951bce4f14899928f06a238f49a894311d0509c6a1682fd043e00840458063019e1d9c3b5886b10ba1ffc3f5877904e24b8473a92751ce649842668e050bc6043c296854302ce064473c5275a5c2018c1ef9439098649d473b8e6d0d7650ee2709353084150e60319434a4eb0f7c970806301aa130c73b84210a5a17742f2933109c109c6a1682fd043e0084a1381cd24ea008410f82fd0116018c067876b10ba1de4138943780c6398493084cd1c06178c087852d0a86059c0c88e6684e30bf40318271019d3a1e03193231d0e381c0c8816a84e3025439587290e4e0b2416682cf004a093412b82e904e213342f185df01b623f42a180f50c2109c63b3886b0f721e6417e8e811c9e0aac01e82710cfe0c2293ac09505fa022c10f8063019e1dac42e87a10e4e10742328e6324f249d474144658116018c06784652866396aa1ac5e30a5a1082a19c0950ece21ac3a980630e4e0b3412b8e47007a0ac403d446587be025403180cf0ed621743f587270c6648dc214852d0bc6130c1668e85049a4fb20e6c0950116018c06780210e4e390498782c9059a0b3c012824d039a50c42328ea2a8631cac39484cd0bc6177c06d8543020a3746080861088cb1da443687430ece21ac3af808b00c6393c6ed803d08c907360458063019e1da443687430ece21ac3af8dd1007a50bc7318dd307be0732a17c0630c660a9c8df4dd18ed221b43a1876710d61d7c04580631ca237441ef8039039b073404f542785fa022c10f8063019e1dac42e87eb1cea3964a178e7324c21334a138e04a85f018c1ef8633085248dc2968e770986178aa16c021227a0ec437386db1cfa3acc04a8de7285a493c234926106d61f22a16ce7d012a379c73583b126e6087c0458063019e1d9c435875327023a2c920c2ab2481509e2f1810f06a214b49465241812a018c393807b007200f46f192411cad4e063b5885d0f421d9c43587531cfa02546f38e6b07624dcc0318727269a0a9c1279355059a0a340c08025005e0d141a881771c2944f610f808b00c613442ef85e527024b849a186af1ce6502435a913d0fce1fac435885d0ffe1dac27080cf05de4f6a9c0c4d112ca4f2c9c09417a5ee50269f08ea309564ae475253e1896612b49efd2b91d594f2e17782f91cb54e064b284d1043e022c03180cf0ed621743f587a1227a4dec9a7d34f25cd4dee26892f78c7e1aca973c0630e4e39847398e81012a49d616682ab049a0a3a89ec4d10bc614b403192e71d3f4ae49f5496589a24c3216ac10f03a70d4494640218042074c16a913d282e1f564b2808b043e0e543ea496581be03ac9f047d59d7e0bdc8af8ea90976025c03180cf0ece1dac435885d0ebe1d4c3f587a112ca1f547448e9f23e63adc8e284bf1b2a37828f9c7290e4e135435d86cb19961a546614e9f80c6033c3b5885d0fd61da443687ab2496108c158801307b6395415e8e9f04aa189c02e82cf05051f568af8ebf1d5212ec17b8063019e1d9c43587530ed621743f587a112ca01bc3b6884d0faa1da443687ab0ffe4e1475b91f3039618ac14d829f049a0d141618695078547ce04b83d909020354a0649659d7e0bdc75484bb00c61b8c36d87271cd2194c1298633052a25942118427068a0d44003852d1c2601e40c0817ca27b00840e98ebf05aa457c75484bb011639ec89e91951d2e087c8f9513da27a0b528f9c09726d50b5601081d31d7e3ac416a80dd01d2037c0758e891bc23adc8ca8e97261e39ec33883950e4e1b1c5a4831105660b7c72a49739cd23afc37186db0e4e3aa43a3c6530d7318cc65d42d583a63ac4a0b802103a63afc25b808b00c6087c17e80cf0ed221b43c087ab0fea0b5497093cb1cf50b5601081d31d7e12dc045821f00c60bf4067876910da1eac73482d51cf619c41ca825305850b560e98e6900423afc25b808b043e018c17e80cf0e8e3a2415586b9012a0bf439391b7059e0b2c12b82d51ca91d1e04a876910da1d0c3b3886b0ebe074c04580630e4e4c3c16482cd1bc20b3c126803908cb508404f8465039b073400a41d38042074c3a3897324ea47cc3a3802103a625cc93a8e9905ee025c8d782210116018c06787670ed61dbc435885d105a1d7c3ff87eb109e4f7c8ca8e7f27761a8c749937b2701365616992f68d47365435d93f90d45)))) (q (q (ReplayFast.packedGroup 6 0x130c254808b00c61ca439381cd05ee18c436591951d2239fc33886bb19860744067876710d61ffc24384dc90e3018c7418e6324f20aac6c9474b8ed621743f5876710d61ffc03183df246e1084319852d1cb6177435d943e8c6309c401084c9280247f43a582710042134474c81cd05ee12a406a80d90b82022c031872707be19c46639393197618c43488cc30cce0a6c662824d23120b0c93888710f5a21ac439885d0ffe217c3f584e10e3a15b421053938c5648dc32e87e9062221b416787ab058147f601084c904e21c9c9fa84a9011609c401084d11d32073417b806303a2033c3b5885d0fd61d9c43587ff07be108429685dd0bca1adc270474b84e200842688e99039a0bdc26484cd0952022c0e3806300e61b8c36d865323fa4e4c7319279055a1d2a9c9c02109a21b6c26686e30ca609c474c87270ce232ec3199428a3fb09c401084d11d32073417b84c90952022c031872703a2033c3b5885d0fd61e84a1582530c6648dc14a91d91d21073613881cd25c24f7a0e6c02109a2130c39481cd0d9609c474c84c9099a12a406b81c70dc61b6c393865315e20b24167846503a2324c65ec63323e6396a649c72724aa32f2232cc910116018c2328e831cc60aac35d91b699230bc417d8e5a95e3018c0398e6d1cb20aac31991fc839b09c43938af104e200842688e990992133426186e30db6194c0e69401191e510413891951bb1323e39580990912128c3938c9119261a5464741cd84e20084254808b03a2073c9c987a9039a510698793dfa32a39ba0e6c2710042134474c84c9095237540e68dd2a72709c401084d11d3213242548e751cc6073617d81cc8f5300e41ef848901421d8c3b0885d10da1fac400928e84e3008437386db0e4e0ec413880dd01ce03a406f80eb22923abc1ca939301221ea49ad93d524fe4f7c8998e3d1c7638cc930930d06d637fc722942586a219c462753dfa6b60ec42e086e70db61c9c756926f288e39941b58351261a313c3388eb8a6b7130c2668ea48f53008413880e701be03ac9c9809101d24524757839501ba01cc20e87a90bbe4f549ad91c508fa38fc24c85fb08bd4f5603780da8f53008426487a8a727377c8998dcea6b7107437186db0e4e4c343298463226638f47228e330ce21ae2231cead1d7219c423151499c6e44cc7424eaf969244cc71a930f1b9d2d266ef930f1ced290673e930f1bc51ea613880eb01be03a407380bf0042018c39586d50e4e1b9426193c51d5a3a1471f8ddf07be4c3c73b83950ce2331c3a3886d0fd2108c21086910a5a330c2ee86670bf62d246628eb500ea14cc2b48a411c1e325c0d485248e8f1e043d587f52725118e20e86e30db61c9c3a38e6484e3008413882f5072a118c230915f0992177c75791490f5225a4a2492ad8962485c8d647a9812e0084264848107ca457c74d85df01163984956930d1d020aac129803f00c601ec3a9886b0f524d6a99ac67d05794ab604b84c908fa457c23081c70e561b8c36d8727235a194c258927f1d4a026489984f127aa083c55f942515814526757802108c6132413884bb095a452490b8e9d812e132424083e50bbe11f498684eb05ea018c7328e851d3a0aac01f807b0ea621ac3ce9440a293025c01084c90bbe11f42758eb89d5f008423184c90bbe17942f1852d012e12041f283d908fa120c8af827105ea087c0458063019e1d9c3b5886b10ba1d7c3ff87eb255a3a6c01f89691d02136c93f82d3014525a604b848107ca009c23e938501b603dc8a1446384e20e5410f80210116018c8a484a90bc614b499a84631d4601c493085431c1a3abc087819102ce1dec3bc884d10ba1ebc3c181d512d24d0c75984b11d5a44cc71e81eb07a637747418091286125a670684a905ea0ec437386db0e4e398c1b5825306a20b0c62991cf0d320aac759930d1d05118e010827122924cd425485df072a1c9c25b84ab08c611a4648896912da4f7c75c944b89e6036aa24cea51d0244cc1e98e3aa7bf1abc35984f10c7e3a9299ac41d096612b49ef924ea29309c417a821f0042022c03180cf0ed21dac436885d0f021eac3fa8779266a45249c98ea324c2133470685e3021e14b42a1816703223aba8a4d33504e20bd4045821f00c6033c3b5885d0ef20084a0f85e30a5a50d490b943722920b54a22cea324c23832a1ad41f0bc614b40318eab286a150c087816703223af2a16c2ff27ce1abc35a84e0a2930084a0f85df0bca178c296827105ea022c10f8063019e1dac42e87790ed221b43d5876710d61ffc1ca85c1286e094c161846705aa50d4a1694450d521ad48a484f7288f49bc707544580c618ac8df82ab26f150d675592611c290b5610f808b05a950b6a0f83b10dce1b6c393930d1d5601c4930943106d638541a88930a83f13342688eaaa66b09c417a808b043e018c067876b10ba1fac3b4886d072a0084a1693350bc614b421087ab0116004c33682c2a66b09c417a808b043e018c067876910da1e043d587f5285a4e4ca1a806f0ed621743f5876710d61ffc1ca802109863ab499a82c3057a0b3ca218e830d76507aa21c0d5061950d6a16841d04e20bd4045821f00c6033c3b4886d0fea1eac3c093931cc649e412982ad237d4e4e1ca82f5043e022c9c9542d804250d4a168eb3287b134490b5435a87a09c417a808b043e) (ReplayFast.packedGroup 6 0x12b420e930d0ed621743f586c10ed221b43fa87810ece21ac3ff8753043e1b6c37186530042220c3f8809708fa120424183d909ba49ac0e547f189aa1ca4395860d095a1074010808b0fe2072c93c863308e639a4719868d2665220e26a87290e56183401087271d7e39149c085eb26ed1fc6010808b00c6001c00883df083e01e40eb8e3d045e3512360c41d0842109c1ec83df27ea49e475941e9895a1074010808b00c61b8c36d81e91d2e397411086c11d324dcc3298633019e35746ab87670ed61a3c435885d0ffe1fac27085c9084d1b0625680210116018c2658e9107be1b0423b92368d831fa43f5886d10ba1fd43b5846d019e122417982459bb24c3c73741e9895a107426a808b00c6087c360937309a6033c3b387690ed621ac436885d0ea61e043f582450a5a1fc40f48cd3030206a403c80070076072c6fd86331bd507a606c802103d11fc6045821f00c6033c3b6884d10561da4436878101ae00840e3872725e24f949b58e41059a14e4700824d285e380a122c76b10ba1fac3b4886d0f021d9c43587ff0ea6087c06a80d7095a008404580630842109c1ec8007002211fc03c81db03ae120c0c0839503ce136c9c085e5045e18cc1228e328d83087c06c80d7095a022c031872711061fc429686c1019e0bd417c8e691cb214e429782cd1c06399c01781b102f1334e06c8cbd8dce1b6c1b1817c8fe3132c10f80d7095a022c0318727111e033c17a82f91d3e39641ef930f059210846e982cf0fe2122497e9420911f018c3b4876b10da21743c087eb039a1082441c4cb043e12b426a80210116018c39587290c1a1b0406782f505f23a7c7348e591c664c3c2f584a31ba6122466946c1899612b43b4876b10da21743c087eb039a072c23bc62b263909c606c81e98dce1b6c0f4836302fd07a610f80d701161c9c017810902260b340ed81d7072a07a20e6c21f0042022c00883df03b60e5474f4021804209c40e680e701d6500a0e6c72707921b0465e92e108ee07341388e8f1cfe457c9a1937d25964de2360ccbd0d8211dc01081cd0bbe178c13881c700e61cac393863128720f341ac94410bee04146e081c327aa0244447820f039e220aa20c72b0e523a942a18610a8730bfc0e68477197a1b049f380210bbe25a413892cb28714e4e08793aa997b465465e868b08ee09c4747939322be4b2a65ec271197a3a62a14d2f71d1d1b068ca8271039a00842f185df08ee1b04a148e99096250e69e09378a8531b6c39386e526863a3c1e68359280316142af46c184e21b0474c84b1232a4e4a9efc7ff09c14e4e9b9937988ee00840e685e30a5a09c40458063232f3a3c93085431c123a54087821d03222d1e067920f02cd1b0623b81cd261a1b04359863f26f20bb473046c184e207349868477232a3a3c360915f09563a42360c477004207342f182710116018c72e8e8f1cfe0aac93085431c123a5410e819123ed11de01081cd0bc614b42ef82710116018c3608477168e485c74c9195097639fc8cb877105e208540d18c91819e1d9c3b5886b10ba1d4c3f58079000e10825a3c4770d8210740e682710042022c03186e30db61c9c65e8e990ca612ec9388c910fd621743b580cf042a07448a49393226638cc31982ab168d4e4e36d841d0dc6194c3948e650d9618cc649531989d611f28f9c3d907be4fd475651979d2617dc74a4cbd839a49f23b8ce93226638e223bc6c1004207342ef85e50bc614b4138808b00c612b423b92e127263a648ca8e6f1cfe0bdc35d84e11006201c42e87d70fd61dc421380cf03a247ca23bc4ad0d8200840e685df0bca178c29682710116018c8cb8e99192232f40e880cf0e9611da65ec6db083a1b8c3298cbd27bd465e031939293f31f9c3f7886b105a1ffc3d284e1051e1ad431586a88d83107401081cd0bbe178c138808b00c61b6c39386e5232e25a44fc86310d823a64927942905ee481c06793191d2250047565207838e1c9c10a92071c7250ae1ac83cca6330f7c29680630ed6217498c5429a5c2177c2f186db0e4e1b9473b8e6f280317dc1e683590abd1b0639587290d5e1b046e8c5850c2127e601081cd0bbe25a4138940104e2018c0e680210bc614b42ef85e5232e4e4c74c84ad09aa022c39587290e4e0f7c21087e70fd621ac42e87ff0ed6138426d848908ce27e406781d112da4f542c28dd093f34b8417b86931baa27e407b93d4a72712b435786b30d6a47f63159392a32f073413880210116018c9868e99097647f48cb92710fd621743b580cf042a500e31891951c7118c68998630a4e312ec20e85e30a5a018c93883d907be4fd493c8426a7eb025c240519785ee0bec9b98e591cca0254082919701b549c625d9438a3fb09c40e6930d1d3247f4319942aa3fb018c0e680210bc614b42ef85e504e210749868e9924e211dc25d86db0dc6194c04591fd27bf12ec92a9393884e44ee89d84e088ef12ec20e87670ed621ac42e87ff0fd6136c210842709060f6423b9278a4e309c420e81cd261a3a6425d86db0dc6194c01085df0bca178c296808b00c60f7c21087e70fd621ac42e87ff0ed6138426d84671b2647f60e880cf05f650aa6c9c6b50e4e331c3488c92970f2e1c5c586951725073601084cd039a09c4a0141cd839a008426182710c63465474941cd84e200842688e990992)) (q (ReplayFast.packedGroup 6 0x17942f1852d0b821b9c36d82d5288e44cc2fb8e4f247749841b5932e9c9f38ec75381a304724d540f381eb1c9e499c6ed46c18bc614b403186c128691fc601086e30db61c9c26184cd09a24f149ad8e650ca618cc65183b51ab91e660f480210f324c343f88e691cca39ac3988105138a3a7e4e480da8fe3087c045806303d21e649869373019e008439387f1083a457c74f923b072a32949e78caaa477457c20e8071043e022c9bb923b25c64a829bbceb71cf64bc60829252a47701c401087311392036c0e3872b020a03dc0808b491c7e083c0f5939aa32f01c403183d9000e10dc03c807b0cbe0e346b44e9f843e022c03180cf0ed221b43fa87ab0f0200843938eb9270246b4082839504a64e44236896103b20af4241809d03ce0b3c05b8de28fe34dcc01086e30db61c9c32994490fe218cc4db8d57194635741ca87310d1e39ec9b08d588fe31da443687ab0042022c3939381072a094c99a8ca48f33087c0f480210116018c39380d70fe24dcc067876710d61d7c3a98799232e3a7c2608eb71cca3ae43988cab072a39dc5a48e41059a0b2401c8e53003a00bc12682cf054e4d54137809f03020cd409481e702aa37da8cbc21f0116018c067876d109a20ac01086e30db6107432991971cd2399473593590a5e11647335197843e022c03180cf0ed621743d080d700421c9c8cb8633194635741ca83bd0e6239ec91d8294a32f087c0458063019e00843938eb9270212fca0a8dc1872a19bc65247f1843e07a40458063099613142678ead1cca3a941ef82f9019e1dac42e87eb08ee108a0f4cdc10fe239740f480210116018c97885e30bbe4c3429685e526e63a648cb86e30db6107472886330ca61f9c6ae8d5710d61a3c9ef52f18042022c26684d109923a3c74c8e910c660f7c91b93d90fd24a3e43687f48fe31fc46e0c4a9095a12c4255930d23591fc610f81e909aa008404580630e561ca46e085e30bbe14b49869373019e1da43b5886d10ba1e043d587f50fd61de472887f1286a50dc038915f24c2150c16a93d30c22509c0809253812a036a3f8c5e30a5a4c34045821f00c6033c3b5885d0fd639443b4886d0fea1eac3c0876710d61ffc3a985df0bca398475584db09061fc47518e9b812e11f23f8c02101161fc4244939d1bb64c3c7394e5180c61b026e0c21f03d200840458063099a13442649373019e1d9c3b4876b10d621b442e87ff0fea1fac6e08e611cc639ac1ef92f1251d3706045821f00c6033c3b4886d0fea1eac3c0876710d61d4c36d84d10dc6133432984c901b200847288ea31b821fc42364e518116087c03180cf0ed621743f5876910da1e043b3886b0ea600843938e51072a076c65181090022000c0878633084201e49f88e149ca3022c10f8063019e1dac42e87eb2702509c3198e41249648dc1538e5083d30084045806303d23a6ca2692531d2e3974747822100e2457c748944126e63a64067876910da1fd49bb93d8a8831abc35993610c5639bc1799440a89b12bc255921ea4a7087c74d81e90042022c031930d26e6033c3b6884d1056512403892531cd239ac39889c90ba617ac71994038202036a929c08b043e018c92980cea5fb0d2414a52538ed221b43c0876710d61d4c10f80210116018c97e9403072a076c0019252a807457c038876d109a20ac3b4886d0fea087c010808b2702500c39885d30bce5134971936108da135c6b3544da54239e4236843b090a39c2a24c6e30db61c9c7548eab0ca61cc46ae8cab1ac6271434683951ace4d847395441855a50e603180cf0ece21ac3a9807b000a46fa9b0c727012a0b24185c30b01b53a6e0f480210116018c06b84a91d363a5c747822122be133c74893731d32033c3b3876910d621b43af87ab0fea4f64003801328724d8473754398e4e4c3c1648dd9059e122405153d9a73a11b47378489261e37629bbd15f1d220f7421e8e8c9d3712a40f480210116018c10f8e9b26e6033c74f915f26ee4f62a01ceb11cf611b498784891bc14de63b4886d0f561e0410f808b235a4e049c89378a7b339a473193d91cd54dde8af876910da1fd401092fd26f24ddc39882ad16e14dde10f84a901ae00840459376a6f31da443687f50f02087c25480d501ae008404591ad270211b41ca8483090a12240ec8ea11bc6079c02b80b2a6ef4dac758939d1cf54d6639885d6a5fb1d9c435875300c6001c929c2ad00f53a7e01087271d523984755873119560e547398e411c9e0a9c5b84e9b843e12a406b808b0e4e132c2678ea31cc20be406787670ed221ac436875f0f021eac3fa8dc108da001c9c88e73261e0b246ed82cf0145370617c80d501ae022c241848509123a6c6ed930f00ae39cc9ac80b48fe3087c0458063000e4e4403d8e73054e390472741e98042022c03186e30db6107425681e9261a4dcc32987f11d2e397474c82210c66033c6ae8d570ece1dac347886b10ba1ffc3f584e10b921b023f8c1e9261a4dcc256808b00c6087c067876b10ba1fac36087f10202370404b92529b831dac42e87eb0ed221b43fa86db083a1b8c32984ad0042022c6e081cb1d3e49e4319846d25e34e74244926b9cb24c3c6e94e9f895a008436d841d0dc6194c6e0876910da1fd40458ebf1d6614bc2368ebd090a114c7504dc187be107c7588eb31a8b1cc46ae47f180c6) (q (ReplayFast.packedGroup 6 0x14b429c86ab0ea61ee43c08e050d6a01ec1848271007200ec1678dd5236237b20e4c02105fe07a403792e1039212a4243896927864f9c8d792071d3212dc318810501b6272434c89bea40f46bc010872711060e543cc8961286125a624384a9083a12cc25c8631270a4b9492746319d6e3ab44b485de890f12a425684b1095651348d685df268625a475141c983d20724243821f240e4654318931c890f1c9c1e48487039207a4970806f05fe008404580630eae4f9c9e080cf0ed621743bc923b27364d6c74f523b9d263a64082938524754d6e39393889d3f39f47378e770e62041474f4757a6b61d5c8f99275274a4e0444153a59d26130474753818e4e0e543988caaa4eb1d5c75c84c11d5547ce73b84c11ce51d5e26284cf1d49121e8ca81c903d24b84010808b00c6121c8f993b5019e1da443687f5270249d4045806303d24b840e4848723e64ed4067806f00421c9c3ab9389872a32ac4b0873101b6041475c51f385fe018c35786b325ca4f6c3158e9323e60bd49234487839207a4970808b00c6121c99a93b5019e4e2474984c31d2d4e263b4886d0fea072499a81e925c2008404593890faa130c26493c527263ab299ac4d1098a3ada243c1c903d24b84010808b00c6121c9da80cf0ed221b43fa9335270339bc7498e99270a4e4c74853358116018c067876910da1eac3c080210e4e1d5c1ca8ca503b6003c99a4757839207a49708021270239dc39893851ac619ac73a44878e4e132c2628ead1d26370473b41c983d201bc010808b0e4e1d5c243821f043a481c8ca8101263a382406d85e30aa6024404b89611d1e376474881c90f514e662f194010bbd121e8ca875703d201bc010808b00c64e649e080cf0ed621743bc8487242e4e6c74c8e971d1e457ca188e4f1d214e6e970806f00421c9c44185e30bbe50d44b49365072a32944b0867128623a8a9b2c52d00c639cc2a985431c0a39e4087819102cd220e3938ea91cf63afc8af839526ca3ac2243c08b00c61d5c0f493992782033c3b4886d0fea1d9c43587ff25c200849cd8883090d4e6e3ab81e925c201bc0108727268650b47478e730bd60e5471d896128054e663ab81e925c20084045806327324c349da80cf0ed221b43fa92751cde3a6474b93930bbe25a474852758ed621743f5876910da1fd43c081e925c2008404580630faa178c2ef852d12d2108493a801127ad1f56010808b1d7e39ec3ea93931d614e663ab81e925c201bc010808b00c64e6c9da80cf0ed221b43fa88831cde3a649c98e91012e4e62441c75703d24b840378021038e1c9c441810101b625844e487312629220e3b6884d105617040f492e100421c9c44187311956174c1ca85eb1c6925e62448978a7374c343abc72707921d5a9c9c3df27394de62e48d1ea6331c9c6558c9f0b92326a3abc7572632087c98e84cd1d1d4c663ab81e925c24c649da80210116018c067876910da1fd49bc84879cde3a3c74c915f1d2219c42438470a6f307a49709319276a022c03180cf0eae0084393937926ba4e441ca8ca5195619c434a8ca30c8a3aa42648ea2a72339ec2668e72a6bb4b8439387311956358c1ca866b25411d5e98c81e925c2008404580630e4e4d7410f9207263a39bc74c84c91d220f7c33893d9194a1fdc0e4885d0f522b5c3ab8dd9040e37c401d819b00f14d760f492e126324ed4010808b00c6033c9ae876910da1fd49c88e971d32132474883df27b14e460f492e126324ed40458063019e1da443687ab0f024d7406a802127120e540ed800f27494e269708e7b099249d63b5885d0fd61d9c43587ff25c24e0493a8e74a6bb4c6406b81e900de00840458063019e1d9c3b5886b10ba1d4c3f5935d1d324e249c8862b05360954726803d056601ea9c8c063019e1dac42e87eb0ece21ac3a9806f2496072c15983d9000e0f6c72680791d1a095402e819b006a044c6f853898b82107436d86e50ac6382429c93759a3e109c34a8d22a6bb022c03180cf0ed221b43c0876710d61d4c26a841d0b82134c06a80d703d201bc010872726ba0e5465593a703b2076c3988ea103ce0424001810d07ca01e46fd847f0302016c2038156a6bb1354a1181e8a63b087c1108e96a63307a4971c64126390aee26a872b0e5208a42f5860d057548360108727111e0e542e48caa85771c9c64f8d4b1a8e0aec1df8e6e839b1dac42e87eb0ed221b43c092370396073474841e9a32a07a23f8d20d019d1b0617991ba83d300840f486c11d2604143f884a925ca4b2c4dc93748fe307a43608e93020a008404580630fe23a5c3b884c3042a4b942f19373137214b40678e8f0ed6498442e8e090ef24e4a3f8c1e90d823a4c082802104421fc49728e9913723a3c038915f24773a4406d8e4f812a4d744df49b99d32397437186db083a18cc32989b71372036a3f8c1e90d823a4c72e808b00c612fc26084c51d223a3c9b987939d320f7c31992468d8307a401086e70db61b042548793261a1fc491d87998952177c92787991d491fc625485df083a12ec9278eb90f33025c98c479389521e4c8d78ebf097612dc9c494488f2712a498646c1843e07a404580630f321fc49869373019e1dac42e87eb0ef21b0493894370f3207a43f8821f0116018c010930d26e6033c3b5885d0fd61de436092710ece21ac3c987530bbe) (ReplayFast.packedGroup 6 0x1ca433686cb00fe00841c692e1276a1d2c10f8e868e973a647478e6f0d76457c3a54e878116018c067876910da1eac3c0876710d61d4c97084d503921ca433686cb00fe00840e38e87099a220c9ae83039cfa4c541814e878e4e3aac73986bb072a329a1c6c6a509aa0724394866d0d9601fc010888f099a4c74010807f0cda13540e487290d961a94447915f26e6035c04580630e4e0e3474c8e5d1d221aec1558d5f236e19c416782c91cdd0e36010807f0cda13540e487290d96223c26680d70e4e0e34166824d1ca239ac6e08e689ca3022c03180cf0ed621743d0802105560a341a2932e871b022c03180cf0ed221b43d587810ece21ac3a984d503921ca433686cb00fe00840e388831b8239f498a838c9b831aec3988d66911f1b8c36d8eab0ca646c2352c4d503921ca433686cb00fe008404580631cfe3a04745888f043e457c17e80951bce3a0c0678e5b0ed621743bc8e511d0e3a243988dc10d493a1e2f185530a5a150c74346a5843e022c03182fd019e1dbc416884f0eda2134415876910da1fd43b3886b0ea600849ac87310a5a174c35284d7232e11b2728c1c9012a379c72d82b705fa087c010808b00c61c9c26682cd26363a2412682a70e6246fc6e0cd630d1a359a336d19500fe0084393866d25c2485c26584cf1d463a3c6e08e728cdb01fc3368e5123fa087c10e931d1d1e48369138e08a3fb01fc3368e51285201fc336808b00c60bbc06787670ed221ac43687530f021eac8fe8395071947f60e4808b00c601fc33682ef019e1dac42e87a11ca24bdc9a74e518392008404580630e4e035c26884cf263a398474782f90556033c3b5885d0f42394431586ab0d6a46dc167932f05920d148dd8e729ca33984031923925cd19b60e48e81099e4bda03fd19500fd073692f8d5680ff13540e487290cda1b2c0e6802100c601fc970888f1ca2087c98e8e990bc6177c35d91b10a5a17948fe4e518cda01fc97093b50042072426a87290d96223c0e6808b00c6033c3b3876910d621b43ff87f51ca23a6473786bb2726270c26e93b31d213946336807f25c24ed40458063019e1da443687ab0f021d9c43587ff0ea600840e484d50e521b2c44781cd1ca20e541814e519cfa1aec6b384e10e6217942ef8e7a80ff13540e487290cda1b2c0e6841d0042022c03186e30db64dcc329807f019e087c74c91b11cfd01fe20e86db0dc6194c9b984d50e521b2c3b3876b10d621743a987eb0f42394429685e3240646c49f2806d00fd46c635d91b080ff14b40318e6b27ca0aac03d807f000a0604146834502f9480e20e86db0dc6194c73f8e5b1d163a24578c7310c663572336c1cd24f90e36010808b00c61c9c0ed8303000601ec03c8667071a32a20f4c08b00c607249a380cf0ed621743f5876910da1e043b3886b0ea60adc010872725e625740ed81090022000c087842100f24fc470341cd89aa0724010872903d24b840e691950d96223c336821f263a3a6473784c90d761d2e74886711abd19b601081c903d24b840e6919509aa1ca4365888f276a022c03180cf0ece1da43b5886b10da21743a987810f561fac3a58303072a3a6435d866d1abd0c0e010808b00c61c9c0ed8ca70006003c03d83030579223e39392f31d16329465588718d1e329a3a5c4d50e521b2c7378e6d1cfa1aec6b38d5f0e621a5473d9237099239d20e6c1e90e4e13440e6931d2856480a0e6c72707920732232ce890a72381a0e6c4cb09a207a406a80d901ae0724010808b00c611949a380cf0ece1da40e6886b10da18ac3ff87810d564e8c35a84e109ba120c3a58eb11d2e12241ca8de103b2079c059474b8bce483474a8e91090a114c7464465899613440f492e10392008404580631cde39ec7368e7505de0f7c0678769111e21b429787f51cf211b424284531ce107a620e84d5039200840e386e30db61ca40f486cb0ca62bc4232821f04423a648d886bb1cfe396c744874b0c6613246ab867110e146c66b38d5f0d2a35623a5c0631cb64c6c8d88633054e4802232d195039207a45788465056e022c03180cf083a1b6c371865309aa1ca43658021248249649158e691cba39ac26483950e9649e46495259883a1b6c37186530e4e396c9798e8b0c66328a920c2b703922bc40109207245639749c08e6aa457022c03180cf0ed221b43c0876710d61d4c01081c7055650e403d863300063a6498a81daa40f39fc9c08e8a95e346549b944658392035c39381c709aa07a457882c9059a095c17482cf006610740458063019e1d9c43587530ffe481c91584d308ca4904735522b88fe120c24c84dd0d76477a578c41d0db61b8c32987290d962bc473e52079cb64c6ca0d8e8a83d31c9c26881e907924c720f4c727079207a28d8c727079a0d1406b8e5b26360a9c91541e989a2035c0e4802101161c9c0f48e691d123a5c155936b1cf625a61ca8b4283d3132c06b81c90116018c393896903d20b3412b91b11cba39fc72682ed055600f49b651b189aa0724010808b00c64f2c9f580cf07be1da443687f508e619ec23649698996035406b81c90116018c9a380cf0ece0734435862b0ffe1aac35a84e109ba48342418e5d1d2239fc2448485055646dc6ec92591d1907a626580d50392008404580631cda39bc72c82ef0556033ca1c87670ed2223c315886b10da))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc07480df01d602dc0e489691bb23a648e28e910ce211c405b802100fe03a406f80eb08860722238ce5d1d321b8c36d86531d1e18cc6ab41e980fe03a40f480b701d6039c8a4802101be0724a0780911cda379c901923083d3008403f80e901be03ac05b81c901ce2904757824512d201bc9708e351cf63a7c39884c10eae4f8c0f48a6500ea2dc20f4ce7b25de06c4691852f1cf1073637186db083a18cc32989b71aba1cc49bb41c98e4e3a147498eb916920e549c08ca51d6e19c475684c90c6102de05b84c525ca01fc07580e9039a39fc1ca872700420374a07809112ba036a05bc07f01d6037c07480dd00421c9c7428e931bbe2d241ca809112ba036c26884cf266a2d0c03f80eb01ce38fc010872b0e521c9c03a8a3f25de4c642cf860680ff465405b81c900421c9c0f48883235e10e4238807f072a329465586990fa901fe05b8883235e01fc9658e991d2e457c25d879891074ae44414969804223f6981932e910707a405b84a900fe008437386db0e4e3a4c90b83951cca220c752915f1d5a12d4a23926f06a20dac6244883816e12a490b807f096612e47568e9d1d6d07a605b807f039207a48d7843908e221c425d84b7243e44cc3cc932d22be0f4c74848719d321f5675f874ba2661a961e98e4488e302dc8d7807f1d723adc25d84b70f32457c7564439a44a3a2a0f4c0b703d239bc21c92a108c212d489e8e7a887312e49f093bd1cf507a625493fd282d073674288fd1cd902de8ca81e900fe0724010808b00c61a940e692e126fa033c3b4886d0f021eac3fa84390e961f544388e931d323a3c8af8e911c9e19c49ce84710022004c24181d7057e079c16782d31bb203e405b48718eae4df4352808b0e4e0e54652896103b60764438800f021a043c0f382bd059e0b4c168927f12d24f4c9c086711106498475147d58e9610e403f86a50116018c0f481c9039a4b849be80cf0ed221b43fa876710d61d7c01087d51d263a649c98e91012e471425f8d951bb11f563a5843900fe1a94045806303d207240e692e126fa033c3b5885d0fd61da443687f50f561e040108727072a3294655896103b60764008800f021a079c15e82cf05a60b444388ca312d24e0434a87d5085214b42f149699bf6378c72b805912d1328e3938021072a2584655808b01aa130c25f87d5273e1cc40588dfb00b2395a438c7271956329439486cb10e23ae23a5c1e9039a4b841e78e6e887301fc352808b00c607a40e481cd25c24df4067876910da1eac3c0874b194610e47494ca380fe00840458727072a25840ed81d9001e04340f382bd059e0b4c16892b91bee377c729921700b20354058474ba5c239dc21cc4c5242d0e369488e6a839b073403f86a50116018c1c69373019e1d9c435875303d21d2c21c8e928e97073403f874b1cc2110c732474b80fe1a941c6937303d20aac0458063019e1d9c43587531d0d073603f86a50116018c1c69373019e1dac42e87a10ed221b43d587810ece21ac3a981e90392008420e874b039a328c1ca8e5d1d320aac319923899471b6c3718653039200840458727194a32ac4b081db03b2328c007810d03ce1a5415e8dfb23be0b3c169805b1bc625a607c80b0839b1b6c1c686e3083a194c9b9807f0d4a07a4010808b00c61c9c0e68e5d1cde3a6415580950c66355c8df8d5d049a1a3c447c2cb059e46da0e6c07f071a1a94045806326e6033c0f481cd286639620e6c02100fe0e3436d86e3083a194c352808b00c64dcc067876b10ba1e840f487270556223c04a81cd0d6a46dc167932f05960d14126828c839b1b6c371841d0ca600840e68021039201fc3a5808b00c6033c3b3886b0ea6113c8ef488f883a1c9c73e929d0c66328c1de8d5c8e971b6c371841d0ca61ca473286cb1d72073631981cd1ab110e67478e5d055610e49608e8c871b01fc1c686a5843e08543b8931c871b0e3435281c9268e07a4010808b00c61c9c067876910da1e043d5874b1cba0e544b081db03b2003c0f382bd059e0b4c1688dd324d2391a3a5c76b10ba1e8426280630556504c91c46a580fe008437386db1d2619b61b1932e871b4ae40f4807f0e4e399473b8e9305f20254166821f049a39420f4d19500fe07247429231039239fc10f808b00c60e3474582fd019e1dac42e87eb00fe008433692e103d119b67458e852406130c938438d839201fc95c8e8483d307a4736407f8392008437386db0e4e01fc25484ad096212aca2691ad255a4654911866d22be49847488e63071a44f2336c4b1095a12ac8d6944d00421c9c7308e8f1d460aac9fe896927790e361b58e0d06070e541a88c4880ff465426a81c90e5219b4365807f0042022c03187270d4a0e3444792e1276a1d2c10f80cf0ed621743bc83030d7637046538883072a4d942f143038cda223c97093b50116018c010807f09aa072439486cb0d4a1d2c10f80cf0ed221b43d587810ece21ac3a981c70605223e1c686a509aa0724394866d0d9601fc010888f232e087c10e920d2639465e33693730d4a13540e487290d9601fc010808b00c61c9c8cb8e991cba1d2c35d91b10556025431591b7237e0b3c96251978cda1a9426a81c90e521b2c0108727232e1aec6b383b5194d465e33693730116018c067876710d61d4c3528e6b05563a1e03d80051ca10e3635284d50392) (ReplayFast.packedGroup 6 0xb346f3846122be4a847308e0b1be602341a881852411379e2548021033e018c0f4808d019e1dac42e87791aba19c47318e0d0d3a37d26aec0631c2a37ec34e8e6a83d312a406b806300e607a472c8e05011e0d44067920f2531351607584a901ae00840cf80630e4e3894717915f256a389c720930f0592023c70c8dcd059e033c01e848924b6028a64dce0d1bea2dc6046803b030a4bb21dfc6e70db601e41df91b900fe036439380d703ca00bc0e9c365053101fe39380d703ca00bc1668115021246e4010819f0dce1b6c1b5807f0992074c3eac2231c2a38341c6c6711c09074e99e80eb095200840cf806303a61d0404680cf0ed621743bc838d00c618cc70a8dfb0d3b0d4494b41d3883a1b6c371865301d612a406b806300ea3acc73181e91c1a37d4129808d03a501fe8dc86e70db60dac20e86e30ca61c9c06b81e5005e0b3499e8115021200c48eb81e701d613542548021033e018c37280b709a6158c23f84830d3a01fc9f1808d019e1d9c435875f0ffe137426d85e50bd64c6415c80a50faa1a34531ce4523de378a3eacd5d0b92347234ec021016e107436d86e30ca64cf40318ebf1cf639a47098df9011a18cc12981d386a2061434e8c8080ff4cf40758021033e018c03f8741011a033c3b3876b10d621743ff87eb09b64fe42e18e1503a639aa3a0ce7d0c66396203fc41d0db61b8c329933d01d6018c318808d00fd18c673e8e591c0a1cc41a88c80877f03ac25480d50042067c0318e2f05fa0efc97091ff256a132405b80cf0ece21ac3ff940c877f008471782fd083a03ac254819f0dc61b6c3298e1b0c6618c495a84c91c5a0efc6a246318042018c720930f1c3237341538740877f00847178e1b0c66107436d86e30ca60bf407584d50952018c05b84d31c5a1cc44f6807f819e1d9c3b5886b10ba1ffc3f593ae80f30084395872712d2121c03f8e210126475c0f28023022a1f5401092d71c421c9c04981e5022a37c40c292bd00c612a426584d1099e3a4474b8e8f07be01e203fd30d00fe25a424380210db61c9c37280d70952132c26884cf016e2dc43188e29266a3ab48dc81e5011e383c2b181090a72348c64d83bf14c52dc601084d1016e133c25480d901ae25a424380630e4e1e64712808d05ea46e40f280cf1c16042408a876b1be621740c2877902ca2dc41a88e608c63008426880b7099e132c25480d700fe25a424386db0e4e1b9431881e91c4e3ac404682f5237207947068563021214e46918c9b14c70ef494646318c624b8401084d1016e12a406c80d712d2121c031872714c646e40f2802f02120454655862b246e01d43f682f5109a39ec7028ded0ef6356629c93ac99571b9c36d83650541298e31892e10042134405b84a912d2121c70e82f514c518c601084d1016e132c25480d712d2121c3938cab1cc607a47138eb105f202343184cab8042134405b84a901ae1c9c65581e5005e0b346ac82f51b2b0be472c4d5992d2121c5314cab8042134405b84a912d2121c70d82f914c711dc03a407f92d2121c010872b0e4e01fc710809323ae079401181150faa008496b8e210e4e024c0f281151be2061495e819f00c612a426584d1099e3a4474b8a631d1d2d2604991d703ca008c08a87d59692036a03fc969090e01fc98644878042039c06f80eb1c7e377c8f78e2880ff008426880b7099e132c25480d901ae121c17a808d12d2018c39380cf0ed621743bc87d516e201fc7149335237207947078109022a328e29c93ad1bed2dc601080630e4e38948dc81e51c1600bc08481151be606140b28b43868a0a6203fc02100c61c9c03f8e271d6246e40f28e0d0212045429c93ad1be91f56243808d05ea008426880b70952018c067876910da1d0c26784cb01ae25a45a188830faa3ab25a1c08d0042067c03187271c4a398475181e504a611ac0848115002a00ec6f948838042134405b84cb0952035c393807f1c4e3ac47318631a3720794706810906a24e1a243c96900421cac39388830c624b8473b8e1d090e024c8eb81e5022a2d0c9ea8b4981ee04041094b43804238748dc8e050e4e024c0f281151bda061401d819f00c6132c26884cf03d239ec3cc8a6388d601e629c8079147f10844dbd1e10ea525a626292e492bb00843938e211cde072604981c88c634c34441802101ae132c26884cf0c621e640f480b705f21f52441c0df01d62d223eac08f0952008403180cf0ed621743f5807f1c524cd423b91b9245e383a3ccc0210e4e38940e48e728c6300843938e1b039239620f4c0210e4e389c73a81c9a45a079203fc021033e119c03f40b78446089c70991b91c5901fe047806300ea033c31587670d5621ac35a93fe80eb018c047874d246d00868ca807f01d603a40738021016e07a403a9149240e3a2203ac1e9004201fc07480df01d602dc0e493850f323a64748867116da022c010807f017e07a405b87991d3203ac318806f24764e9407480df03924e1474893930fee21743f580e70ee24edc1ef86711d2e38e4031807514c610840d8852f1d291e66010807f01d2037c07580b7039218c49c281e901ba1c9c1ca8ca512c24f54261879927024d023ccc02100fe03a406f80eb016e072406e86310e4e25849ea84c301ce391475f8b430982130c03f80210e4e01d451f92ef09d24c62318c1e90042)) (q (ReplayFast.packedGroup 6 0x326c73a41958e4e024c0f2810923724cf420e8021033e018c36d86e5011e0e34067876b10ba1de43cc85e30bbe14b42af85fb032a059a3ccd33d00c6023c067876710d61d4c010819f23721c9c04981e5022a475c0f384c31a8a1f843d4867107a6298a318c3bf0e4e024c0f28115021246e420e924f0042067c0318631011e033c3b5885d0ef20e343cc867127ca4eb46fd479980c637b46ac8e7a871b0e3470a463180c639d47068df51d6202340c28539168d0f067418e6d0ce23a2a0e9c41d00f201d40109373078246e40e980b7168601fc6a241d380ea01e49b983c10e4e024c0f28115021200bc36d91b9090e10743728de5273201e49b980750782024c8dc84870e4e07940178109022a379420e924f00c6268c067876b10ba1de43cc807900ea4dcc1e091b913461c9c04981e502121b9c36d836b090e107492781d30c624b241678de693471b9436d841d0ac61b8c329808f1d66383475892790a72268a6f3c2ab083a1b6c371865300c6391c8db863324aa0ecc3f846319d064c8c7038465011e4a320e9c3c1012646e4243872703ca00bc08481151bca1074927806303a618c44f58e83011a094c93c93ec9bcb1c9c1668de68783107436d86e30ca6493c01087291c5e387c7138e1b0c66379410c80b71c2e44cc3658e2919261aec1e08d989bcb18cc04780211c3e0aac074806306921fc25a4ce0b169237ca655ce1d0cde067a5c9ce631c1a37d41558b4986a206148e74b4380421b6c3728223043202dc6ff85e30bbe17ec2af448781ce03a4914940e83a70f7c259808f27961c9c04981e5022a04248dc8063019e1d9c3b4876b10d621b442e87530e861de43d081d3090e1e667018deb25164eb2243c7270126079408a81092372018c1298015007637bc6f282ab06a246ea0e9c7270126079408a91b91cda37b470287991cb101e693e80750042018c39380d701b212a426284d1099e121c05b8079237207940178109022a0b3444181d31d023a8c7058df3011e061406787670ed621ac42e87530ef249ec0b28b431cc1074e03a872701ae01e40f2802f237203640e986411955220e9a3937d1cd91f8624380631bda38140f4c03b2761074e39380d700ea01e40f2802f059a045408491b90042134405b84c5090e12a403193cb03d20234067876710d61d4c0e984871cca383c6fb8e850f33061493d41d380ea4f2c01084d1016e1314243872701ae01e40f2802f059a46e4084811503d2023437386db06d6220c997407980424afa03ac021033e018c393807900ea388496b8e990126079495e8031022a37c40c281d3011a0bdc3388e91090212a425f84c9090e3a5c11292ec83a7257403ac0790e56074c03a92e10f32384c1df84d5012e11f4240941d27a901d60e980210e4e01d43f0809722be1204712803103c91f8603a807926e6074c3cc87e0826b178c70a8dfb1d56088c01d81850a86357475e877510d61dcc09a8515087a3a824f6c7270126079408a8109237200840cf8063011e12dc3388e591bda38140c2835102ca1dec426876d019e039c06f8e3523de37524f5c021016e1c9c04981e5022a04248dc80631cfa3afc6ae808d235e1dec426876d1692033a3f0c021033e018c7128e2f1c36389c1df8071011e12dc04a8e41261e4d84a188e191b9a02dc716824f054e037c39891bf0d1a2e4a03ac07903a6008403180750bc614b44f58461012e11f4240848300620f641f2919f1c4638bc939803f097610a43f3886b0fc20ff40108679033d27ae0e980750bc614b42ef841d00f24dcc36d86e513d646e4a0049eb883a493c01080631c5e386c71383bf0c660f7c72084291c321fbc12782a7105a1e9414740758db601e4371841d0ca64dcc0e9802100c602dc03a8461012e120401883d9233e38bc716927309761cc421189ed0fd621743b580cf01be121c8e28dcc80eb01e40e980750f3227aa723c7270126079408491b9004202dc70a93e51cd60d449468b4981ce037c53149eb8db61b8c20e8653004238a47178e1b1c5a0efc08287310c6602544f580da80eb01e401080b726e6074c3cc80eb083a493c0108e2f1c36389c31980748f331cac3938b48877f00849d041d3877e1e6406c807925c2384c8dc872701ae079401786e70db6074a709c021033e38a4717938525691e6601083bf1a8a02dc06b8079033e1c9c9b9879924ea384c8dc81e5005e042408a82cd23e619c4723915f270a3a92723cde7090e13047514e139c5213047124d4581ae00840cf872709864f142648e291d5a0794338802f059a39da3ccc6db00f21b8c20e8653077e00843728799270a3ae47148e651d6e18cc8dc87311c1e158c29c8d388f33008405b807926e6035c0cf86e70db61c9c3cc91b903ca0dac0178109022a0b346f380e701be18c453186711c7a47bc6ee46318db61b8c20e86531cf61d0431847998952035c010819f0e4e38bc70d8e27256a023c720930f059a38646e6824d01be50ba1dfc4a901b2035c03c802100c61c9c07583bf0f3202dc70992e1267a35148dc81e5005e042408a8cab1c8e11848af92a11c1637cc0468185019e393e14c876b068a4872723c4d50862134a709c021077e1e6405b807926e6384a3ccc0d901ae00840cf941f286213243cc86711d45384e07584a901ae018c3938d45237207940178109022a) (q (ReplayFast.packedGroup 6 0x174c2eb8a650ade112473c4185804236cc0d78e751cfa12dc72c806700da01fc0c280cf03a607a68998e7701ca375402592a283a700846d981af1cf606542178cd2832b39f437186db1ce6194c3a09366830b00846d981af1cfa12dc72c80671cde1dac3b6885d109a1fac4158185096e1cc42d385d70a5a334a03ace75014239f425b8e5900ce00846d98e1d00fe47fc71a8075032a033c0e6c0ef08b639da0cfc1ab0109065673e84b71cb2019c3b5885d0fd606540ced2610bc639cc29683df0e8210a20cac76d109a20ac71a8e7d096e39647378e7b0e62169c2e985eb039a4da203ace351cea39f425b8e5900ce01fc37186db00ea033c0778e7723e6130c26087411cf6194c9b340759cfa12dc72c80670ed621743f58075030b4e441ef8741084501d63b6884d10561da44368781096e39bc39885a700ea175a050d30d1cea387473786e70db6134473d85a70cd901fe03f82f505e6397203fcd951cdd01e606a931080eb14b41384021a32a0084031872700ea01e47108e7f25ae024c8dc81e5090e00bc0188109022a01fc748915f090211fc74784a9099612fc264848312ba0b349da8e991d2e02341128399019d01fe010807925ae3884393809303ca04546f881850212008c0178075090e067c047807f1cba4b8473788830ce23a6409a80a1044a50f474b40a180c602840674135895212cc9a18e8e8143018c727407f811e008403c92d71c421c9c04981e5022a37c40c291d703ce01d424392bd1cfe49ec3aa886d0ec201fc11282171d2e38e43b891ef1bb21224050407f80ea01e473f802125ae3884393809303ca04546f88185090e49ec3a9886b0eea1d9c176808f0212018c0678167095212d429685e31d2d01e603a802100c601e404b915f00fe01bc9708883026a065405d80cb043202dc26485e30bbe4fd423e8b430a5a0f6424191b91c3e38947178e170bfa108471487e722720ae20cad15f012e118401080630db61ca439386e5032a46b49118e25254203a48dc81e5011a00c4240847f095212fc2648483019e3a94365921f0ac61d9c35d8dc10e6221ac6a087ff0b86137a0cad15f012e018c36d87270dca06740ca91d703ca121c0188109022a120423f84a9097e1324241856303a607a41cc80cf011a02247028e7b1baa47bc9a4439980c61d9c3b5886b10ba1ffc3bc82b91c1e328c75b42b98d7613720f4c0631cfa38545b88dfa83a7079c010819f1d12381c2328def1cda3a2c398938b0076061404682b925be2eec0578dd6832b00840318e1f1bfa47fc71780e90976033c3b3876b0ede21ac42e882d0ffe1fac427819527ea0f64210852d0a72178c716419d8042018c8dc8e1f23fe38bc07484bb019e1d9c3b5876f10d6217441687530ffe1fac427819527ea00c41ec83e51c4600fca024195804238bc25d8e1f01d21ca425f84c91c521b2c71686a31b8104d6265921680ff01e48af80750042018c03f80bb019602dc26485e327ea2d0c29683d907ca46e47118e1f1c4a386c01f82ab147e01ea03fc075279601e48af809708c20084393807f2446389473080e9237207941558115169101fe03a8079279604d48af80970dce1b6c39386e5032a46e40f2836b0062120403f84bf0992383c7328eb91d6e158c1a887310a7231a20cad3cb026a118401080631c5e387c70d9273097603a415594392402002c1474135a2be008403184cb27fa4fd401883e5233e388c70f8e251c3647fc70e803f01d20aac03d875310d61d9c3ce80cf247212b431594111c5101e6010819f00f204d497083bf23721f5403c813525c20efc393809303ca045403a8487237200840cf83c1267a0654031819d235a38346fa8e750076061404681d3019e12a495691af1d5a3ac489983d32659074e03191b4833b01e409a92e1077e1c9c04981e5022a01d424391b90042067c1e0933d00c6023c0ce80cf096a12dc2558ebf0e963ae20cec021033e4b841c680630ece21ac3a9819d0ce207a46f6419d8ece21ac3a9806303d237ea09ac19500f201d4010872b0e521c9c9b981d3012646e48eb81e5022a04d41118219016e381c70a8e0b1c1a37fc26685e30bbe44cc8f78543047a1b2c70784a31b96384435d8489033a292209ac07500f206549b981d30e4e024c0f28115090e46e409a8b93244504d603c937300ea06540e980932372121c39381e5005e042408a8de50dce1b6c1b58135073210e425a84b7095621c475c4399a5920b3c04787270126079408a810923ae079c24391b900c6033c3b3876b10d621743af87530ef235741f186310732380c6f5809f030a374c03b82dd255518c60478063019e1dac42e87a10ece21ac3dc875f059e00840cf82ab06121a3499791bf0526119c002824f06a2028c70082dd1b950f8e0318e071bde1a7472d41358e4e024c0f281150212475c0f391b913da04d44f541d3804238bc1df8e1f1c4e389470d808f096e074c11180b724c237f20e9c2ab01d20254010819f00c61c9c06787670ed621ac42e87530f42074c6fe83510fe20a34346824d111d074e15580e9012a1c9c9168071012a008403181d326aa01dc70c8037007e095c01a83e31c45074e0388063030205dc1a292b10519065603c80750042067c0e992e1077e46e424383c10faa0efc393809303ca04548dc933d083a493c0318631032a) (ReplayFast.packedGroup 6 0x370a03cc72700ea0254166930f00421cac37386db0dca25a4251847109a2133c03c8e2d1c4a38847138dab1c3638a46e6830309120dac6fe856306a214e462a407980ea11c426784d10e564c3c4b484a30e4e025416682b700421b6c37280791b6e3a4474982451d2e3a3c18184890b4e38242b186a38a723342238c727012a0b3401293610d5d01e6045807912d201d404a872705920b3c166930f1c8248f44b2940907320c0c2388e631c1a3a8c7568ddd1d620be41a8810f0d3b14e4072928c88e3259436d86e706d648f4045930f12d21c9c04a82cd049a0b241678e4108e2043c9b78eb71d5239546f0866d87be010c24480e5014600549df876288e31cac25187272792383c6e58489191a33541de8c56873300840f48dbc860700bc01286e70db61b941b1817702fe06cc2ac41e9804236c46df8daf1b4a0be4021848901ca026e98580a280eb1b8c36d872700ea01e49d0821f043a4c747488e5d1cde3a6470492610ce2194c74784710c66074465d407980f238844b280b680f3259498e4075a3fe01d403c93a103d20c0c04d839888fb00846db841d277619b21ccc021089636da04dc6e70db60dac03f8727072a026c7318e0d1d66019c129810f06a2314c62787310d2a3ac414a84cd0bc61e94296882d0efa05b204dc6e70db60dac03f841d072a0e6407e809b08d70d242fe409b872a1c9c49689311892313c23485a7071a19c4235810f1cd63afca0f82530bc614b416a816d0ef61de4426885d0e921ebc3c18015057a075401b809b059e079c0588de2860707a403c86e70db601d41b586e30ca60c0c7488e5d1d1e3a6470486330ce24a02181c6db00f21b8c32981e927421b9c03a836b0e4e0e541818e631c1a3acc93c835118990c0e0f4807927421b9c36d807506d60c0c34e84c308f91a7636d86e5273112061db8aac88fb0e541cc8727090211f462444818db61b8c32984810bfb0d2c70144818e4e0d447058e15071a1ae223ec72b0e4e313c2338c45077f115c24f439980421c9c6d88da9284a3712181c3950dce1b6c1b5932f0b4e0efc75f41e980f24e8437386db00ea0dac03f80211b6639bc73a8e591c0a39f41a884b703d2107418184cd0bc614b416a8445099a178c2a185df004236cc39587291cee18440728dd5073210fc24f43998096024407e80b3047a081c97a43039cf64ee43988c7283d339f437186db1ce6194c3a0866b18fd01e603c8cab1c4d01e603a8079060601c420e84cf0d6607a421985e283d325a437386db06d61cac0f480fd01b6024425183991d224eec74989791bb10e663938395126225844b689592792119c1a88e6286071b9c36d836b0dca25942b181e906063a4472e8e8f1d2e382429c85a7069a3192181c6e50db625942b189690e4e0e5499793c90606398c7518eb106a214e462343038dca1b6c2b1872b0e4e4f242d38e691d520d446278c4708ce14cc6228ebb08aa127a0f4c6e70db60dac01087271b6236a46db9137060501e64b486e70db60dac010872b1b6639bc73a8e591c0a01ac07e835100f2133c06d8091129224f42518467126501e670286db0dca259473985631cf614e42d38c6480eb1cac394807500f24e841cc847d01fa120493085fd035e07a42a4824b088a181a2fec07500f24e8423e848124c210741cc807f0bfa3a449dd8e990ce219b622286319d2e38e439587290c1a3a4c2f58d468bfb498420e93a123fe0e542fe8631243e1cc422293e88c630e54930841d02c21c9c25b867112ce32942d387471c8621b43b480cf01de1114a2345fda4c210749e3844508cb3afc395872908c912061cc806d0902175e8a7925123d9120636d86e30ca60e6407e806d0e561c9c2408e911cba3a3c74c89b90c6619c465d81cf15da49440cf820c89031b6c37186530e561ca41ca84811cc63a8c75993970c661cc46498eb10bbe178c2a2848789ee1842240c72b0e5212042ef85e30a8a116c3084481872a1c9c2408671198e1cc44b944818e561ca475f85a708b6119630684651d7111f603c8075073211f40f4842f073207a40d780d507c61764125447d80ea01e41cc84a900fe47fc23e9261098648f42408e911cc63a8c0ca8eb3019e1dac42e87a1150a4a7a240c07923fe01d41cc847d24c248f426185c1095201fc2408e5d1d1e06143c9448182c20e542408463288d12061ca86db0dc6194c91e84a90e4e12043388747197621b43b480cf01de38cc3198e3a890312a406a806d0dce1b6c7358e4504a603bc067876910da1e043d582bd059e46cc0ea8109021a37ec0d5836302ed11f61f1841d098211f47488eb11d660e5439893e888fb1ca4395860d095201fc23e8e971cd23afc7218eb700ce03bc984874688fb169c3ab84651c723a642f586711a8d119639383952702327c2f58e4487c7116c26943bf8ce225ca1ccc0210dc61b6c3938db11b6e36f46e283950ce2329489b92610ca61ae46dd4271835e161412541e9835e01b465e407980f24c320cacead01de38f20c2ce9301de38e2050c0211b5a03bc6df407580da01fc8ff80211b6639d470e8e5900ce028473e84b700ea06bc0c28195019e07a470e8e751cde074e73d819d8b4e23f20cace751cfa12dc72c80670ed61db442e884d0fd620ac0ca819d1cf506560108db3035e39d473e84b71c3a39bc39885a7032a)))) (q (q (ReplayFast.packedGroup 6 0x4f2c10f808b00421cac6da8e5b08723a2c0ce8e89013a04342ef85e30b0a184415e84450db61b94740855f0c6648d491f8244857b0254393824d049e0b2c16e8e4a848b019c97e410d80ce130c2668e851d0209141ef86332489027604a872723ca0b2202ac043004a4f2c10f808b00aa1ae4238806b013a024407980db0952130c266923d26e20e5408683bf0ed221b43d582bd04a61d1c73542bd858619c4352409d8086009402a809d00864f2c15e410d88c63a9202ad3cb0dce1b6c39383c11cb639b497984391d16259c6638731076e1d1c3e48e8910da0dac3cf9261253e3a02012c0432832010c02a80950e4e0b24166825705d2043407a802501b61344232c3cf0cd90436021875f0086015404a872705920b3412b82e9004a008423284d101b603cc086446588ca008439587290e4e36d471b8e8901e6169c06d84c50c1a3a142f58c9f076a352a3afd4071d050156021805528311d5e07884af019d015602180550eae0f3c899866c8eaf0f3c021938e85ab0b8c05a42bd80ce087c045872705ca17f41ca8253271e0b541e98dcf05a6038c5d382bd08d2476a228c45109491d0e3b680ce8d73010c336846588ca23f2336c19d1d11076639582e5041e17f41ca81d905aa11962d383bd87a6390a16ac727174a0f4c1698dce83b31c9c71b8dd71d1207ac2d38ab883a70084086c4651b6901560218055079e396a04ec3d31c650156021805500ce027408684d10bbe17ec0ec81d305aa0ef21dfc4ab25110ef6025809101f61cac1df80b485ab094c1ca80672796022c36a86e70db61ca439382cf057a1eb41b1872510ba0d243d091bb071231420e9c4d10bc614b49e5821f011639b473b80f103a5076626885e30a5a177c2f285c100ce4f2c395872705ca128c0ec839505aa3a146ef82d3174e2e942338ba285ab019c10f808b09560ef46eb80f1019e0b543b58dcb10ba4ba493643bd8956019c10f808b01ca122498041d989a2178c29693cb043e022c7368dd51cee038c0e9c4ab019e4dec3b58e7310ba4ba2086c0672796087c0ec81d3072a094c0ce8eb7095603ec0458e8901e2033c3b4886d0f021eac15e82cf24ae4aec0f38df9021a07520ecc72b0e4e0b9425181d9072a19b41de8e851d6e0b4c2d38ba48cdb06746f043bd8e4e12245d18c8d05a6169c74441d98dce1b6c3938dd51cf639dc2d38489191a33541de836318ad0276021805527961cac394809d03b213440f4c5df1ba2178a0ecc0f300ce087c04585fd072a094c336876910da1e043d582bd059e495c0f481e703b2075408793c88cdb09147428e3f1d6e03b499242458956033c07880ef1c6d07a602580f3012201ac39586db0dca495c05a820d093e044c0d58455087e47d204ec72900861cac37386db0946083c04e84d10bbe178c308854506d607a204ec2e50e561ca4393860d0bfa0e5412285a71572323464f8ba5013a08cc6e745fda6e239b202ad3cb043e022c0108db11b7e36cc6da806701e212ac1ca8253019e1da443687810f560af416782d305a236946d7809100aa11c495d80f51b4e02c408681e703a911c6010846587a636b21ccc6710f910c0e2d3938108c907a639587270946083c181839500ea0e641a88e651c6607a46e943998e4e37fc70781e91b950c0e73b8e351cb23754702848903d60d4455742458e4e37847218eb703d307ac2448ab680f31ca4395860d00421c9c89b8dc31b7e36b42f58c9e80eb1c9c6278c4908ce3112021c021008636ac2258075012a1c9c16680250042010c6d580fd01b601e47178e1b1c4e3884987872b0dce1b8c36d86531c4a18cc0f4836b1bfa0d443368c8109461cc42618e2c83d31b6c03c86e30ca6010c7178e1b1c4e38843938075012a0b34012930f0e561b9c35c874b06c6128c1a48756808700840f48db7089601d415b81e9048a390472680431cba019c03c92cb1d323a4404593730e4e0254166824d1d1e0f7c31983031c12043c10e80150e8621b43b487e9019e48bc07280e10ee23a5a181ce5d00f23a6474786330db61b8c32980211b6e01d415b82451d221c9c04a82cd005e0094987872b0dce0c0c1b1874b02ee128c74981ab035e122410881ed158907a604580790e4e01d404a82cd004a0b24167930f1c82087c1cc83e3089600840f48dbc87c7041426080da83d300846e284b71b62019c0f44399843e022c03c872700ea02541668025261e1cac37386e30db6194c1cc836b07c61d2c25184711cc63834759927906a231fc33d8c5888e31cac98784a3012a1c9c16482cf059a1b6c3718653247a093415b84710eae17f439584a306a2383c6e58e0b0912323c31983bd19bd1d5e98782b70cda1d7c93587571cc919b63368c6c8ebf18cc7528ddb0eaf122462d869518b919b663f846718b111c60458e151d7229049a68eab021e19b21f1c72700ea025416680251c824c3c16482cf00f2022c10f847101fa0f8c06d4471a49e48f40108dbd03d21d2c23843998db601e4927923d0e4e01d404a82cd005e009416482cf261e390415b872b0dce1ae43a584a3073203f406d836302ee05fc0d581b3035e176410881ed0eae0d249358e671cca38cc2f68ac309122a123abc727156a0ed4556474b820a1d0626180da8d7301e43938075012a0b3418184718db61b8c32980211b6237146dd913715e2) (q (ReplayFast.packedGroup 6 0x3714338896d096e0404037872b0daa1b941868315059e1ad416086a10f6218ac416829b0ff60074019846f090612140598db9040e198c22985250835011e0218101004a4b8403780210daa1b9c36d87271b66074c72481e9009647b40428e05030206d4032810f26724a9c19e83651bda1dd4023833710d62f445e98773039e04ca0f4c025008600849708db303a604040f441eda5c600920f4c2e70619074e03786e70db6013c8d491ed06c90656010845b1b6d010e0ca8043227d0656021875f0086074c22d819483b305bc09241cd84aa0a0a086c3cf0219065601280430e52074c97081950bfa0e540f681cd00de1cac0f4808503b24be426686110bbd07a6395872901aa07a20ecd2e10e5217f40e6806f0e561b6c372808525f218442ee855f02e604341cc83d51c8907362fe8303077a3a220cac0250086074c0ca84c50d5e07640e641ed8e561c9c026804b24a201440f684a515722af42338ab683b313dc2ef41cd898a03fc970806f03b2024406d4195804a010c0e992e100de1cac90b80d701aa13440ec804b0c820a6c22b8255093e0b52021c021008636dc26f80431d2200949708e6f05463a6433880211b6e38e439587291d26117422b8e950c22127c74685ed090a335a021c021039a36f426f8043039a0aec0108dbd004a0a8c75992e11cea087c9da91ff07823ab40ca84b108e2033a15dc06500d251120e6c2a30086009497091ff0576118c0e684df017e03f497093b500de1cac36d87290dca0f0435a86310ce21d1c43688490d420e64315829b003a021422e86110bba05cc8c14631a38e39120e6d2e1039a38d2231c02525c247fc15182bb08c6137e36383c088c7009497091ff00860a8c15d821f276a118c1ca83c108e2112c23ec727249e033c03489670ce23aaa238c0fd00de1da443687ab061a0b3c905824d0cba0a6a232c4330abd118e97093b51cfa39dc25b8463089639ca231c06907be033c3b3876b10d621743ff87eb07821ad4a1d43c181fa0c5215dc21f25c24ed401087271b8a36cc25b8671072a259c3a3886d0ed21fa406780a1057636ec363802125c236cc1ca86710e4e330c3228d92857712dc1ef86c70e4e259c6638cc30d22108a151c043004a00844b484d100aa1abc35986b50c560a8c6db8e911c7204d474981851d1e01a41ef84230fce21ac3ff84e109ba17b42428e9508aa3a32151c02500861344359862b0d5e1ad402a896925c247fc10f82a31cea3ab40ca8ea305ea01a425680cf0ece1dac435885d0ffe1fac2709353084d0a8e10f802500861344359862b0d5e1ad402a896925c247fc15180fd05760c3416783c105ea0e54231847108ca38fc71d80e507be373c21192fb0fd238c443682510f56482a232c2f5059e25a402a82bb0d6618ac17f80ef01c24f9c23283df04a2482c3d99313084511c61ca82f5059e0aec10f86b5019e1d9c3b4886b10da1ffc3c087ab0582482c007800504a2076c233809b09ba119672982df1bbd118e268872710fe4f521e0c2bb25c238d473b8e7301de01a41ef84230fce21ac3ff84e109ba17b42428e7908aa39c215ec2bd1c7e03946e742bd81de03846ef42bb896612ac75242a3804236cc0508dbf1b760bd4255806907be491a021c02525c247fc03780210db61b9498e80431b6e3a447378e391d2e03f425a85a705463a649da8671137618c423e84d51d1e4e4c3fb87f510ba21b43f58769019e03846ec93b7009602140d98e950ab214bc9ba42a39d2e12d40108db701fa38e4970806f12d2015474981851d1e0aec2f5806907be033c3b4876d10da21343fa882b08da174424285390a5e3a347048e9500a206cc0424043808609c61e88e3c808700949708043268a169c138938107a23912138c3d11c6907468ed82c2808700949708969008601e607e931080ab133c9a14043804236cc1ca8078804b009402192ce804b010c0108729011600946db8e911cba39fc03382ed078208a402a8e99259609c489987710d9603c435d81d1077e1d9c3b5886b10ba1ffc3bc8463030206bc704834d254d074674c8e5d0dc61b6c10e8e0924c2194c74791b10c6607446494271804236dc73f8e5d0dce1b6c74b85a706c6116c13840558452397473f82ed00ce00846db806b011611943b882a31c9a013c1548055043a47b4704405589a2177c2f282290ee203c425580211b6e03ec1df87670ed621ac42e87ff0fd6015423191b709be08f4167848905790a8e26885e30a5a177c2f280f109560bb4033808b049e0a8c238821d1c12498474783df13f21082238c2a3049e03c425582ed00ce4fda232ce7f1cba1b9c36d8e970b4e0d8c95c82719d2e4c740108db701f60bb4033808b1d261d5c3b4876b10da21743c0877904e23824087834d03ae05940f38181048509c607d806b0e561ca40d7817d049609c430343c1804a010c89f42bda4ae376202ac4ab09a21ad4354862b0c7e178c747852d2465009604580430042087c9e5802500aa0af489983c11b7a398c7418eb31d5a019c25880f10d76033c3b3876b10d621743ff877908c606040d78e0d150a4a9a231c0fb087350fc12543c1804a010c9ee86e70db60d8c33587c880eb01d41da8c5c8593133432942bd808650640218464833b00846d991372702370a086c3c10f910156021875f0086009402a83cf0e52) (ReplayFast.packedGroup 6 0x19ae044942080f7018c03d407780c601da03ec06300f9075604581d4851b019c14640a38112028a15fc08d057d075e04581d683b7022c0ed442580d21092211c0690845027e044809e88df023c237442180d21082214c0690851109e03484268523019c148429580ce0a52147c067051d0a4e033829282db01940b6416780ca059a0b4c06502d105ae032816a82cb01940b2446d811e11b2052c08901490b0e04682c288e7023c239404380da010a318c86510b118a643288388bfb219440b45d790de1e2a1d3c85d074d14ae43593828a5321ac423452790d61fca292c7df0fa5148e3ef879089ef20dc41a44df906e209223fc837103111f641b880e88f720dc3c7447790a62102238c85310750ea643983a888d71f5c42844698fae201a231c82d109d1146416879a886f213441543f5909a206a1dfc84d0f8d0ef64268796875f21b43f143ab90b61b421d4c8550da100563a48014874f1d1400a439980ce1b021c6c10f00ca47c21b5c0f3009647a21a1c06b23d90d063879190816b024405a433f8dee0d0219ec06f22450a660378298866f025c23d4317812e11fa14ec06f05390a6e037829a853f01bc14f42cd812a0b32163c095058d0b2e04a82ca86071c9c1d442d58dea14920bbc06d02ed05f6036817c82ff01b40bf40b3812202ca058c091016105ee036817a82f301b40bc42d38de618a2160c6f50a550af637a852685771bd429142a38dea14a2150c6f7067d09c637b834284cf1bdc19e41ed8e4e0eba0f4c7270755079639383a683c7024c88d41df8126077a0e9c09303c5011e04a8046833f1bdc8ab419d80de4442010c0211b6906560108db6830b01b40d491d2826b1cfc397413380da06bc0bb410d80e210da067c2ab01d24d7a05bc21d01430d348e74085a32a009203ac7d70ff901560279160808701340cf404189da127a012c043004a50647484025804a071c37386db23720d94637804301260084393808f016e47bc8eb81e503ce07ec017802300ea4b5c6db8e7f1bb237c403280fb01c6010404292e11cde19c41698e99013e015409a876301b60a84747885d09a218ac3f5922f1d2d021603a8e5d00ea010c73f82a9004a071c96b834d004236dc05b91ef0dce1b6c8dc836518de028459a8467165d01d601291b9008602dc8f781c70dce1b6c1b28c6f019e0214050834b00e9033e1e78e06816f010c89f8043079e4e3a050c72b08a2128a042c08f23ae07ec0f391ef237200846da8da9252a36946d382ef00ca088c0208085013e1d844368769077e033c6df84b52266370a042c021059e0b4c9648db280ff042c0c181648087010c037802523721b9c36d8365258e0a6203cc0930e95010e01280930e4e07940178043008f1c9c1664043804a010c08081c723721b9c36d836b18de01fc0238e911cde19c49888e98808f1c9c04981e50212006c011810123de071c63791b9008e02140c0846b00f2116c099872b0946067473a8eb31c1a3ab46ee808d0446059425880e5242501e6393809303ca042401181c718de46e4395896901b6128c25484d1099e02dc03a8e751c1a3ab46ee8eb11d46023434e4075832a4cba023d32f00421cac6d88dbd1b5236cc1a884670ce201d46e289690945010e01280431d22024c3938047004236dc0f4806b01fa02140c0808f1c72071c96b82171cba46e409986e70db60dac637807f1cde19c474c89691d26061425580cf0ed621743bc834d01420592021c02523721b9c36d836b008607a403c937301fa01ac0e38c6f010a06040e992c9261e0b3c18a845b0d6a043413841d3804a46e437386db06d6010c03c81d30dc61b9c133806b01fa07a404291b901261b8c372844b08ba115c0df83f5022a00d20e9c04301fa071c63791b903a60a8c27681ec83d301340f442a38086071c63791b90e56115c24f81ed833a09c20e9c0930e4e4b0c0e941e981261cac39392ea833b4cbc1c68467033a01d20e9c72b062e0b7c10991d6833b0d4472c86711cd50436047810c80f300948dc86e70db60dac03c8042832b119c03a410d857a4cbc099846908ce4cdc11180cf021a1d9c001886b01361ffc26e8dde826701940338e02821b033c3b3876b10d621743ff877909ba05941a88e64814304248cf4043838e31bc8dc809300421c9c6d88dbd1b5a36a417c821906a2010c6e286711b66011e96382cc8087023c03380210e4e25a46df80a10956033c3b5885d0f4211dc14a824d04a60b346d9402580864b3c021802525c24b8c9d04043808e0094021810d1cfe4b847378e91004236dc03786e70db6175c1b281331d3219c40ca8e4d05c60b441578b0e832b3a643948e7f004236dc07d806f0daa1b6c0278255010a0a7432e819503723a4c39286bb167a3672099c06f033904360108db701f64b8403786e70db6074c8b482e7009647b41b293a9053d011e0238043004a4b8403786e70db604cc2eb8365021a01bc37386db06ca0676320829e8267011c01083cf1b69011e10f8043004a4b848ff806f0dce1b6c08081ed276a011c09981d322d20b3c173804b23da02140c083650532093490587ad10ba1de40ce83991c1a4cec03292a6833b087c70a8065271904ce1ca821f25c247fc03780210e4e36f46e284b7033a19c4899896d0e8e50c44368dbb0ed221241ef847d004236fc0728da50e4e))) (q (ReplayFast.packedGroup 6 0x26ea45dc59d22e522de2c389ba802b005403f44a38b7a128a458c71308c922ae2d9857d12d122a601c807688cf240c4678467115600a40bb817f078a22c445448b38c721bba458c8f301ae03442c789bb0e761ce42ef82490d5e24cc49888b11166230445d88b70b8a1a3c8694931839e24c2499c097012a024c8089023204a409c80290290bd219c44e74931939226cc4e189bf0d1e08cc82d48a9805205dc0bf80d112a2163c4dd873b049222a449e4903920622aa493c4770f9d240e1d983b512ad240648189f10d062402481c6770cfa240a467c3790712233a454c0931152250c0e782332009242e2e285aa9213409482b81eb1ec9119e455802902ee05fc048809312ee242c1e284670e5a083c0c2821088cf025c012917512121bdc39789270b7a0de404b8095012624dc4a18933127a25242b98467214e43341ca903a924f024404985b7047a083a484c37907022422485c02902ee25dc0bf80910126242c0c282110e5a26ec4a888f386ea23ca485c02902ee25dc0bf80910126082c10781450e5a26ec4a8836d124d22ae014817702fe02440498961115625dc64d8185121625c44dd872d041d242e4b088ab005205dc64d814512160dcc4984c9b805205dc4b088ab12ee24c4048809304221cb464d82a106da242a64dc6e122e60de44b849778122024c0d681b10415258e318887692c3079c498802902ee05fc1e280d701a2326c4b8870f0b1e45cc39d824912c625dc2ef8233076e41642e2896099370de44984c9384ba0a6a647d1cd02c909960b98507057610f42af426384c609943774c8da21e15b42e1881f106217c263fc08d05d64b6a639c5fb0bc131be25b83df0c6610a2636c633084d319604784b50a5509be153824f04dd31762f385d498b7316c2f385ed20c5316e87185eb20c131661d181d298af1c0439a4c5585b2095c1654c5380622c3c88b8156989303ec02791e8988b4adc42f4bd3885600d25e8d25301b6024c1d64bbb891212147854807900e10825d3cf1303223bea5d2d2dd0b552e8e08180f51e211ece23587b2972719c423741d5843a043c0ea409fa5b2027a5b8c10b021e3bf25a4c12123392d1e0328b469687017401a4b0f8c3a2bc638a86ee95db03543574ac585d6094416882be9587046c0bf4abd87460b2a2e7c5cf0d321cca55cc5bd015e084a55bc34b1f952abe28085670a3129262808a48955b1724542d2cd0be2298e27b887a9493159c9668519101a21da520c3b722f528fe0a282a093f31b8415049e98b660aea0afc11503a505660af801b02b127662eb883091cf101c160486d93f2276447389e90cce21b24fcc8e70cca27a24f6c6f113d913f607c84fc93db1ce439749eb81f202d24f2c6eb05a526ee38791729373101c15149b786460eb22d8c5cd0b612176057885c93470c8c15049798e2e158a4aec32112b925ce38b836492db141c15e44878e7a121a4b4c50705a9239e1c488e692cf164415d496588260b4a4aec71702e60d924acc47d10d21c72496c73d0e5d23f61da839a911f1c5c0b9858d0ab9220e2e285ac90ff022c047884710e7140c438d17f104121be37d871c90db19fc4f2486b8c36186401a48658ae6146428b812707ee217610984a7045213542f9485b8da61cba11fc23f01b521660a382d490ab04bc0fb4853a50e1e22428c6f30e5d213e18d839c909b022c0448849846607d2423c5030b5d21061d183cc9077019c3f7924323864934005828e907302449f743ab8c6e11c41d5405780ae02ca1e1c395078520de74d93f507ca450a41ac837043a20d241bc8371f62089481348378446087c1138fb4906b088410f8fe2905b49dc3f4482b884626dc03d4825899a152c0f1823f0bb5206e08187408d4b019429c86a522b605b2071c0e309160114051481981c6122c022809a902f16dc109480f807e108c403c9b726951ff67a2848f20b91fee7bb86331ed1012e02580b28feb046c09947f38236074a3f8c34b02c9183e2cf86098c1e1cb430447eb82ee05fc2a281c48fcf04540fd81d28fc70394022848f0145192e32584af097243a2325d0ff095a43b2323c6470c961bba3f0c6210ddd0fbe37b872e87db0fbc1f686ee8fbf4c4c21041d1811a0bd41ca81d08faf16d424f47d5855a0e623e9c24f26aa472c14647c98642099a3e3c10526ad1ee6266810c8f631d7423484e08f5f01b406d47ab87960ca41d647a985420a12364c6c90e5d1e962bf850723251e862f684da8f3b0f6c210479b822605fa3ccc01308450d7626886b086ab0d741aa86ee8f2f0d341c6439786360e5a3c9c5ed047100568ac80148f231b0c397478b8a564f343a993130f151e3e12d82828f1701ec00384208f0314e40b6477b87b6108a3bcc11302ed1dd694d88028ee70d341cc91d107191dc61c883c48edf066c03b43e787d20f9c377476d80ee47341c641b581f606d402691e88ed70a348e1875b00f51da60c0937e86d305e438b836286c30d8437083688ecf48fc2114761a52601ea04dc08901351d7e03391be8eaf019c3f8474981c2497202dc05b228d1d1e03492008ac305242b04745811a482a392c0eb09b51b5625793328da317049a446c7811e4e72360c08f27251ae625e93588d5301a494f46a5896a48ba03fc21700fd0f8e03883e28d3b085c9d5466d842e4d420e5c4ad0395) (q (ReplayFast.packedGroup 6 0x3e4c7d485eb1f593946332873e9c9f2b9433f8af29c9b0e045744e4b87022bd2724c3811c73367433f8d8898b7159471c85e70bda316c28a8f949c7338e486f85e920bd391e5ef88fd1879302e2b98567181539164928e4186f2241a71ec389164938e628a8fab0bd23e42717ce27185219dc6154e278cfe19e461c4cd581d6335205ac7270169074610f81d0816f0ab405b474d89721d326acc0eb1ab1028615680a098bb12bc62e42658b060992352c2250d490f0e17a83c2819f0bb40674e1d8202092a65dc2211975255e1c5895684df00f41374c6d897631b270dc10526511fc611187f08b6314142d8474585ea1d1236ac0ef0da91b460b086d08d8f12dc36346c189661b0235cc2270d711aa617b86a892cf16cc4b34df380ba37ca236c4ab08d936ce4558db291bf16f446f407f80ca01fa335c0df0cd53866045808f1c4e457c712808d1c3a4b8470d93fd1c5e1b8c36d8e189c6f01b401380d927ea01bc8cc80249c6b0c8c0f248b78e7622da719c3e5054538c60d8915c9c4718cc3a34e21811602344274e1f9ec20f4c7a24e198c66194c4364e1786520d8a2c9c59322e538562bf82ba9c2716342ad4c91805e006c142482b992200040068806852320ac1484e1181d21d1a701c3db007e0ab41a68e030ea647848f58423019a0a4a3b7c34d031e0ab4085803b0ede059406480bb0526472c03b476f80760ab43be915923861d6414980bd0edd383e2af8e0d8dda0d9a705c323060538261ed84249c0f132c356474790561d1a701c18f00f9380612782a5051927c612989f09bff37fc70086810cfe3362700cdff1b0e1a146704dff8cee19ec33c8cda9bfb16cc16a4d9b8e0e1bfc3818d9a9bf70eb416c91669bf304bc524409f8072027a6fbc54b233537d62f684e081e7093c17c828c809703cc0254df385b2189c6f8c257050537be30f80349bdb1bec88f873288db0f74242846c9bd70974163409f81be027c03b4de7824646726f2c1a101ce01da6f1c4c90bbd3786080824304960c546ecc5b712590d7e04b806d06be0d5c8c786ef07e600d267fc2550539266e8c7829a83b7043c2e485c513924c840ed49899d9a063c7c3456b8ad615bc2b88cfe8e9b022c034852f04421d343ce4987933626242b68986933715cc2b4899a99bf18cc66f4dd78b720a8a6e9c1fd0165374640588310be517de2fb85da9b9f085c0768b4698ff468498f8c7e9b9b0d144204db380da01c46d9855a9b971ba41514dc58d220edc62b4dc38dda1b842b14dc184a61d7a6dfc2f324c51f4e15387d284cb1c5c1324dbd802210a26ddc7ed24864564926800902cd36e637486dd0abd36de30b82d28e930bc404587489b6b00342144d95a3f605926aec6fb0e65237e05784a6912f034c0c0824b11bd0ff644b8d5d1b2a0ff46d7c5a306ea22126cac8971b56168c6ca4d5d912e034c01180170302092c46f8d5d1b56165c0ad4d5d86ee0e1c465482b802600144154755824e08a40dd43fd8b46222a1d7c03f26960ff41d7875491bf01b40358dae912f36cc44b48d38a02145a44bc89700de01ac77b908d055a237a44bc89709aa01c4036806b1aba236c6d9855b11ae159c46a845f0cce101c47684d711a536ae3888da49abb034c037806b1b6636ac77182b51ab936ae069806b055a0aa4774866706293576333831520fd203e1ed880e934f0c1c4a549a180e201b40358ef71dae14cc778499f876e421244bc89700e201bc036806b1b66156c4cf8ef71dae3b8c778834d0a6636ac49c499f80da225c0388db30ab60364069806f134245cc39c865f0cca0c54358899f134e357447282ad056a41fa6aec07100de36d48448d5d11ea1a444764db580de01b4319908d0a663f324d3c07100da443487d85331ffd267e4d3867f133d268644b8db30e1a01b4038855b01b201bc33388df0d620ab484690891f9a424429989a1135a1a444d348df8cce1994476867f11bd36ce06c85de9b63064c7684daf9b5e36c40cb818b1d8d36c60368daf00d63b440c38ec89b5f06840cd818f1f0536b614a91d102d9225e44b80d90b161784036806b08b23fe40c78ef4912f168c6d6888b112e227c2b283b722f621ec27b85ee9b5b01bc0368dab86c21c446d4c36706520f226d3c2d90619279613d89e504cd3696037806d06420d9a6cacd95070e0dfc4624d9591120df44424d93855a3baa6aec07100d60aa41568ee4905f204c4174d598eb21fb49e884208143063c05047478e8e0a3a6a5c2cd1a8f0ca41814d45849e337e17d828e99af056c0aa85bb0575335626d87618ec2200a669c645234d334606a86b2998f0f9419b4cbda31e0a6205ac0b1225202d265dc5a703b532ae10e810f02d9328e07a81fd0161327e2868c9b87e61bba528c1a902f127c61798294939f047c2a7817e9393088c0b64957870e0dfc5944839907220da279c4cb07e60cda11fc4f3047e255a4e1c477104504ae09589c3141204b456349c3825204bc528412b945a2a840958bf6937f01bc14d802b01b516ae2d589b3903a07d24bbc6fd0e3925c638b86ee92c3165c8c949578b6e18324a8d1c10e65252638b8558928704ec121493d8b8a16a249bc0af05c924ce0fc878d0a3524c6048809504f60b9a481cfe506923f3a479c8f31e4e121479048f38912122c7f548cf9fc60d3484248c18b16) (ReplayFast.packedGroup 6 0x1c8632f8e2f058a1884378831519260ba4142804f08be162c39085a3153a385c51c4ccb8cee25466738d0b19ee1c0433a85c512a1319e33b8d80964b307c61c8c3d17f2304c61885c5153e4b7438086910e652a3633c8d511b0a270e54f89c30ce9026e526809b03b612541b7c66527ea007c16282850f8e0ba20edc72d27ea0f94253915f0d5e4fd41f982c507e20f94018801f02ba026416e82db05a61cec37887270e461c7c2ac86ef0652076c144c2990ca60dbc71741db8532194c717828903b6332c3c6c12f0466319c557878d03f1026e52686f10e4e120c39785b50936124c04d436f9cb60dbc7374a3986fe0db451c436f8cf2396433b8d511b0a2b9c2e28695025e3eba04dd3f507e60fc435782c522be0dbc04d4a05850a0ba248dc6f10e4e1bbc18188358e220f2a1fcc9bb0b1e302a1c1caf3025e343a144cd7316ee33ec56e8d7d1af21a44183812f1f39076e1be8a8c8137324c9fa8031003e05741f283f307e21abc37882c50e4e0e448af82cf0cca0a14174831501fa077c22f858b0b461c840bc86ef06520e7c41a8e2f013639bc72d81db1cb1026e04d828886df1bc4393870d0ca61bbc194829885132ddc5348383183d076e73b81db05121cc474f409b8136294c1fc8b8f06de321a1fcca0505133eac78a8fa11f2e3b3c7c480e505f202820edcfaf1f323e8c7c58f8d0692076a04dcc39187a30a46188bf91826246c59285c50d22439c87d909122163e041fc84ad0512039404d4ce78d1e1a546854c9f8b8a17246734c0b87e200c437887270e1e158c64f832902ed29362308a4d025616d43338c0b0cc63b8c67cc67907020df45c04c0b9d6e198c72a8cc30cf230446178a9718592a7e281893c952f140c49e8573152d2a76393839f07961bbc1b3811f0a210dee28786ee8257132c23a84e701aa036409582db094e0dec39e851d88a6181a1bdc12b05b6129c39389ed22be118467c837b153a10241fb86791cda39f4198851d06060ec41e589791bf23a3228ec1c7023614742b285670ae6156c698451d8a3a2b542818e65108d2a763938a8193da3b8a1bdc24905b6129c39389ed08120fdc72a8e7306f60f2c4bc8a8086f70fdc72a8e7306620c0c0e381e302360dec54f8c0b15390dee4bc85631dae0dea54ecc0315362a745548a97108d39ce6098c1f187630f42818573127a39968b7851699f30b6c25382c5012e39ca095c72713da0b148af809708c21b2c39e82491cca129c05680350cc604aa62dc11306cd2aae590838918452a6e60c8aab181a3b4462149798a1e05d44bc462587023582095c33105ba33e418183b1079618940958119022625e477186791d2e39b2095c3b11dc619e4736812b024a143c74b412b82de05d42d2812b18b639f2502c5c526f1189672a8625024e046408989791d6e2a7c6018aab14922a6a312c625140a04942878a8198062a02502c16f02ea3bac54f8c03140933e604c81c70b5716ac67c8ee2952f1bec54b4e6589323994174805d0509293604b93f5004e0c2c9fa83e507e61c9c77a86f305a60b743c8849314991e463c884a69deb0b149fa801f050a3bd2790c4ed094d3bde1b68c629deb4fd4013809705d202a406d4ef18d2a41da312cc13154a307c6148c3d0b8a08cc823862520c53bae7748eeb153f300c54f4eeb9dd2300c54e8aa9191a2a6a774cc13183e30ec6468c069dcb03c4a054ee386fa0e045c64e5387122c8a540caa907122a0254bd16b0e390dee5548a8106f62a5a62dcc5b1ca52936253872d14993b5e60186790e2e30446178c1b17ae171411983b720b1300e33c8c11183630b46018ed184663232766c38916413af600f828499f319e47668d0919f22b1c75e8cf29d9b3b3442a8e4c9d9b1e248b688471d930e046a94ec78e7a183275ec849103a220a75dc81d10a916ae75d8e550cf230446178aa10b56306a75dcbf918262a9460f8c3d0b57140c11985c50b55330e33c8c1a847f08fc9294cb3998619fc6594eb79c7a30ea759ce831c5d391672283811d0f0db44a74ccb86fa2d625fdce870ce920265fd8bf88ceb185434a86748e0f202433b8ccb1b320c6c30a8707075139be33c8e6e9ccf399c3974eb1876a32da757c25705a52a162e48567076a08cc5424ead870232da23ec47d10d221ba755c3b5072d37466e88aae9d4713ac2ce86069ad719fc6b54ea1870239ae33c8e6a9d3f19e472d8d2f1d3e04bc33b8ae69d3f29247374d2f8cf219dc6974e9d86da31ea74bce8d1cfa37e61c08ae91bf234c243cc3811b411cd643c87349d270de45eb4e91882e3a3e13e82d29d1b0e046c84e8b86fa2e3a633c36d18cd3a266c5867f1b3d3a1e318883e9d0b0e245934e8397be30f47238c39076a149443e8c570cb230c262bc69118ad39fe73f83811af53a0620482d29cff19e473ec3811add39e66b5867f1af139de33c812a9ce7102c01a4a07825a04bc5034bfb8cee2fea738c3811a2139be33b8d8e9cdb2d5c1c28d069cd719dc6c64e678d8a399631382e895630dec558451d825e1472502c2351409398612e82cc95cb398433f8ae497b30de45ec4a4d8d96195435948118ada293228ec51d1022148c11981f29cc7102c2534e618cee397633c8ae69cb719dc6b6c6791ad91f2e3e587349cb319dc33c8d049caf343c33f8d029cab2fdc33c8bf89ca7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c41f47cf8b7a1c9c379872f058a02bc427809714ee1f3c46f84bf27ea0fc41f98809074a1c7c377484f804e213a571c5cf1562395c39385bd22be11845388e7914ee38e256bc37f14f129de378873b0e5d29c62818e890b8a2a7c41084df103e203443d8831151e15d42b38a4114ee19fc5388d2d157631da53bca771a762aec6414acb8a1a00d2558c37d16d9189604d85cf058a21743128a8d951a0e042de872713da2ac45658ad58cf2341a565c7270cf216f44f6915f08c22afc6b784f11d8e08f44ab8a74957f140c2e28a9f1042137c40f880d10f620c45208c7b151e15d42b38a751a622aee0b98e12956319e46c84a8d858a21741c085bd0e4e27b449ec6791aa5189604d85bd0e4e27b42e786251ce21cd62de915f0e6a0e0428185bd0e4e27b42308d7b1b42171449e882109be207c406887b106229046428a8d151f17c428c8229024e2ae2546c5650aea159c53c89211a7918962de872713da18942e74a2f8cb230ca48ecc410d9a3082432c4bf289520fe3e788df097e13ba28dc503015e16f404b8461107e210c40684df108e071c10881270a360fdc46f84bf27ea009c404447788ee083a404c20f0206036a39ac4f10e7a147628e88de8b9f0b1415b84610b9e217443288091046196433b8c330e6a3102432c09708c22474431840911be1394a254863863e195c592485d8b7a1c9c379872f015e1cf43e884050f9e213e06c93f48fa31bcc05785bd0f210c7e609831f17f11f362de87cc8f9f16f404b8405082e4fd401a80d503ba0844107813704951f364308869101613dc43245cf8e4e02bc2de84611caa09b42e786791c5e30bc4f68c2d0d9a306c2788ec7047a1f061c58a2c8d9b140c2de8a9f1042207c406883110c9173e1368e2f0e4e16f423089ed18760c7c2788ec708ef08f41c58a2e863f30ec61e85bd183e39cc2b98a9f10e20fdc40f812710622172136cc130cf2304204dc09b27f639848af82b708c20c7c0f9826d0d9a173c23b867715f62b2c55f85030636294c57786170cae194c57c8a8f0e2a2ac223bc6770cca1f040e7884f0f9a1f3c3e8886308ee137c42385af1a2a345c27f850510de19d467685651a161c4c2ac47c199920e145a545cf8cf219dc6828ae70b9e32d2366c6cd0cca0dca366c677070235921b9c6790cee3542136c09b063e07cc13683731c9e1994725437383e6457c15b84610f822aec0e7884f0f9a1f4443184df108e16bc2d68d0f1a2613fc36685050b8a33ac67d8587149a1c741b985651519161e2c38ac78e1e156255dc66525a11f0665981cf109e1f4426f88471cad09b604d831f03e6357c33f8d4f0cca18920f9c2b708c2198c0f9867904da1f0464a8d09158e073c42787cf08ee19d4680865b1cd91f0633181f308c20adc33c826d0a061f045758abb0636294c571865b1c99294e30a870117f51f0623082b70cf2173c3338eac84db33cc56a8d55025e3b24650831b056e118432d8b6b1a9a185438086950cea20fc3e0862906720a9431b41f38cc60adc230826d15ae325c6898ac9039e213c3e8847b09be16c44418ceb19f616d439e84f11d8e181c114858914a607ca56bc66304da0adc3338e4b08c2173c9684aa7a2e2211a2e7c1cf108e45c4427426d856e329456b8cf51a9e358c097831b04da1efc9438eaa84db0ce41368b6c863f026c18f86631012026c18f8663056e11842e78bdd10462a9c204861723c60b4a5eec5cf17be304c0e78e82954f19dc6198be1188219d40e7884309be211a411c67718290c7e73082b708c23954553867917ba30445508c2f039e211c411882708ee149433a839b073a0c7c61383b106322f5c38a8362954f2f7c6098aa5154e073c41385251c8d2a9e5ef8c13154a073c4234a4d8cee3442115c50f0069026e1158a4d013620f61c0883c952f15cc633492182e6156a41ec81d0cee3b8a40ec37d17211cd638086950cea18c423b83b10e6918c628186150e0219d441f88430c62137c18c881d108d1a6e54f882308ee19d432c8d96845729342e7822b1011173e5538677154908ae2308a4d01362a5c57a915f090635ac1158677056e310460a85030b9e0e2488a886f10c2202c41e85170cea0fdc6db8c328b9f15942b485771812339c518422b8cee31046108c1512421bec2b985c5153e137c40f887b106235742e785f10bde1a6c1158231281535ae71e8af499cf156c27584090c1e453c22f4c638d224692615c11b03bd2bde32c8b2495eb30fc33b8c3a95e719dc61f4ae586522f6254bc09b149a28e2390c6771d421c82439c4cb0d5d0e0e71783831cb2396c33b8e5d025e39ac33c85731b1e21cc6a843838706395a546c94918c50e0e73c8383151a2b5c57b8a9715e92a36097867f1c72353c4388d8a8707367c6af83831b3a21c654f85030ae621c251cce2f1d423922390c6791855026e526809b01aa12fc3908665081520760e3830288171cec39682c508c2102c2538099147238bc72d8e591cde19dc33c8ae71aa204bc40e4a399c5e395c7448a391ad62a3454f88270a462b940978a9d846607e2546c67f1a9d28e65798d791abe0e0c40ec233153e20740fc440b8932102c502c31514091c8604d84bf08ea03543788a4d0e4e457c230872f0b6a126c24b86650e4121ce4398a9e8e430adc3908e590cbe396c73786771519) (ReplayFast.packedGroup 6 0x1c9c24d8e510e5d18c604580890c6221b2097c9c7117e04bc43f4631992618cc795428982b2026c23081db07f61994438840b07460adc144865910d90e0e1c182898cee0a22205c67713210fee48f83f98cee248a1c1c98b1996265a144c9fd0c6227020edc66302b3056425f849509da0dbc51c4159a2be0b1404d808908c20e0c0ac8a3910e60fec06a93f503b600c400f83f107e60fe40ae891b0dc20ca414c82890ca6273459288b50f1a263a1fdc159147221cc378838322be026c04580890816248424d80c51e723cfc35d83151e5d05661c1915f01361ad4062812b124e4fd40549282818b02e40068001018a022c04484830936125c79a8f391e7a3ccc26e880324864a4c3f2842107f614bc29c8f3b1e3224f40ac82471dfa3ca42f58a07122924f605c8001011602240c081b326963b0a493c84f012e04ac06d45ab870227ca1c1c2c506e618042d58a3908160e0c24d8a048707118449086f1070516ae04d808b0112118433385aa90e327344de89f7116a263c4f9812f10e12486393872e90fb101c46f470781aa4fd2312c233045a299a09ac23320e502b6056884f0b720b1409a80af027e076428fc45911bd04fe04b911705760b541f2813f0069076604b83e50a3e00d40ee8210826b0b1404b884f015a445c0ec841312ce04d220ac38b14f504d60ec85b9082a198c37a8727026910561628097109e02b488b85b908260aec37a87270e461cba0ecc2c50c4a10541628097109e02b488b81d90e0e1c8220ac2c5082a18962c88097109e02b488b85b905760b5431283e527ea00d406a8942882b10542dc86f50e4e1cbc39f8707858a025c42780ad222e258220ac5b90dea1c9c397873d0e0d02b62dc801f082a02b4431d3f5097e129a136c097006a055471941d98b720b141368727123a27b4383919310c6118433c887d026e0cc418183cb03b20e041bf8a7483b304ec0ec487d98062a82383c7270b7227b423087cf0e0d218e427915f0b06218c43e491d8b72007c20a80ad27ea139c253487d82aa21f2431d15f10c521f604b82a307ca00d4431c33112f2208e1e583028f9f1c9c2dc8a808e9f08cc5054707983e2a9411987a51dd11a6e3a785f084db0b14427809706e6445c1b9826c8c4b16e415d84910c1118060ef80d50a4b00c49fa44778b92346a1cbcc1f154a08cc77443738036077a136c5b9026e04544dc41378b72101c8c982a30b32055204dd15f056e118404d85bd015e04dc136851b233a084410782290c0208f40db81a90ab60c6c1b984770a4a19dc1cb45259cb219dc68b8d1519fa195c4a844778cee33da1cbcced191a33f21b9c2b708c22fe464b8cfb19ea33ac88788270a4a0e5c1da8d128637457c05785bd0a364674108820f0c0206a40db855b047a11dc1b98381015e16f428d919d0422049c15b84610f9e1c1c31286770a06208c18d8a530d3635fc32b8d748d37199434d48238cca3322312c6771a92329c3128d208e0f208c28186771b4636046a086570e0e2aba411c6771acd1f3e73786770cf2396c6978cb50c4b0ed4524460182b60074166451b805e0b321b9c38106e618947714373856e146c23086010cca0dcc6d04601a2be11845388e788a3732946af8d611ac60ed41cb852510fa315c33f8d570cae353a23bc2b708c218043e784771046146c71788630cee19d451748638cee310223bc0af0b7a3acc0e384768f9f180457a86258b7a18923e6c031003e056a312c73b1d45180605784610c0238bc57b88230cee2472300c4611c5e218c3328af284db04dc04d826d0c020e049fd86250cc219544048d111932346468683b50d2a3a62312c66715aa3442300ce550cc22ff418fc389163509b604d813704da0e0413680af0c020c7c9fd8e610b7a457c15b84610c4a140c3e786610caa20244328921195e1f346bb49218b8a2a7c7548e691d7e209c31985251d5632fa432c37d1729202637980af0b7a399c3e847cf88c202bc300831f04da16f4312867922be199c6b78abf1b211f3618d8a528c4b0adc23086250cf21f3433086551952356c1da8675124e0e5a3e6d3fb127a32844f683b51d32196c34a8d4c8c4b35a433086791aa909b60578601063e1184312826d0f9a1b363668ecc8f9b09b42818c250cf215cc3e68c2f0caa25dc61b426d8cc609b2312c0af0c020c7c15b84610c4a1f3c33c88090cc2195461189c3186920263338c2c8f9f310c33c8661185d189660b866104d918062de84f11d8e08f4166801d005e46740ad8210863f0c7c1c08ab1056e1184745866706e733146bd83b5153e45c41cb431f815e16f42308bdf187a0ed41b9831f1876072423b4587805e46721b9cc3d18264fec73085bd22be1ce44f6912b1d32196c61883730b9a17146038587183d0dce75486331cd104de04d85cf0c4a0e0409b41438c0204de0a181371cb21f3c5268d14826f050c2e782c50e4e16f442783730de620243e7872f026e19dc1bf8a7c86e7050c39385bd22be11841b985031cde19dc4328a771ada19e42e28a9f1042137c40f880d10f620c45478a410aca15d42b38c7914e6248469748658cf2363241fc40911bd050e0a186018702173a0a1c5bd0e4e2b8c379872f0b9e0b1442787cf10122b5c09bc097047a2ae441f8143026e180401a83e511bd20fe04b88650c11202616280af109e)) (q (ReplayFast.packedGroup 6 0x4ac2dc82a30b9e3a742dc812b0546173c09382bb0dea04a4253809912422474427872708c2195436282e304d209d423a93f500620fcc0aa85830e321bbc18c815906721efc3e1911d22da11ec09b812f10a616a42828d36826f2bf454e8d82825f17342e28d288257104c09540b98136031405c87aa818b026c37a87270c6219e41c080c5062e0f941f88e9b0996035404d812f0b760a8c0a3824b0a3a1f0432a867b17ca2f9c5158beb0b8a08d4778412f8702031474d84cb01aa09241d7867b03e62f9454c8be70caa08cc2e28ef117d5031604d80c5005e00cc9fa84e7026e0b1443e812e826f0e043318734818b026c2dc884f018a247409b80af027e3c8209bc09b012e213c062891d222e16e41c085ab015a09b4311812b0546173c23a93f5006204da136c5b9012e213c48e9117092609b409582a30b9e3a4a136c5b90dea04a404b884f123a445c39384130caa129c15d82a30132159409385cf08ea4fd401883f304da160c38c886f0dde2184433885f0632175c23883a915462a7460e43a9a23a1bec30a869510a60ea431a85350d870e2458e45cf8652212408a83ac892716e42308c2f0d86104c70a40c581360e0436487350b72213c20980c50b9e124c36684a727ea0ca405584748d9b16e420980c50b9e124c25393f5075a02ac0ee91548d93026c1c080b90e691b0e54d8c248c6316cc4964601825221f2285c6ed0a1620f22d5c5b90dea1cf449041d988261f4209fc1d9027d12662e68d248257126409540b98b72104c06285cf094e4fd406a84930162006c09740b58cfa2e7a04dc601016a026c5fc86310de21ce411f80b90d924fd41f883f30b5518c605a809b1a22026c05a838117f1180605a809b062e0fcc1f88bf9070234442d5c49b1ded026e333809a89371bc439383290e221bba249c601058d031637984930d86248204dc0b5018a126c2d58381013619f45db449b8cf2126a23ac09708ea00d41e5833103c9126e05a8e6d018b02d4062849b013619f45cb40c5816a03122acc3f10ab102d633380b48ab3302c2c785588c03186c75740b5816a12467718eb687070e04614423f8e4e44a205ac6670d9a1cf405a88710de61cf449085b70b6a3a6c18b838300620fcc1f2812f05b20b4a05ac6cd047e124405a423f897e22d205ac73d0c0216d47638631109e025c9fa8837003e03d405a8ca301621b6411f83ac8a3b0e2c51a44918d9a1cf442e851d09212176366873d03e614762da84f10a3a02e2366c6630d99214e34a87010e65026e05c885d013602bc13a82e68d9b1b3439a838110a51b3667c891503e61b3433c8c2c8d9b118405c80af0d9a0e2458f4915922a21961c08864922b19e461748b987122caa43cc879187922d62788e9a915b1a1c5cd487f8d0a30a2438c5cf0c624fd2429c6790f552126194883d83be0eb241cc66307f104be0ef812f03d1202633c8bb48fcb1c541b347ab8cfa2f1a3c8c71702e61572306c4f10c191cd633c87348e431804390478d87e2326a364c0d50d91173e019801f0b9d18c606a86308e6b19f45cc47218e421a1c3428bac8e432f0c3448cd88d931ce4318c30d0705180633d86790cfa2eaa2e7c3f307ca0a0416945ab870219ec667449b8cf62f8a248c38107f1076e555838103b50fee18d8d8887f319ec33c8cdc875f19ec5f8439787122c621c1c4bf09961b2a1b9c4bf066d0dbe2e4918086371a1467142898e4e0ca458741f38cf619e45f441db86fa2de20acc36d18e1050e594837517b502e6331809b0172126c095c2e7192204ac097c1df0f5504ae0f281e9065e0dcc14240b9813602e4278873d1d8e181c49086d9075a18042cf82428173026c05c87ab03d102e639389ed0136457c0e3837303be0cc40f283b1079625e404d8461017239fc230809b017200bc09782ff050a0b9c04c812b07020df454840b9872e330c1cb802f025e0bfc14282e7013202e4095c233109204ac1eb412f99220b8a094c727025104ae2eb87da8253125436482e4818b19e45fb40b98cf22a8204dc09b01720314094812b0636264433b898e8257026c05c80c5028604a6094851b233a38644044129858a2172062c0b901360314094831b131a19e44c74129818a050c05c40c5817202bc04d808b011203149fd851b0cce0f248ce8f311e7e3cf4398892b07022802062c0b90136173c54689bd0e6a263a05cc0b9018a198c094809a818b031404d80b9025304ac09440c5813602e409481f3018904ae1fc812f0256102a097c677117104ae045808910aa1e2433b92871c4225ba094c08b0112247c45a898f12d621544298e20818b19e448c40b981361c9c05c85b514ee04ac06284f1025104ae05c85b50e4e1bcc397873d08c2026c53b812b107a0fe2095c08b011226f448f88b5131e3aec42340c5817216d43938a7701360314094c7210b56247a062c0b9109e16d4763812b107102e6393809b08c2120c0ac86230de603142488493097e12549fa8031003e057422d879107f602e4097836f10e102e605c800d011602247998efd1d860ebc0968129115904be3798493092212543938791056e11841d18659070621b2062c1590de6457c04d808b0112118414481db07f61e344398f3f0c621cfc4388921018a1a3c4cb8a01152e04ba318c08901163cfc79a86570c611e360ed81590de6) (q (ReplayFast.packedGroup 6 0x16d47514a67895a35621e1c21f0785033e1a680ce8c9717043254839815e20e2020c5b9008129460898a5094cb1c440624a638066314a530c0652411297e0328dba900f18cc3b38cde8d3b06246ac91590d3a0044001880694b717bc531873694b30c9c1504a5382064aca526c5951bf9290e11985f0947731144374a398b8a45ea18cc09301220c6251bc091012e129251ac17506cd0dee48e837a946705bc1b3479182e61e443768972945f1b7c37081249457075429c8783242232aa511c91f1c8922ee45d90ad07aa415a508c7170abd282e1e48362940f0ed451b48ad8652213a31ac7170c6909b66cd826c8927124c1c088ac940b09544274a0186422c3a4f9c7271bb1276604980950759161e2c382ca8633034418c49b9812e26e24eac72f1bd2083a4e2c23520e526264c4819b030e3b524e1c11b02ed26e61f280348c9712d432549918ce20afa4c6d3f50049262e1f8833692ef1bb4150495182f20d9a38cc6f312a21bcc1bd871892e30a6c427496b999a0ecc6454957a30e0c841b44951864225c24a1c3890716288a05bc18f016d0da61b48360927b1c5448e86ee925b2d041d98b4c924f0edc596431f87020c7a1bdc71706f5248e09e803492430c941938034923b0cac48e491f80de16a248ec32d00691b0e1c086c2916b327c45a491b93aa27142e189ac90cb26542b389ac907b219441e4919a33a084248ac0af09451f2e0b9836087370ed43e5839a92170ed41db8c4691770f3c1e8905291730ecc52148b599d2173467844ef89de29842e68a5a905729942e18a5e8f5701a441544938f56255c24948ad92ae0e24508487f90fe0dd41bb8a2090ff28ec1c38b3e90fb0e2c1bc8389142521e61db83b518a121c62db8a7690cf045c08c86ee90bb0354125483d9172310a41cc5bd094916a603683c906c109b637e8d388287106c136814288370e042d44027802e009c03580710836117a410c1770abd1eae4ab8a328e6b1b848b945cf8e4e0fba243c59f090d0ebe743892487531c0c3e88732870703542f140c58e7616848b940b98e7622ea056c0c501720e0c056883d1add0e0e05c80ad018a0ea46c48383075e02e405680c5075236246c58d031a9e173c1c1461d84ae45f21d4c61d018a02e43d583a90c3a031405c867d071628941c091870e690ea630e80c5017220e41d48820905f0edc3e748218172031430e88390172031430e837918c231ac2e78c7c8f570ca419188388c3b031405680b90f55031606283811041031633c80c5064602b45728c3a882b18746f74041880e0102062c82f0702031209bc1370069031620a8679183e20bc1c580c48fa34b4c29e44158fa2105433c88ac8fa30e044174415875220bc20a885d0fa1218e2bf896890bb173c33c86871779214e1bc8b34882b20bc05684150cf221e220ac853230e19e420a48538cf20de4643482f817202b4410882e909f1c5c8c548498a1a2c3a41ec83d0702306a41ec323017228fc1c58a6690730de41c08bd6905f2f1c33e8d88904302b4406c6870cf22f2a404c2eb18fd1f4634388088e1715dc2b48a5a8e0b1c143858d2a8f9f1c0c28285cd174a1cda3e1c5bd13d918de2e285c91a4113be2e285c914b102b605c866709de02b433b867d178913be33380b90cf202b2145c28b0c6d138e27184ee8a2300cc28847c187da04323dfc55d0abe13342ef47198a1a44b2366c377166d1b2608f817a82b320bc2f840c5947e29a205cc663018a056405c871b0e7d02e6332866301711b162648e9a8c6b143437745cf8b8a140c19185730c6a208443b85cf2312071c1d88e0a8c6b203428c8127054118c6204849e8c2b132419b46018de6185c57845cf8a06242a2d5c40505a516a61bc8389162d14762de801f0156105c134450b865e0792273c1852269124e1be8a2088ef13242f0447580d601b40e1447186620792230c06d00d607021d7c32307530544150436f86de30642e18c0c86df17242e28bfe818b198c06241e9860607a404a83308673024c04a81e886630cbc19880348633092c107420d841a084407a824a84db0db41be8b3e84d3218c25242598a0e3852062c0c50cf619f433b8bae83e7019490d40b9817219f48d141d98a0e160415d41598de608fa09fc56706dd04ae1f28316818b03143408683175903166708689179102e66ce8683179502d628380b8815b02b4341867f178502b66c386871791026e05a809b015a2fb4331887e815b026c05a86630702199c1fd409b816a026c2dc80c50cc6076461d8c290d0e2e6c48e80ad03e604fc095815883e7026c2dc80b517361bd430041d9813602d43e741598546173c5ec413f909e025c28582c5222d04a62e28476818b1bd42dc80c4816b199c05a40c58e72248205cc581158d02d604d86f50e4e18c405a80c5107102d606280b91846026c2dc86f5016a248405681290d8a24da094c5b90dea04a460b8c430b8a2aa4285812b04660aec15184a70aca049c04c85f113b207e205ac0c5016a02e604d80b902b204fc28493f509ce21f209fc0b902b2031433c872701360764057891d0b72213c37a84611aa636446b785c5015a04a417388df027e0cbc12d825903ca1be40e383b10e6e4b7444141598cf2031433187aa826f1c5430f86ee817319e405c405380a603dc05840b9818a026c05c80ad0a16) (ReplayFast.packedGroup 6 0xcc0864aa1842e14cc0b54a9f895a37d254ec4850a2e19c454dc801251e11ba54bc3450d51145e2428516951f02444ec82e6951b03ac270939526952a2e64991a705cd2a065a38a5f00221082467ca8d119d288e5298a2294df0ed41db8c4a94a708d41168a8a9447286c1198a02940b32741d98c68890f16dc11e848691930e0446445198a0215a428c4a018b72104c51b49d9803200ac14249c58e36124a4dbc17906c926b639683189343024404a82e6933f024404a82e49333102451b499593b20f2211cc1eb0471262604a8093136d239e2cb88e692cb16e42098dcb12c9106620c8e8e81670b9c07b80b28cd7186c13a896485b70b6c954449da5b219aa217c42f0abd015e24e8056905705dc017829c8e130df461644ef89de20ac537428b8e120a2a4c3c653197a0d4c3774963a356067c1e2493587e24fd2433c867006924a6192826686f70dec01a491b89a2500a487c21d042a08847e249078a0e1c5c0b9855e8fa3140438192cd0b92159c3e842c18b2a0b02469c5b703bd22f64c683e50049229626886ae913f1afc70348978b760a8a44ac09514a5224e17c8292911712ec71148898b720b02403cf0b1e063c3425d824f07b6201a419c03d1065220601e934a90cb062c0d081a51da921662648cc690af190414d4833856201da418c3df0966108a2c8c5911bf92056046808b1e591f5625884bb1ed51e4e29990d08f0303bc3c941338266006c1a1476f84ba0a623afc11b02f11d5626383eb02191d0641d84230e670034009875e8d6f397c358462f8d0619f435045a9897a12c42f7417b822605ea2d2c1730385145e25584dc89fb248401a8139054111f6280856908fa1462246c32108ff28144b84475829a166415e441f82a246121fec9630e6d0fde37b8a00877716e425343af8a1e157a02ec05d13710ea624a84fc86e30bb4708420984121cba15cc0f105710b2e031936c85030a044d182ca86530d343ea431d89721e72103c4ad02b714cc3ce415581fe01ac3a0414789660f7c2104135844a1e02098c0d300da01ac2cc81c30382051c124411181d201ea030c759269500e601c801500de01b41c0806106f20d9c483406180de0de448383290b5100e601c801500c224940888371129d0446037806d1b520d8201cc111002a00e4037806d075e288c19483668073168c01c411182aa236a01cc0d90bc2236c036806b007207040888131026a055644e8a9b07f904d62b78988826301b403581c1112e2252088c06d00d6070408888950af22622088c06d00d60704038806f0ada262444f8a9b134243dc8468ffd1f4a2a743b7410b8fda45640b34039822200e44d6812711b601b40358023002e21944ca815b155e202c41881c30452246c2f8403981b2178446d8023002e04440ae815b021617244d083fd150201b47fe806f211a060403581c3055a0d340fd820720863df406f80390ed9042e487891b07fa042a088c91b07fa044448d83fd01b2178446d80d300da01ac4d0813502aa22740a3813082ab15bc0c78ffc826b0e044d083fd11b601b4492856d1ffa04d44528147111104d646d81e7228204d2098c2490385044608889aa82170e044d54015802a1c3c030c91b07f9005646d801500c215b408581118702243a085c10b2282236c00a80610af215cc2b28023002e11d40aa8db31125042e00a80610dbe042c46d85790ada15944c381111129042e46d801500c215e42b9871706f224d48ba888a80c3249446d80150aca01b40358061228224a44d5856f03862272030c0150dbe2a5c2b288db150215bc088889c802b2a3c28b885907fa220446d86f900c227fc00a88bd1326140429d881508fe17f4405887b1066234c39b87330be217bc24683b907761adc25882372815005628b8859151e0fdc06c852d0bc20ff446d80d300de00540858599113a092c11a904c82172a3c42c83fd0a2e036429685e1002a042c037806d13fe249446d806b1326169409883b106c104c655687551491042e4ff806f129e0f2c4cf4015951e21641fe851713fe249446d88bd13263a1c28088810df201841a2871513ce107c319862f0e660ea443a887b1016215c27b8aaf02160c742f88131002922f628b8859151e0fdc2cc851710b20ff4492837f11390fde06c852d0bc20ff44ff88db0dbe034c038806f00da0fdc87b908d1ffa264c4cc887b09ee290c45e8111113a092c4e24a8f8a2e21641fe8a9690b3145c46d8859152e1c443878a8f06da243a54bc925135624a638b8e8690b3145c46d852d152e236c2e4871112520db44a945178702216446d8e410e2e145c487485980de01b41c08379120e0d8449483b1147504462dd88588217044408585188be703ac2f94889831e222254ec6331bd9145e2e4892887ef1404038806f00da01ac8468ffd21ee266443a887b101613dc28b85ef07ee135422f45a591b62a5c06c85e113562a044c98023002e22740ad85a5025a3eb24ccc6f90e6e1ccc1a88633129e1c544f3491b91b6246c2e485c513312a6e44f85c911292a66038806f00da3f947e486331fbd2a5e4ff85c913552a3e49c85c912a52a361a583491f99274e0ae81c0922701bc03686eb0dba0d9a46dc91311b524fe38a8da492270e241be837513a6244c6d5893e950314b44c389930ace274a53dc64f053529de8c2828494e3)))) (q (q (ReplayFast.packedGroup 6 0x1ac07e80da87730d141ac8af71df508ee1e88f08825f3c54097852f1e2606c477f821b23d611041a2818100c603741e88f0906b23c0c156937f0eba11a411d852b00160a3211dc0dd01aa034c5958f110bd61b5434084da825f3c54220812f1e2a20a48f0818101ba03542f282411dfe086c2ea8421084e1eac0a383d907b618ac34f8f0f066e3c2c78b912f092e3b1c358412f82e611048f0823b1dfe086c03981c51052060406e8421084e1eac00383db26963c2c3ae8469025e1134788412f8aca086c2f586d50ba217542d1812f0772318a11dc18104522e8c11d824103623c4c2f3852f159e299c3ce842107ea0f84499857a962f023417a924c888301b4254844116522c9458b8f0c964b05cc59285f788863c42220c4451d8202fc066817303020d142208f11095a12ac2588f0d1e1e3c5c21d87551e1618ac327933f1e061d4c15691eb05251106254817308823c3425c85f71e292cb62218f0c96570bb41798f0725e23c1254fc4c50bed111654f8f11088a10e47864a9f80da12ac54f8f0e965305cc594808303892ca65d18b25895a12ac2588f0d1e1e3c5c31f8754962f12cc561d3f31e1d2a7e04b84af09623c5478b80832299258e1f38b428f4301bc6e48dc7106601dc780803704aa00fc01a83e71e15145e077822900d212ac04785171e0e2bbc4b18803249a086c10b82151e2a3bec77e811b0f422a7c40bcf1303664c5a3d0c6bb1e2e30ac40b92ae8a2f03bc1ef84ab00d603f422b8bbb162e3c5459285170432085c10a8f091df63bf40d980931e2645343d08f171006490c0a384230a5a18cc56183591e05145e22b8f0b01fa03bc1ef84ab1652108c92188032662145a594c457177603f458780ef07be01a4255808f0f4220043ff928f0a5611bc34b93111e2d2c9622b8bbb1e1603f407784ab08ba47a4789801b0f42200c9218147040e14b40bc8efa962f115c5dd80ef095617ac26d880324862c5c0a34963a486051c296929b12c6086410b82151e123bec77e8ac3068a0d6478182a9163b0e647828b1b87460f224b1caef00d2023c25580ef0a561ffc22e80ef09563c4c4b187a095df0bac17682f11e0a3c0c78b8ab184ba215a4b1c457177520ae0348f0701e20ac401e807b0ea647848f5882b1e060bb41278af1051a3c5c1a284d109963c547878c65028e0894110852d1df62b0c77e482b9e0e03c4158803d00f61d74234875b0f7a1d4c8f084a912c618ac55f8f1709a2132c78a8f0f011e051c29685390a5e3bec78981b110561d7c1ac8efd1e12087c5584abf9e0e0ac407882f10d76324c18482d11e09258e25480f1246e3c3c2658f170d7611ae23584e0900f05fc77d46159dfe0f54783443989722bbc78a4343879e3c22007c2af1e06117422b8f131e160bb40c982a9069a116c78882070fda1fbc8ac91c302d2003c14642af85fe055478b80fb00d610743208c930536469c22e8f05003a00ac78082e11e260d0c1688efb055e14cc583914d0ab5055658c868b08723bec4038f070c2a06044b18f0305e212ec07d84571e161e743f487ed248649948ac880302aa0d141a5876f1e123c148d582991e0209343b8c2d10ee246820aac06b02d205ac5b8822501263c540aa80db1e22132455f82b892c70bc425d884b0c660d3414987a30f4e45649898dbd02d1201e58c84bb08ae3c2c3ce87ed0fde490c8ac91c31006201c0c089631e060bec319834d052a003c0b4496388ae3c2c58d834506960a7c784865f12c6050a58dc0fb195605ac77e80bb044a024c9ea8f150992130c1e08f0f1e221ad428b480788ae03ec02a91e91e02007440393a90535201e20e8f03054a201a30ac0fb23d2115c7858b190976007c22e8f1308b61e7478892430d7603c440184dd09c2120c56385e70c2a3c5221cc7bb035e37246e384391bc23c1a21ccf1709762c6407d81af08ae3c2c1ed84212486200c35d80f108712c662968b1b16323bea58dc533161d2c6607d81af02f2006c8f44b178a5e2c3e22e8f1290b303ac03d446b8976072c91b842708d63c3c2e588591e291ece17b82bf0f661a8257ec09b15f3132449a4af783160e3257ac3df07ba3c3421f8f0a95e702346e0484b85563b0431787bb88b63c42317c2a90d7603c417d863309762bcc3dd884b0c5e0c22579c6330976490c94d84230026337a578c0f105f60aac4454aef896612b47878f11012e0552575c0cf1df52b9e9bf8ec0939f05fc4e7811d0c8d2b9626486b290b31aec07884ad10b2108c921880309c217946f1485987b2454a235c3df1e1e0f6c7858007001a0bc435d80f1095a01a49e6940b08d211ac241867b0d4218ac3198f0315ca216478a4ae581e21aec27082f10bce3c4c22a8ec1234e0b2c1588f0095c70f4c7844ad787aa3bfa3b3c7ff01de01540d98f13153e1ad41e046a988ae3c2c225845b1e1a1f5431983db0ece0dd435448b3896203ac15a86bb0f624dfa31ec63d1165029e0538212947b099c8c2805902ad154666083b31901151e1db83b5189914fe2a3853f0ddd152e2a58551231d22e645c8a07940e28f24b5c96b1dba063c7e1496b834e36c243cc87912d52b5638b855c958f2afc7d3848b1e212afe24784851e1d2ac617782ca8ec303ac3b08516955706240b54aa98cba2a2a551c4cf15452a9637986f704aa0a12551ca7b0c9e) (q (ReplayFast.packedGroup 6 0x8c014802f1e060bec17682f31e2e3c1c78280c3058e0c2c35740c787923c22061cf0305f23c241e482fb1e2e132c78784cf1e1a0f7c2688f15004624d478882f31e0a0bb478382f91e12031c06181090062006c014839106620e8c77e85a719761e0c3c3807508da3c2c6fd8f01049e0e9c01e84571d8124d617d8f17098a2caa400c4cb27e91ffe2f384af17c611a413084da8e4b3b042f384af17c610f4785933f0eba11a413087248dab01c42f38be3044a088410d8efb1dfa3bfc049811b034e4cfc3ae846917da0fac26394031e0e1b5421984c7007e179c2578a8d0d6a1aec3588f168dab04340bc863f030222cc78b453f80c6179c2578be30a561ffc3928bed04c3120c23c425f8daa37246e3854b1e2a097c130853f1e26179c78b825d1e0a10f4785915f0e9b12c426a8f0f158e2fb433883dd15351b56019810d0eaa2e5c25484cd1e1e3c5c78a86d51e0609747828671088e112c21e8f131d823c2c5dd85e707ba2a6c39246d5899a3c542548447089610f47898ec11e162eec2f383dd007e1c9466a8801054e4a3c780846f04ae1a4e3388f048c7312c425d84b71e223c34787809707c5156e111929300ca2f8c58b8f050ea6002429582f915623c0a1afc3d102023bfa1aec22300ca2f8c0c482bf063a1d4c94991e123f62aac0b2852d001200441038f1715463c3425681cb162e18ac6498f04863b2f8c9a542bf844601945f18001000e000c01e81651e021dfc90891a7262618ac0e58f0d0c9e3c5c103c4b105fa4932088c2ab022101262f5821b1e1a12b4103862b0c663c0c22e91a71e263c0418e80490d221b52103c5eb043608a42e08f0d07b612b45f184d50846490c40186d508ba3c4c304852f063a1a4c39889910e9a3c24046899d1dfa3c142ad83a32379017e04b84c907c2025c26482071e2e0afc77f8f0d1e1637246e38ec106ba18ac3198f03234e4f54780805f19260a7c14d8f05005e220449a835f1df50d762568be30342203a15fcf0d095a2f8c00781011d824f54781863305f62f7a103c4c91e1a3c2c26a83e11d82117c35f835d1dfe040410393d5057e3bec7018f0286bb1afc26483e11d8212b45f18dc91b8e0d74315880f0302062477d806d0a8a4c5c0be801b0062047c31c893c97db2f8c26a8f0f158e12ac26d4bdd81ce068c9a54a97801e3b0478182ad1e0618ac0078ec10976069c54b8d451b7e3c045ee8f04952f1e9c8f593130ea6108c003807c8c0306c4942434389760d0c113822504363c2477d8eff0c0218ac54b46018976180454bc10117c637246e38de1062a06c435a8f130a5e179c89d84268c0318cc7818359053d0d0e5f184bb00d20bdc046852b0ea6180454b86331e06469c780803d068601ea54bc08d05ee12ec300806917c64b6c8e193cd262614ac3a9924b03962e7c21380071df614b49a5834303023c0c54b817c8c0301a45f193cd262614ac3a98dc90c56492c0e58b9f084e001c77d852d269606040bc817d065a047c15986011e024614648499197c601a400784571dfe3c2c10d92488f5b324c14d8f05049a0c4617b8990857f2f8c3158bed1d822fdc78191a7192626fc14d83111e023c1426884c9049a0b3c01e8f171e1e0bdc33882bf0f5a4a4c159807a97ef18ac3198bf186ba3c5a5f6c00f1dfe125c28b8f0f09920f8252fca5f08412fae2998a8097d34cfc7854be7831a3c4a3cbd37f0ea647ec3cb4be5a67e2f825f1c0eb01de2f2a5f0c43d1e152f7e156874697bb0b6470d4bd984c60b325ebc0ed01d22f2e77f800f1d812f26322829a9787063c7604bbd83163bfa5dac77f2626109a5d6c18d161d17568ad816a863b14bc18e85d5174b10dc3f64b9f8a72109a1e9c3d31dfd2e6e16c831087a70f4c7834b99852e0f2a5cbc4cf02192e5617b8f1705d63c1c320888096f311a43bf4b71801e2c6677f823b86b208ea1a1d1a7055f0acc780420782021eba0d7c3590685012602483db01de12b4034880308d2490c103879d08463bec296862b19263c14046825105ee0e9c9e68109168605fa0aac00f15ad04ce1ef842281f70d2c77d400f81f6112c78681551e2e003c9888f06801f10e422b8f0b055e3c0c5778b190f3a003c3f78efb238604cc0d78345189238047804b6d87a63bfa005c009001636b25a5c6bb1dc92d0e10b821916533bec57bc3591e11273e12882f3054e0a3a3b5c0fd1d8200f40828f1101ba37246e380cd095612b425784b11e1e3c3478a8f170aa61d544e7864f068a0acc3b58f02910303f476081011dfe041478880dd15ee3c0c4408b250535220606e80fd1d82040477f8af71e0622047868b29053522060808eff01fa3b040c48217011a018c0828f1101ba035434e8539110214b478a87530eba14ac23482f71e2e0d7435a8b3fa87e1782594c0dd01fa3b040808eff0066062410b806301aa043429688810ea64a4c8fd8b1702d63c241a283ca964b37246e384ab095a12bc7878f0d1e2a152c3aa4af7842e0bcc050482b830206240bb8efa8ee30bac3b848078a5a14e440347f5844a088410d8efb1dfa3bfc3fa882b1d81299e22e8ec0926747848fd8829068a0d6477d818f02d520a619e819d1e1a1eae31584268d3f0d141ac8cab1df5174625793048af702847814497812e3c3c22d8f11089b112c28b8f0c87eb18ac35f86b087c3) (ReplayFast.packedGroup 6 0x424011802901b60f8406e81011d823bfc0c4821702ca29848ac800100c10476014802301b6019c77d802f1b92371c1128217043a3c5477f8efd104a04842fa829a823729ec78b40fb80ce03ea03ac44b1e19019e03a80670a4a3c3a073c00f11163b02033c11f1e2e12dc014802300ea036c06e81d11e12178c781806702363bf4045811d018604241188f0d01ce05d48b183cd1e2a0e4411091dd1975039e1188f0d023e3c5c25b80e70052008c03a80db01ba074478485e31e06046c77e80c3021200c4086862b03ae093a118c11f1e2e178c78186330461047e0738029004601d406d80dd03a23c242f18f03023e047406180311b92371c35986af0c56191c35a8f0d04623c3c19b848309ea0f2c7888345095a13743ba82928463039c014802300ea036c06e85e31e06046c77e80c309661d0410a8eff001e1d1c76041d780ce022c11087570e860d143c283cd072232ea073c5e31e06039c786844b056d039e01480750bc63c0c0738f1710963c1c1f082b681cf047408f80751b92371c2f18f030c7a1ac435f82a91e0d01d62f18f0300ce046c77e808b018612a407381d71e0a08c403a8f0d058e3c1435482b680eb08c42f18f0301ce075c78284a900ce046c77e808b0186133426384cf1e2a3c3c78b82210b4e4f3403a86c715ea0ade1568ec08463178c78180e703ae3c14254806702363bf404580c3056e3c3426684c7099e3c547878f170442169c33893cd00ea08c215bc5e31e06039c0eb8f050952019c08d8efd0116030c15b82c79e2e13442658f151e1e08842d383df279a01d43378472856f094c254811b1dfa030c66f86330f4e2bcc9898221056e3c541ef824589923c3a073c5e31e06046c77e8be303da3c4478b84c1098612fc7868f151e1e18cc2d382451d8203a40738f071dfe1804789852f152e34740b884e91c3909165f187ba83af12a42f18f0302363bf406181d70442085478a8eff09a213340078f171e1a3b043198bde83af12a406a85e31e06019c08d8efd01160474061874325b649343c291c32486075c78b8245098e13247868633056e004c66f884b1e0e00bc16682c705b20cfc04d8314856f12a4211424582363bf404580c30952178c78180670e861e140eb8f17249a490c084802f1e1e0b341c88cbb1e2a13347868633026508c6254847307be0f745f08f0c83af042401784d109963c5478783a71975074608d8efd023a042401783b103ae09143c281d109a2132c1188f1483a3075c08f811d1b92371c31e803103ae07b408d8efd0116030c10f85e31e06019c08e811f0052008c06d82b725b64c7c1d8802f06063c1412987450cfa0742118cf0f19760e5411842b7856e3c5425a82c390023c3a15bcdc91b8e0adc78684ad1e220b0c2598f0e85871ac427a84fb09e61bbc2aa85e0856f154c5cb424583ae07b408d8efd043e178c78180670116047c08e80c31b92371c3a182451e2a0adc25684ab1e1a3c3c2a986470ea90ade0eb811b1dfa087c04580c30bc63c0c03381ed0e8600a401184a901b6091478a8f1117461d2c1e94245895e12e42fb8f0c83db008c01480dd17c6036c2628f1083af046c77e821f0762178c781811d0212008c014802f1e2e07b406e8be301b63c4426084c3097e3c3478a8f0f0e62169c122852f1e26075c3fc86c104630c0c78241d797c63c442618f15097e3c3c2d380bf0f0a10dc0eb85d303ce17941188e311dfd09166378ba50d7107b678b811b1dfa087c2f18f0300ce022c06181ed05864b6c3a1924d238610dc92182b70a5a0f0c78686330852004c12243c38a5a046c77e821f004600a42a985491e2a3c4c39886b918ba169c7888f0f09c611e215bc11b1dfa022c061821f0bc63c0c03382c3279a01d496d91c307863c5415b86331e1a1d542218f0f087a3c442d3846d1e150ade1d885e31e06047408d802f06063c144f88345056d0f0e2f18f0300ce046c77e808b0186087c161924d24864b6c8e180310f723c343198349052b1e6414a42c3823a046c25e84bb096e3c547868f0f22c61d520f6cf170c5607b438a82b782363bf41d885e31e060474061802f06063c141a482b683db18ac78b811b1dfa087c1d885e31e06019c08f811d018600c400d802f1b92371c377861706063c140f68253072a0f0c3a282c3059e19c478785f915e60a0c780915304d63c543988cb88bf300c40118029095212c419b84e31e210f0e04580c324ca4c1c25d84b71e1a457c787430386060b3215bc21f0762019c04582b7072a27c40f68c4f0f464a6c995924d0d320f0a2f1cdc91b8e178c0b783591e120f3c1e88f071bc23bfa2fac6490ca21bba2f1c02f05310e9e1c882cc866300bc14d416d8c8a0a72061c0c3005e0a6406183a71e2e0bdc7828e6105fa3c241d18efd006200a4011801b06620e44084834506b23bec092816d1e1a37dc8af8f151e1e32ec3c19211071a0ee40c78bca82db00c401480230036030c1d38f1705ee3c14730833105fa3c241d18359024a0bc47838deb05b20cfc0b68f0f27ea2bf472f416d806200a4011801b01860e9c78b82f71e0a398419882fd1e120e8c1ac81250a1e3bec1a28efd019204246e48dc70d2e3c542ee816d0a663c4c2fc85f50e5d05b62f1816c8d2f169c29c86a50d2e347a2f1d15b028d0e9e061802f10ad093e2f18f148187))) (q (ReplayFast.packedGroup 6 0xac12f83e31e21030e25b80c31925039e1748abc81874784315864502663c3205fc3b107be01a4294852723c24a9425b808f0d8219c405f8bd7158a14ac78091a7235618ac1ac86a708523bec10e87ce817f12dc1ef91e11e0e02fc3158422817f4a948d3829f0f5a3c041ac82cf1df622041864067820a4aca030cec1017e032c066806700c201e604b8f0f09662cb2033c06f0af5018689092ae801700c40308f0d001612a425c84b3095a3c547878f11066e13ac6f1400b82363bf40338efb01860424011802900163c540f680e71e2e093c26880db01f63c445d1807901fe3bfc7838ec10312373a07dc00b1e2a039c78b824f01f607b40338efb018604240918eff042e08c2091c26101ce3c5c127800b1e2a03ec0f681231e06018478680671df6019406180230052003c48d8ec11e0e1e2c14987ef2626470c3ae811102c64dfa149c0611e1a048c78180290046039c78b800b1e2a246c7838261001e3b041b8862b03da051c5728f0e84c3039c78b81231e06002c78a80230052098477f800f12363b041558f0684c3039c78b824f00163c5407d81ed00c23c340338efb0186042410b869d168e2eb476040e780163c5407d81ed02363bf40308f0d00ce3bec06181090036008c01482611e0e01e478880e71dfe085c34e8ec107c203f426491e91e1e06040478b4681cf039c0058f150046098478381ed02463c0c06180611e1a18cc014800f2806040476084c928860c5463682a71e1e1ad43f78f0108c60b6434986a081cf002c78a80611e1a048c781863301f607b40338efb0186071c10b80e71dfd09860308f0d02463c0c319800b1e2a03ec0f680671df6030c01180291096071c10b8eff001e206c7608af11e2107b60058f1501f6018478680671df614cc789852d02463c0c0058f15018607b410b8eff001e04847608f17055a222a0f6c0671df6048c781834d00c23c340338efb0a663c4c296800b1e2a030c08481ed1e2e093c0908bbd14c108860028a6683db048c78180611e1a019c77d8065018618cc0f6924d24864a6c14a41ed80163c540118029011e3c3c264838301b5075e0c08221174d04960c7937e8247046c77e81230062006c0118029005e37246e38299053618ec49e412189a231ca07dc023005203745f180db09863c42005c02f00163c0c07d8345053103ee0058f0301f6019c77d822500c23c3429c811b1dfa030c0848121251a023478283a31cc10486017812481f7002c781802f1e1203ec0908125824a0746315829a82433c240308f0d0212019c77d80fb026a1dfc989800b1e06089429c811b1dfa0484061802f251a0034214862b049e0a7478b89730e6226ba050c62b1b69002e0e880611e1a028478b863300ce3bec112853901860424092800b251902860508f0700ce3bec11280611e1a14e408d8efd018604240f6824f168e4a340eb8181068a0d4477f8f0902020f140ee8242849f00c404782c283af07b40338efb044a018478685390186042411840a180ce3bec11280611e1a14e4061810917ae0284760800f1dfe075c118c18b168d075e017808d1e0a0b3408d8efd07462b8a050cbd700ce3bec06182250141071e41d87330851046e0eb81c71e2e046c78180671df60874061802903da08c41f080a11d8108c60e38f1700ce3bec10e808b00c23c3403280c30952132c26893cd1e1e3c5498983df0a7210820ebc0671df6046c781834d1e0e046c78180611e1a019c77d80230052075c25484ad0872036c5d18ec10cda3bfa0ebcf0717ae071c78b80671df6087404580611e1a030c084802300524a3429685390a663c5478984d1229a2a7c639845d020d071e0308f0d02363c0c31980671df6071c1a68124838f019c77d811b1e060d340308f0d0976019c77d821d0186022c03293cd26264b6c8e1811b1e0618cc14a412580c23c340338efb0212008c01480dd17c6036c78884c3097e3c543528f0e82370cc40e380611e1a019c0118029005e075c08d8f0705320d1419681250a1e08c425484b901b60e0c78a423180ce3bec10e808b01860424530921903162f2a08dc02f0532022c0338efb043a030c08d81d700ca018478687c71e2212b43a1915902120d1434f83b914c204d42998eff03023c547898101044317ec12541d78c56018478680671df604240118029005e03745f180db1e22130c25f82991e2a3c3c1a286a48237019c0e38a2f005e0a64196836480c3046c03086451e050746033834d1df501860338efb069a01820b4c2ad1e05047e35a86bb17e1047601f8be30ec213741308f0e823701841a280671df600bc14e834d1e0501860338efb0186042403084a9099a131c2608f151e1e3c44112808f17c64a3429880bb888e3c4a030c067017645643ac844b1d82047478180611e0e07445eb8be480c300bc0308639023504762258ec1017645643ac877d2386030c088811d1e0e02fc030411d80ce111c21e8ba717d10016002807a82230aac0888005800a0a3205dc0671df6047c05d80cb044a085c10e80611e2a3bfc77e8f07001e04840918ec1023a3c0c155816903ae17da0b4c0671df604242968543174e05a20ebc0611e0e030c0188dc91b8e0434315864705263c5c3d386bb08d22cfa08fc0671df604240b2811f178507462238ba6823f003c2248be71dfd01860338efb0186) (q (ReplayFast.packedGroup 6 0x914782824b1e1600fc165808f1e1e131c929424b800a10f4786424582aa017c05d8f0305da003c7608bd700c60234926800f1d82017c05d8f03055606c4788929304623c2c0028f0d0876047a118c03f10b1072e10b8efe836300145964155800a3c342fb81551e2a00147868071096212ac78b8f0f012e45320aac0051e1a01c425784b51e224854787411d836205e205fc63300cd00160028f1100be02ec78182ed001e3b041558bd71116019e0338f16800b02ec781800f1d82017c15582ed095a2f5c3a3862b15e23c5c20e80050d6502ee037805f001e3b0405d8f11242a3c3c08e8f0d056a02fa08ec0bb0bed02fe05d8f1100de02fc78a84c324a6036c7828067052502fe259808f01763c4402f8bd7001e3b040338f1705e202fc92582cb0c5600f48d38f00817f003c760800b049e089c1128f091df602fc0bb87530ed102ee02f800f1d8202ec786811d0c56190478b82f10d76055415a8bd7001e3b0442c8037000e00fc01e81cb1e163c043f7862704aa1ef414182cf0611055635d84ad001e3b045eb87530eba4784234846a823b02ec786805f05fe003c76091a71e0200f415888590eb61ef455f829b04be26fa024c2eb009102ee02f8bd7001e3b043228cd3021a3c0478a803d056212bc08e8f170d76055405d411d8c8a133c4df405f801e3b04783811d048a3c4402f8f030c8a08c202fc00f1d820ab4783811d00e2017c1258f0104c23c146df879f24ca094c561824b1e0209847828f0700be36fc3cf926504a6047403880db11d218fc149cf170ce223aa129c2531e0e047426384cf1e1e3c5c993831084c309147888f07023a01c40078ec124a62e6c6f984c70d6a3c2c787803f0ec1092e1228f111e0e0474038805f001e3b04125875323d6273c6a28f051e2e133c929424b801e3b0401e8858848b3c1c221811da6ae0474786805f001e3b047888be3095a092c78792372486200c1308f05012a4f5478183150d6a1afc26e8f1717760bec1228df3054e3c02130c24b1e1e3c34788811d04c23c0c9d489be84c3017c0078ec1246e1fbc8e182ad1b7d092e18a811d012e4f547818f111e1a003c76086bf04963c5a08ecf0d00be510c98887c7062a3c5c78886b5023a2aa4781411d859e12a40078ec105f609141538f0105b23c141a182530239092e17d82ad048b003c7608be31115088600782b6823b1ecc78a86710489017e02f8f0326223c5c319811d1e1906ce4158efe82ab179c3d88858823b017c78193111e2e0bec2218447087a3c44785811d00e2494c7828f1327e63c442588be3001e3b047878ac70e9a0f7433885e50bda11bc77f87f704964a4c0c0933e823b13342638f151e1e023c21e8f0b088e3c4c0078ec10daa14fa03ac4510eb5017e31589bf1516510a024c2d10611003e03a80491e0e2bbc0aa8efb08b63c440078eff17c62c3c006c4ad042e0634299805f001a2a0202fc18d023901260078eff092e017c0248f1680bf116c788800f1dfe112c1108f0d0a2e3c3a024c4571e16116c788800f1dfe112c78680490a2e3c5402f8f0e82ab1eec0d981551e0e115c14982611e2a154c02f4293801e3bfc2268f0e84c30554783800f1dfe125c1108f170896115c785800f00923bfa110c4cb07c106ce0078eff001605fc0bc844503663c4c225845b1e1a3c4411081551e0e115c5b88f0b1e060f6c1308f150c1214bc5b08421054a47843b38f0084c3116c788800f08963c3477f85171e1e0554783845700bd08860078eff001617ac2f688171e29047610b853314bd0426256877a800b3c3478182ed00d22f8c254800b0c5e3c5c26584d11e1e3c5404783df000a4b6c295924d23861d4c9218421100e14bc1a282211e250016005821b044a3bfc77d800f02123b040a387ef2626470c3ae937f000a060408e425f85fe3c5c2658f0f09a23c541ef808f049a01a45f184a900160a1c12a825d1e023c1417582d104be4b6c9268809263e490c5628421084619cc40385370a6a14e41d58efb07262bda12fc7f5049f08941138b28846308c4267825f179108c60b189be821b13346e48dc7046204342a5829a846300cc14d41ed85663c0432091a682c7040477f81a1053e469c780803d02023bfc0828f1100c603745a182b300ee4a4c14d8c93164a3c1458b88811651056e12687711e0904ce01e80dd17ba01ec77f82b102023c1a091c00b0a5a14cc77d835902fd047e15582ed17ae002c949929b26fe04440c08ba7023b0d140bb40cf9e1600fc155811f0ec23c3c03ec75d08d20aac3aa843d1e161ffc78a85531df6047c06780cb023901e69298f0480cf019c7838bd70d7a131422d844308b2113c7608f0d1e263c2c15a81a726fe0f6c3a991e123d6048c08181331e0601e47828095112a1ebc03e8efb0196056a03cc103098a002c1cc8329068a3bec0bf87af0a5a01e421041338c821ab2091c0670c29046e0d3937e80fb01ac0368aeb1d81019e08d863f1e1a1904781845b1d8218ac22c844f1e263c2c01f83db034e0ab4701807d1df61d4c03691e100ce01e4211411b898a5042084c00b0a5a14bc0bc81b11e2503ee031819d19fe3c14780808d05ea00f48fc40c385320d6477d818f17923c3414d862b0c823c5c31c880f17c61f1c78840bfa54a1a2c0618f050ce202fc786864519a63c045628f070536) (ReplayFast.packedGroup 6 0x3b0402f803d00f1017e0038efb1e12088c0078ec100c6001406e922100bb004c78480071df60014069800f1d82002c046808f000200247828f0f00be3c0412b805d1e16028403d875323f6063c3f840a1801e3b0415582991e0501ee00280dd001e3b04005823100ee2e8c0d9405f9e12003c76080071df6063c0078ec10012001c77d8223000a03741a580be8027001c77d8f090446001406e80d3001e3b04005834500263c0c02f808d011e00247828f0f04ba0284785805d1e0201ec7888ba3020a3bfc7838189017d01ee005808d1e0a09740478f0f000a034c02e8f01001200041a280071df6088c06e800f1d82135405d8f07020e02fc5d3807b0ea647ec4e4852d08763c3409a8f150bf611da03dc00f1d820ac400280dd00f502fe0b291cd106502ee0038efb000a003c76081011dfe06240dd82b3110d028602f800900020d140038efb0446001406e800f1d82028478381011dfe0624647934a8143017c00480071df6088c00280a117462db2050c345000e3bec0078ec1014247ec0c781648143003c7608753056a08c202fc05f000a3c445d1810507a5017e0038efb0446003c760834500be4864783407d84aa258a02fc005001e3b040038efb068a04041ae8efe807f00fc2958a610ea6000c9a5403f800a001c77d80dd001e3b0404680091e0a05946f991591e161d6499f4013800e0a1c1b04007800a003c760800702023bfc0d080a11e06003c76082ad01423c0c01f807d02e60d1402f91eb000a001c0808eff020a3c4406e800f1d82018c009888707324a4c78280bb017e3c2410c8893040e18ac6688f16817f00fc0b98005000e040477f83a31346082c24988b7144502ee0508f0300be47ac03e834507323c140038c551e0203cc06340a180fa00140038101163101f6003803f000a003c760807d1e06058c38980a080fb002c0bb8005000e040401f800f00fa017c8f08005000e0414788803f0a5a12b46368147084e3c5c787862b113d028602f91e1000a001c01f852d001e3b046e48dc702c646ac3158f01197a0a642a7824d1e1a1dac213407d838a1524786405f800a001c01f800f1d8237246e3805f1e06058c389807d1e2615048c78299000a001c0808eff00be08ec781407d807e00140078ec1000e017c78181630e261d4c0808eff01ba034c068800b1b92371c0d18133267e3c0478591ab04aa0d5c4b1405f8ea6003c76082ad0027001400381011dfe03740078ec103424dfa003c03f000e3c342a98f150a923c4c0078ec11e0e017c78182ab000a037408f880300263c4425785e709b6138421e8bbb0d763c2c7878f17046218fc03e40139e0e00140818ad6800f3c1c02f8f0305da003c76082ab007e14b4003875323c247ac05080bf051e004c21240a1807e14b4003875323c23c1c02f8f0305da003c76082ab23d63c44256842100260a341a2834907963c22003c00f1d823c1c02f8f030556001406e800b000e1da40bb4007801e3b04783805f1e060aac01f852d000a03741a280071e2a151408d400785da003c76082ab000a12e4050821b1dfe2e8c42c8111000e1f7c3d340a1800a03740078ec100c6071c05f8f110f16000442c405f9e0e002c02f81af02ed017e01f8dc91b8e05cc02f8f0d0a9e155c8c7816c80bf00fc0b981811e0e001406e800f1d82017c3a9883300f346ac780405fa3c200fc0b981811e0e14b402f8f15097201e417882eb1e2e20a47824079801e3b0478382b5254a01e478480a10c56469c0ce829d02b63c02050c4b923c2109a03cc4b923c2001406e800f1d82018c113852b014203ea02fc03f0a5a0014007800b1b92371c2a685550fd6463c5d1829d095a1eaa01fc00b02fe017c783803f035e3c0a01fc05f1e0e00fc786800b02fe05e40c0800501ba03540078ec1055601e405f810704824dfc3a985e1025d01e602f8f0705da003c76082ab007e3c34005817f02f2110400280dd0e8d017e01f8f0d001605fc0bc844103020d1400280dd001e3b0402f8f0906b23c0c156937f0ea647ac148800501aa18cc1fa8f1680bf0d7c002403f888e002c0bc8005001e00fc5d181c4807f002c0bc8005001e00fc03c8f06807f017c78b800f1d823c4c26a800b02f2060400280dd01aa0bfc0838241056a4dfc3ae8469007e10f4785863f0eaa2fb202fcf130176017c78340bb801e002c0bc800500f304040e2405f801e3b0426a800b02f2060400280d505fe041c12088b3007f179c2f08f14800b003c760800b00be001478681b11e2200fc03c84cd099e3c5478b821b044a3bfc77d80bb019e047478985e7116502ee01f80051e1a01e42668f15044a3bec0078ec1001606040d381790a923c4a03cc03f001e3b0403c8efb044a085c78a8eff03ae0014786800f1d8202ec78180791df601c49298f0502aa1d4c8f5832880f3033c0028f0d00e2017c05d8f03001e3b04155800b02fe05e41a2818102aa1d4c8f5839900f105560078ec100be02ec78182ab17ae4dfa08dc11b1e25033e0028f0d086600fc0d88f11000a3c340078ec100be02ec78182ab17ae055477d82251e2a150c7898ba726fe10f4067415583623c440aa80051e1a02ec781805f17ae003c76085490aa63c4c78a81a70bce1c9408f8f0f1006136c21e8bba807f05540028f0d00e2017c05d8f0305da003c76082ab17ae))))) (q (q (q (ReplayFast.packedGroup 6 0xa063848b8084a70a0433f825285030a0450f837f164d0a061be8387146109b61c0839684c331e433c8c82838b071456e822d14d1097e5358233141909769b1856284a7094c591837f1439094e1c3837d1459094637086d90dce1bb45ec414b8276052c01a41d1842a0742073c71301cd093e25c8b9e801b03bc006424d831a2a82125c4b1057105de2cc817680fb13e403e4245895a1e7211dc2dd0c3908e62dc88e6846f06ac3bc42318b06241a113c4bf0751088e037925283db1c6c0f642218e7629c20fdc1fb01e503e6044881480af03e402b421b805a298a10cc3eb0ab107b637d826c83c321f443f40f581ea374a0ebc0590fb107460708238814f0e8c8ce8587022a029a0e5c6df1c19071e2da84eb0c61071611a874e8363053401f41778296103c15e416982d230e40d88c3b0cfe05da0ddc17914ca05fa0d9c401057506c638d8490835f184c14541778cca30a20a3c14713d105b639e85b50c1905a6333849082c72ddc1c48d7a82b713f40a4918482ab187c16641478c0e139c30541378abe044c410413593360d9a099c73504cd04be1908718824b0284091d1850f9205240e641218a02159c38185c9259a1f440908a4914b621dc03f82370bfa1dfc29d8469095a1372090c5671559047e56a894902ea2f4a08ed18910ea078440f918c800712dc001411b91e63fa200ec01d005e055a088c06305560bb48fc410d8c4619a2083c1191595041619083f7026d040e435827b05a503ee835848b1e8d03ce08a81de81cf163423240cf8766444c3a883d6803700bc00d828281970fcc18b40c78e7a4492061c921067d0306190826712e609e40ba8034817705cc2c480a1052e1f2405d850d086a157a05dc0bb017f016402781c0817700d409c8a7681430c84427407d8482183a03cc56b00f215dc2bc8ce880f315ac03c8d2880f713ac8a140798ad615d467740778b863502033cd490c6e359a030c06114da295c2b38a5c80c301843858a4e80c315cc408405f948a291c2b98a4a80bb01bc03e404990ca25aa01fc58312d100de2038888802709e40a9833e801f03e4058400b940e0edc45c40078b4e1a8a002c49513d6007c1b9400387ba2e4a000c003068a004c78180071df6000400291ab1e022e543b78f048007003c01f8001000a000c783810705e2019a001c0131e0600040038efb000a034c068800f1d82002c6e48dc702c6017c78480031e0a2e5417b8f011e2e46ac12a864d06a60122001c05f1e12004c7818003000e3bec0078ec1007e3bfc0c4800501ba002c12e805d1dfa1db401b803d1e020b64140405f800a041478880131e06000c0038efb001e3b0401f8eff0312000406680c901ba0bf415f8f1700ee1d4c2ad8d9480bb0e8c8ce401380020be41798f091e0a004c58d8efc8027001c77d80050006003c760803f1dfe062406e87968007003c76081690002003c76080031e120bf40f68f168007003c760800300260aba01fc001000a003c76081011e0e0bb41778f031e1200fc00182b100263c0201fc001000a040478382ef1e120bac78282f11e2e0bb478180cd0192001c77d800f1d8200fc786805d0ea624cc29681230a723c4c0908f1480bb00140078ec1000e3bec06e8124807f00041778f0905d63c141788f1705da3c0c06680c9000e3bec00280dd01aa03440078ec1001637246e3864f067a0d4c1ad87c1031e14b43d089330ea500060038efb000a03740078ec10002032c01f805d174500fe000800f00be0014083803f1659017e00080cb000e3bec00280dd001e3b040828f1100bb15ec01f8f0d095e12c478a8f170c9e043201fc0071df6003c25684bb09723c4478b80611e29004e002825505361c5406980d1001e3b040058dc91b8e0d4c4b182b51e16030c7834001800a034c068800f1d82002c6e48dc7002600fc781800100060d4c1ad82b505663c1c7808255009301f40618f0a80070a645cc829e8003001c77d800f1d82063c0038efb0006072c001807b0eb61ef43a991e1000e3bec10e8efd002600fc781800100ba3c1c0028ba300be0d4c1ad80791e1a028478080491e0a09740734049800a037402486b50d762bb478b40a1800a2e8c06980d1001637246e3825500fa3c2c0e8810880f300140038efb044a3c5410e8efd1b92371c08688250be9017e001807b0ea64a940038efb043a3bf4009803f1e06000402e8f0710823c1403c82510ee1000e009803f1e0600040038efb000a03740078ec100c647e4001803d14c23c04004c345235500060038efb000a03740078ec1011a022c060800100123c1477e807707461d4c8fd91d902c900fe0078ec1000e3bec0c782210026001c77d805f007e087477e807b0ea647ac1e58345163901ee00280dd001e2b9a01fc221007e001202fc0071df6001406e800f1d82023404580c11e0a3bf46e691ce80bb001c77d800502023bfc10b803f81ba003c760806323ed004e0038efb000a03740078ec100c63c24111805d1e0e040477f818900263c0c1a887d3007e3c02009c05d1e0e004c784800f1d8246ac780803d000a001c77d81011dfe06240828f1104460374031876f1e0a2c5c949831c80bb004c0078ec100ba0ac415580a11e020954781405d800a03740078ec100c6001c77d8f0904460174926929b0a561d4c02f8f0306a2044202fc013001e) (ReplayFast.packedGroup 6 0x79e0f3903120560f7425880dd202640c481586bb01e22a720f3c4b100ca022c10e810f056229840efc0ef20a1011625880a304aa013c32c8285000e051409c81cd059e18ec32e86430c56112c22d8083030211740da805f02c2019422b8aa500d602549708b9b0ede08ec15c834502b60d5c25083d918b20d0c2f281d508460114045821d021e0ac453080e51ebd011606e903120563cd4078804483ab1fb4921915910060e3412580dc81ff028c12a804f234e1964142833b000e051409c81cd059e18ec32e86430c56112c22d8083030211740da805f02c2115c552806b01fe02549708b9b0ede08ec15c834502b60d5c1ec8c59044612a40b384230fda45641c6903d049a40220b3c2bd21a90596816901f1e72206481c40ff8c56077c07f8167043a05920b3d03d202a40cc8168e290a6612ec377842715f21fa40b3903882cb043c0ea90a121aa3a943778af921d2000c3fb9211001205920eac4bb021614cc75a90dd21521bbc1ed8af9084643f43f48167a51e000a085cbb502cd03fe879910721be40fc19e85331c12043c08540dda03a0b2c80140a7839e1f3a02ac9890791001e8d5804f23d2469c38a80ff01ba0354068834501460dac02a845d036a017c0b08457154a0954035844b0cbe196431d864100f20734142833b06ca029c4c382b9222e0fc41ec821b03ce001c1c18608800f190431585db00c212841728e6107220e8c19e800706b2023c1bd81d522120dcc878437ba1ca435c1b9c2f100d10d668759103145640ea0eac065090a075441890f905e20d620eac7e92486479c40181d504964112003d0b52162430485d90bd2042121400342bd80ca42cc7b590e920ce0bc425b8217103101e638b855f1b721b9437680788147095415e829a808b0114255848909b64bfc0514371811a02240478f5486bf03940778f488547445c151435d87b601a203cc63506f5018603c806086230c4482a42bd809e196412a865f14ee0af21a8c3510a660b4429890b721e61aec87d435180ca0d6429c9107208644341a890c086b343c481a90f9216a0d4604582b0857b0c3415e837906ea19e45c642bd857a0c0e33c8c84857b0e2433c8b3a848b14cc12241ab8d1a2e3a034c0690976491a0adc71502b5017e12a805f0535058e0a582bc82b70c841b240a587a20f547e9405fa35606ac12a804f0cb20a1402f864306420d9453b814d036a0734320863b0cbe197422e844b08b6115c552806b014a0d4404882df05ba056c115919502360d641818fd71f763f642f6816286070f547e08fc306063f1a1acc35906ba0d7c1ea8fc686bf19c47fa83031fe50d761ea8fb886b33f447ed86711fa90d5e04b835686a346ac12a804f0cb20a1422d805f08ae01ac1a884a1094e025c39583578236056a1a8c255009e2a9422b805f08b6112c22e86430cba196431d8641039a0a140d591ab14ee06d405291ab03560d0c02f434b9cc20b921a1c255009e1964142918714ee0534321832106ca197c32e8aa50e7e46542df872e814b0c848c380830c0a1bbc0f183c1059e267c05240e381220b92052c6050bca461c315818100d6056c06d83d9023612a43eb804b014a038c7e08ffb1fae3fbc7f58fb31e4e01a4022874881c7038c07280ef1e35038e1a884db1006201492183bd084607447f38f2301c63fb2115c0e70a1a08aa0d5c255009e196402f81ab14ee0a62186c30d18f60e2459c430d86f20dd45c041ef83de0dd41c48ab283df2a0c1bc8a9080bf013c552825500aa46ac8f4836b01a2469c38a805f06ae196431d81cd061a029c0bc88490571017e8d3865f00bd046e1f883f6814f4b8417240a591e6046c0528f2480bf46ac02791e9234e1c54068836b00aa3124552825500d6017c32c81cd050a0c841a18365022a07bc01a821b0406029c172405fa34e190422591ab009e47a48d387150c5603fc06e836b00aa312422b8aa504aa01ac32c81cd050a0b3c190918506ca46541a583d910920fdc10d850907e2079c46f820f08ba16dc1ac805f11e6046c052c48f1fe5017e052805f1fee0c741a8405f80f2017a1accf1b07aa3c7a1a8c7630eca490c234842309b63fc42f68fbe869746ac02791e9234e1c540688aa504aa18ec15c43438cb20c3219ec161042e243c112900a85eb0bd40b241d1a16a414480e8f5f0bda0742198c5690ae62d820f5c77f24224c4c3ca84231c763a9c6ed8e2503d61e02194c38d02d638ac2988e2c863b12b425884ab21dd0c4600690b8861b09543d443098712280a181c6bb05a10bf625d8bb485eb14cc5da41798356044e089817885670acc6f242ef8e7226ea168d1191afe34fc2b38d1485970034810421585963f1c10a8fb68597087410b900c858f063c0c38eca83373e140cd8ed2848b0914148c82d0fc50a3e148828f15810b0e61285cd18010afe24c8d70857301ac0268866856f2f1c33f8bcc856312c45a542af811a02247a942ab899214948cf42a7854e33743448bc6854f1a1c3428bb0806f166401b42958e02171439b415da2e2220a08bc58d02e606fc0ae802f0a1e045c0738970823b0ed408e40238cee19ec5f74017802e008c03589d282bb05cc0df85a5009a057208ec1cf02390a4e81086bb20890a46147848081bf037c454428f876a0ecc55a428d969e19fc5a8428b8702394a143c81d187d)) (q (ReplayFast.packedGroup 6 0x2bc174400d80220e241bc88cb00220e24022806f00da0d840e583b1009e00342cc859f11b600e448f89a3024e235c46a8a4911e90036022806d00de072c0278011070200346d28014801b0114230806b00da070c00686d30e2a247c00b9187029a067c8a08e3700e201ac2ff845f0c4e009c0638668802f0114036806f0396013c0088381002b00e400b919312ce24342068685122d0046022800d00de01b400889fb002a24941b6894f0396013c01c859f002e464c3408982809f01c4036858d14210056006801113f60364069806f00d623bc18a8375060e253c49f89ff13ce1ac40274011801a004403289aa80230114006807100de01b42c6801100d2249400b836d002a383c4a74069808a003403780a100d10196006804500ca1bdc35a8e3700de01b433189df11de1a141ba8983129e031c1b088db026227fc4c983b1024101a64a7837511dd0196492837d11dd0116006804507160e1c4774045801a22741c4888480231664230800d029a24940088e86802f01b403581c3047a005a006c06f00da0034022405f869a41ea027c69100c90116027865f0cce017c06c86b101a60c54037806b008a251c4658691134e01966c99080808b197c333805f00da01ac1bb836d06ea36bc46288850382070c0228145116e450202fc94b06ea23b2022c045009f254c1ba88f4808b036435883cb01a60c54038806d008a251c49c88cb0d22269c7ed90b90a66430a022c071076e0dd447288d70d222a643c990ca802301bc456891e801b072c489849b123d00265698acf0b9a2b82003c36f0586303a001c04f04aa01ac22b805f02c2028c22e80070302020c22d844b0006032406691a7235618ac32c865d0c820d140e68285028a056c00680f30012024416f82dd009615848ca848307b2046c00880450a6617542114045808a42e417b9092808b0bac17890a48023033405e8011008a42d417590a280231fb4921915910060e3414984dc8013013c12a80a3000e112c00191a72356190432c8285028a017c079845d0302020c22d865d001a073416783450c56033406481b508ae0024008806521f243947bf829100890196032810f071a0bd43bb90d91ede49dc3f14065a06e40bc1228f3e8023033406482f705e2019403480970a66004204bd01d1736404a034c10f071a0bd43bb921124ee1e540e88b9b1ea61f8c84f406580ca0e343bf921126261e5402281d11736428a032d0211736405a022c1091062436a008c2fd02d500361a2862b019a0324079804505ee0bc40088b9b216642f4006901e808b4104884800d21e9004685490152142003608782f48013001c02f8161234e46ac12a804f0cb20a140ad806b232a0d5a001c255053619741e08045000e028c12a804f00220a6c32c8285028a05340e686410c76197432f862b23560d141a9835b08b606d400485c10c1e112c02f81611c2608940c0845d08ae2a940359195042a03cc071856107b20194025848306a205ac3bb877f251e4c4c127800d21d203b486a80032141019612a8659050a0534320865d0cbe18ac1a285c10c1e0584709822503020dc403281e7001a075403484d905a20d7a032c64b0cb20734167862b044a060403280ed02ca059c0878539021501160518255009e004414d8659039a190431d865d23560d4c1ad80090b82112c22d800701062a9403592e104762e6c10a834b09a62f42008c05f02c2013c12a91a70cb20a140ad8298801b003407881de801b12bc112806503d640dc06e900720261aec04685d08013095414d80a3000e013c12a8659050a0514079804509060034345804f154a115c02f80a3036a1174003818108b6112c31586430c76095432c8285028a0cec02580fb0962058407f8217012e03bc004806503d607cc9e68a6126260044211903109123cd20f9c089011e3cda0f5c08b03e5025e00380a304aa013c32c8285028a012c19d81cd0c76190c225845b030211740da805f154a01ac04b82150ac2475c3628e9b03d646aa07fc06b01fe1ff404b822b042a18142ee8e42842b025c37783f1057103fe24484851e8503ee24182151c7e417c83786ef01fe03ea10ac217042a3dac3ea8f791bbe14cc08586ef021e078c79c4215842e0224070821521ba435425d8bea842b0224241848b06ba43cc75290e90dde03fe264898a801b0114241844b08b6001c0c0845d014606d402f8457009e2a9412a91a70c86196431d8641050a051419d804b001a3ae488490f520e243847bd86ef0a66085c1ed80e10916297c88084a91315003607f8215001a43942478f7e842b43642478f6e81ff41942478f4a808b112c22d80a3000e11740da805f08ae0954027806b008a03fc8d58215053603b60c082550cb219041428eb9221243d483890bf21c20d5c299821701da0f6c88084b314bd085602280ff0896028c003845d036a017c027825500d60a6c0f3c3450302058412a862b0cb21904142814502b646541ab80f3063a085410d80f103ce4414877800d20d9086e18890c283cf023c03293cd14c24c4c0878831206d03fe8d3865d0781011622580a3000e11740da805f08ae013c12a806b234e196432e828501fe01141e081e683d70f641a2862b09a6046c0f5832883cf095414c81d589620514315818102c20d140ad919506ae03cc0ea81e7084e20c4084853321b5) (q (ReplayFast.packedGroup 6 0x16a403f80ef16f21372020c3910cba1c6c2cc839104da00dc203919309da010411586df0dda1d54054845f00860d9436181db02ce0ec42b6871d10be4474966883c86e319e424842cba262036a060c7c904e609e48c280e3064210cc12682cb057e25e406088b10b820ec41b843938d0a0d721c8c6790cfe0e245c542518f96094442741b380ca06ca055c5bd0156398a1c2c6690862117a1bfc4530a3d086e36d885a828f051c1c2821a86f700cc75e43738b2a18421b8c56514750dbe33f868717390d7e2e48acc857b11f45ab402386be0af4011828a83d70e2c0f5435f857a008c38d87c906190af613687c905790d761c58389142909b6342826c86130e2c18441af8d2206ba185c62306150cf65b3847d16b104d637a85070e2e05cc1188177026a10ac04b433b867a0cea1a1c2310c8a213a011c34300450d6e1c488c886a71a041a940fb8a0e160c07d40238cc6008a1acccfb03122b220b3c6ff0dfa059a1abc389028d0d4e33d8d9e86a3127406f434b82d606fa1a4cb5d0ad22da21a1c7c901d90cf6342868716090cee5868689169d0a1650b8519143107ae1c48a1c80bb1bdc12a805c837b07ac1424103812a02440688102805b00ac016862081eb1bdc3c7404b809603d40de43318272052401a431b87120c6a197c25b0fc10af61c482bc864f0fe41fd428d864e2dfc340828c865327d433c89e0853b0a7467f8928863b0c7450c40138026099c13980a0864f1a1414642bd86f20af218dc31b16221a245a84325864a15e42b68a18864b2d842b88a1a863b15a450b416f82de2ec43408bcc86371a0c3408b04862b337433d8d8886273ac46c8416f8d121a0c672412f864204e419f816f025e000c0e04311829a4612007c00f093d0bde53782f686170fe418d422b89da101c1dd41a39386208a0c8c0af045506360c881a3031a3b4a0c8cedb03223ef20f2c3cb03c90c1e2008130830f061c0cb818b1f09061e7c781871f79090e121861085fb054c0d342fb834a064c7de41e782a6079a02fc0a507aa017a163cfbd069a41220cdc2c703350bde65883b318e9035606a86b085eb242c50242e38482070a170d05b07aa42ba059c0b305c50b562cd82d50e5a45ca15ac2b5144e19fc51242b79a161a0c5d9422585c20ada0d3c0650449063e0d38fe1031e3bb20d3c193034e3b4a178c2f10342062c76942f19f7a063c76d42eba40a3552173d13108bd0b9617286830d0219fc5d542e585ca2f143448cda85cb1a143438bae85c31a0c3438d8c84bb1b84376825c856b1a0c3438a7282d305a41398279004d07ae33c867716fd028605081ea84df16e4252407580ea09ba154c2b505520ab477342b59dc20ad483e42df85be0d341a48fe085bf2adc84142dd8c660d72168c2f305f60be484e42cb8062007c0ab407785b24592033c07700cd085645282150c110b0e093917680cf349c6c085cd00cd01de31b807700cd0afe13382a100b24512076c37901da0e2459d40ed90fa0afc20d82c301da0de41c4867d16010b0e38d867906190afe1bc83890cf62cba15ec685165d0aee0a680368573025412ac09101a20c54172400d92ca104c335827d001903b6498827b0186052409c80ed080a0952061c27b067e030c37585aa818709ec498833f01861bac74842b184f60ac2159c095151d0ac613386eb064e0c941698405082e00d2151c59f0cb210240e384eb00f61d54954845e8437086c5f9856d17e90a4e13d893113ca099c201841101410a4619782c501e703cc1d6428596fa19fc5c5426189da20fa12ac0a104cd08d611682348023005400840bd91be02f448a416d845205b211ac23515bd00f601e82b283e7022c0f94251873e0942023c04705cd02ee38980ba849f018c8fc411181d2044206cc6f701b109361908a3c84970c844b842198e1e0862076c93101d9032619c80c8848b098433f867718ed08f63128a09046a2b6a115c3ff00f508964b3840f080204c4032859084470534455421d93de19e44ee421b8ae615a46004215898a1aba106c57f12d907ae09882a08367166416a8599036603c20b1d2d50a32348a094c12902c507a62a3855082d3099c138814f0141009e0508027054100fe078803e80470e04011816883cf019415d41df80ca075a0a3c331028d075e0788a4c83ab05d409a41d18b1a10ba028c051038106262e48a4282d70354124404f8e4e013a0b3c38118090596019801f0505058e15f8d4282c303542ef414b84662a220a3cb530ada2d52098c153026104762e6811c8263050401a407d870601f2097c32d146501b6190918500da099a090c5070b6622ac2be8146823f1cf427885b50c21042e05785bd041d04262da83ee820f3f84776818920ad04164d985ae82070c5417040ff93860832006c00d054501e6006807881f700340b140f7801a075a078c00d029502ee00680ba8187003406140ed801a040a060c00d0181038e006810681bb003420a40db801a047a06cc00d0209034e0068962819b003443540c9801a11c205ec00d1371028e006812e814300344904097801a2472041c00d09c501c600681e880df0034185406d801a1582035c00d01b501a60069120806b003401a4065801a445a027c6f7018d011605782e6805f00bc288403981ee0c4a013c00d029e248a00bc2c52339005608083148023) (ReplayFast.packedGroup 6 0xbc185873d0b6a013c10d91a70642282a084d19506c5038e00980271019036600c86f701b246143e4827904e60424071809500da257424682890791042600c9185024e004c0138095029a19e46d08d111a7a04646bd40958026009c04a40b981722c4a06cc0190c4603640928013003203648c38027062204244d181270d0e040a084c687152a2f045e78bb9176e2a145d4410397822f3c5dc8119176d025633c809481b3004c01380d90d0e02e206cc687162502e61c38a28816b2e441c38a7c8153368c6bf8d15023234fa04aca79070e2e32040c7c9003100be009810c803b19dc248401986e2004e3118711002600ac00c801d005e0c8404087390cb645cc14d8367035a29dc19f4081805e0074009862306420254388899504aa048c1b1402f8cce004c31189d90206036200ec01300521c44311802f0642262400e88b7037632b200ec0810052006401587c9050646140ab83210e221bc418c89ad05721cac8b9865b003a469c4ab8367005a02a2040c71101021cec2c9408181ae00741a085df0e5a02d421e81d8803b1c4404040138e2202e4009401b8642006c8c280e704e61f22009c013021246143e48117003a19fc33c8d78822f1c4439c865b22e606b4089401d8026042400e8117023a197c33f8d98823b0074009810900da0c448c281170066049c32f824b023a046433f8d34823b19fc68541178f9201b40199185024e0c448c383210e221bc4315824b022606b40bc91730e52016c1f6845f09aa045c33f8afb1a82345c11985671ba1046e2b38b5c822f19fc08b81190cf234ea08cca4907a204fa08bc6791a1d044e1908112821304241be86671c4d042633380f78c4606f2009c7110cce00bc00e91850f9209cc13c832100261bc4311865f01ce230407181350e521bbc0b483e907e620e46ff40ef870e2952009c01d0e2200bc1909185002600cc2cb840122e61cb40f3402f8c46199c129401d81de1c4400e85a322e61ca433386f10c460364092812f0f9246140b28331005e03da077c01d0cce0c4406cc0d906fa0dba00ec667003a0e1c06c401d8c460ad200dc32101de007419f801b01e7469c4a840ef86421f248c2814f027a07344a8401d803a039e14d8c5b12a1036633f8687162103062e28b68815315041aa4099865a28d203cc78d062d014613180b2801f16e4007826e804f0144013838b07121a1c507406b87160e24142405180a2009c311812500d50146035918700a2009c03c80990cfe1a1c1c48b15160e2c4453f804f16060474584409981de461c01383570e3a21a427b868700fb0e2458a8b071616062453f407980d60aec028406b804e0e04343838915fd0146013862307120cea021c2c50a15010600181ca804f014438d80430082188c035807d0cba01ac02886230e360104021807d12860ae42c284330f9209cc37b8279230a038c0d3807901b603040ba85d9004e064406c8e9b010901f638b87c904e609e419086f70cd2469c1b3836302ea01541e481a713e60932035c051008601ac38a807d01030c840148055136d01f603580510f9209cc13c9185008601040d3868506ba01f40c8802680fb1c5419086f7049a0afc08c87e506ca1904322863b232a261a035c05100861f24139918506421c6c02086230cd21cf407982fd234e01ac15f839306ce1b6c084406b864216dc09e821b12a101464e280438082188c03e80430f9212344ae80550175010e03e80410c460d6c021858902e6039c21986d703962aec14b85d900f201ac04082e280871c6c021858902e61c5c33480510e7a121c0118117224e09040e8806a80fb01f432e8099230a053409380a903da256433c80bf01f502a6054867907120cf203ec2b90082188c38d859f0cd202648c2806d085a01f42da84eb07fe117c24f81b50c0a046a03ec6231bfd017619086690e2a1f241399185027201f42cf918702b60d8c61581a902f201ac0348d4b070a181402e40fb87122d62054c3890691026638d837080830e4432e839100824614190826704e602a404c80fb0642099c139918500b204d409e839309da02f209ac7170642099c15f8113a34e0d9a07dc65d02820c8413380a100aa469c1b440a18afe141c190826700b2028418380db085605848f482e681330e4432e80410642099c0548391013209cc8c28059072613b407d813d017903ee38d8061128621bc430880b06420afc07d8a3b07620a6c1b040fb824e02fc45a40f38642099c13991851312044c1e4836106ca190c14d4099808202a44a180f310de21842eb8679083e0c248c2812707220e4c1158099038a07e2079c389064902a6020832104ce0e44054865d091902a61c8865d015103be37d86ff07122da2054c041230a05348c3812703da0d5c38e867910c221a440584f7015202fc1ac8cea817f4b5428c838916bd02a60b1838916b9010638d84930722188c020826d0cba0d6c021858d00a21c6c0ed831f107a15cc37d80a9015e01145458250815316340b9811704521a6c2e0888f157609743c881cb08960f2464980f3038101460b9837b017e025c23f404382e6160c1188043068610d4195809701f603c40284043826a1cac13240418722197438d804104da120c0a383910d6a0d1436181db063e059c280871d10c2217c434880b102613dc557883d0b9237b42f885ef0a7a)))) (q (q (ReplayFast.packedGroup 6 0xe3a029c7f3013a0bbc3cd403da4ce014c83c82cf00ea00f2051c0e905da06143f38fe1016e4092050c3cb0141018e0a2806b10e23872026c3cb00f6028c03b83cb00f6018c0da823701fa01348f48145014a420c82b8fe1054a085c83c8c5524ce112c22b931121323d9486490c521a20b4404680e105b9029607e838900f621e41e8865f209607a4225931120d218cc83a4063870e01dc1e5807b014a0f440058139015206140a281d30f8e0f44054810100c60a941568edf1db2499c98880ab1d89018e1e880a902020dd41c3908b1dc2403c7e580eb00c6022c10f838d24224c44103908e8157087c0458375070e0be41568ef91daa3bcc258810f01ca2982054d04b055a3b72052d083055a3bb204ec3cb03de21e44844077879638d40cf80770139028e15480a1836a22ea04ec3cb1c16268c0fd88ba806700cc5c340939b4e020203dc07b028646ac494829880f7197c14f40458006317c1ba8b5480671a443478b84803f0e8c16640198dc2031200bc23504bd004637980af0022006400b804504f6007a00bc0330e52004455c810b022a024c379801700f6101441c878d074a2d2200bc0111572042c08a80930a3a03341698405002e00d2019c6dd1d02004455c810b022a024c13a80828023004400f81450185007e332806c802302bc2de86f304c20284008809d006600c400f8405017a20e42ff860307e21c9c66b8918813b098400880a10de6027427285ff232a2632008c27b0021027605784a3014220dc1308e5f126e027443884928143098442e80a10b7a266405786f30cca0ac439f823f225244ac1e493f50a3a22f4018891906fe335a050c409107102662d982c08107020c05580bc812b020c48a408580060c32040c32303c901fe0a6897705a901f600183c680f709f413a803480db000c0a1406980d20604035c00303c101a61148181000606940cb806b23d201340c380691f3d01ae0c58003030203f40358069014901ae0c08003031606940cb8fe10ef23e7a034c58b02f9018600180ec809f013c0948d32804b0f1c012405b8de6449202ac3a11691013e09482ea80430634083401d924e24b200dc78d066d004e26882c88007000c009801d0042196400d40218cbe007600180d7003a015419080d1002626fc1b187110036198c00d89311201006e471838913c1000e00e801b0006013c393805b0cb2008202dc3c912b9013e00186590036007419086f70006212402d802180d6000e00e801b009e029c38b832100c21f240018663061e0082001c0030211008601083cf232a0652030c01d009e006c089918500b209dc04a80a2809f006c00e8013009e1ca43e4848d11820202027c01b003a013c125803300b701b4092404f80260074040801b0e2e23048c287c900b222dc19086f70e46013c030805b06c6055c034816904e6143421583e701b605848f4807e80d302b41e44061a34e1f22027c7170dee141c12d80a08037013c32e801a809f006c32c8061003a03d409c801b029203740a681270e2a0c8403d806d009e043403487e5035a294421682150ca501a600e806101ea0534093804f021a04e400d807b00da00cc3e4871506421bdc001807d085a01a422f83e5010901f60a681270b3e043203dc01d00c203d40a681270026013c05d8389044901ae009865f010101860098081009f197c00dc01b003a013c8c3841f00c20e241c5831c80c31f248c38321230a04f407986f9024e107c035401b803a013c8c3801b0cc6007402791870f920c848c2813d01e61c4400d80a70169013e0278663003a013c05380610636013c331801d009e029c04c816f00c303d400e8113009e049c04c80a701b202a40f6806105460d5c38e886110d2202c27b807c80c307b42048127014e0c8415f8663128601840e3807b09d61d541b5845f0aca469c38e836110c20ec440580bf056e318c0778b5a80c30184035c71d10c2202c03540a981b2013c07a801d024e026405380b90546198c0818683015102e60538663016b02e434180b481b3013c07a801d022609fc13b8099064205340d385b901ce198c39f821a80fb02fc07d867d00f9029e13d87c881331994027c01d0026026406c80e3230a049c08680bb07122ba46988d53014e013c18a40a79b220c4c0538cb682271f2400e410d802604341c48d911a62341c08c8d6e821b2d8c5b98b8302322d5a07ad1850039038e00e83110035036604c866881772d8c5c182bd170102663338dff003a006c38880990f92044c03686f7064246140d691730e520fb40bc83e70106117a04cc01b06221c442d191730e5246143e4814902ca452c07a401b8026006c040c1eb17020e1c53a401b86421c4400d9185028203cc3e44065810201944b3407f8596117a00ec07f0cc601fc332801d005f00bc1434085810a034a04ac6f30dd21b8c30c8094812f17141af40958e2e025c0ea80348103186c13a82d280cb1ba420c806480ff004c02e828b0cce0a0202ec1bd06fa38ba02dc717013101062d98372805f0e047424027a3f601fa00cc5bd13a9004e00c8013004e19e44fa40198032188c06c8095005e1f2405d848c805f00bc32e80130032036404a802f01c6461c8c2814d00da1f2438a83210dee0174393828900b60fb42cf806908be05e4020405d8c460f2402e402f8032036400980270102) (q (ReplayFast.packedGroup 6 0x278c33f80d080e300049fd83c900ab07240038001005a022c0448f3d1e7e3cc4028c731008f25d4021c3b3003f000c4aa401b8e6203344eb85c3138d001e000802d1bc64544378808f011237740f98b491bce1bbc2ef8089011e02347aa84d1099a0554064886c800300040038de3005a000439387c3000e16f4045808900363cf4085821110e6457c79f8f3500060f2c41181851e62370c78c87310a7226ba00dc0910086077400080870105001e04380948003000c0168089011e001c0468f55058a07cc00f8f630002199c2ef80ab098602a47b880b709ae0edc4a64001800e023c044802d1eea02347aa82c503e6007c7b1800122f21c9c02389ed0166006c2c78f73017a1cc47bb84c51ee2179c04e4047800e023c044802d1eea02347aa82c503e6007c7b181ff017a036c06e8f44803701c40334007800245e4362809b0171000606c80b50e4e00b43788089011a378c003804701f23d6c02a8001106a006a000c02d0112000404684bf10ba0f2c7ab82131e8246142f585bb008a2264096809e808f0e8c06b820a800f00b406c8de308f2022405a80010e4e1bc4065812b062e3a6c02883f10996217405e849b0432082c06f83a500f21c34436819d008e13bc45a812d1346001a06fc089011a3d747ad87311ea103660168089016a0004047808d1eaa07cc1d18f6301b621747a280bd01ba3dd406c85dc81bb023c04487311eee13147b885eb12f619ec4e640db805a022404781f3011a3d541d18f630e4e021c05989ed00de07fc70f40d981b2224433d889a81b3023c044818303323c942a28f728167022404786af0bbe3ddc7ba8731016502d605a802d03e6023c04481fb1e8a02347aa83a307a23d8a05ac727005a035c74d84c901960c5c1f8821909360f2c05a820f1c1616ec3e640b5840627b405a80a881af217474d40d193fa0ed44b740cd935e0ed44ad40c98ff6324c7a640c38d0225fa05ec9850cf627da016c667005902be045808f011a26c403b8045154e23f2016c02d017a02bc03840bd8116023c4e889fd138202f444185c509be21ec520894d1a8e0ec410e8295017f195c43640718d0201c205ec08b011e02344fe896f1382057447e40bb8116023494380bb138e23f44af40bba50e45b4045808f011a220c2d789750d9e0e7205cc0a90d0219ec4f740b78d0227f205ac3530d02022c4e0894d105e26a2059c9fd0d022612058d1bd08f21c3c6f38562805b00b439c80af01521a044f786790cca2772055c9cd0cee2742054c98100e319dc4bf402d840a1bc4016872e80a3225c2848316809700b443840479e9e3e043198f6c805b022404687271c32011c0168dd4808f3864963872723de0b3401fce192372023c0468e051cea1b441558e7a805b146c8cf402ba3ae3862014c003114d00963938024804700a4011806a805300a4011857f0006141c38788c10e5a218c21e81368053008c12c872d118201aa011c02304b21cb41a0850708ea01b2011d1750f4a00ac014840d0a0e05dc02386f500a2008c387832680571e94014802301221004206857f0006141c37a802b1156075c111813b0672119c19988b1016200b2015c401081a00ac0d882b3007d00ae01480910802141c0bb91750afe1e9429080b3015605c4166834b02e22684283817722ea1e942bf807100960ba40df806f002900a60488401081a141c0bb9175008e1e940018029005601c40648c2b04ae0b640ef81b30e5a02a421e8e128153177c95784c30d9637fa015c003008e024401484010a0e05dc2bf86f50056096c01a80f102e202a40e0402ba2ea00ac0b8813b23aa28ba015c70f0006011c04880290802141c0bb803504e601b2014c401081a15fc283802b00520ce423388b1016a03b405840b58a0e1bd419787bf04460cca058c70f0651024600183ca808f1e9400187270e5609640958024805b00ac048802d008e1bba055c20d081e268401a40a9887e11541d740a58a5a00242e485c315b101360528a1d01ee199c0268a20814b199403540a389a21782050c0a301422e4203ac37d00e901962068064801b2804006405f87a2017a051c0031679028633386650379027e0ed809f0cbe307204fc1db184a199c610800317aa371443b86290cca306c0d78b20813b02740018b3706da2c8204ec00306ea0df45ea402f805e0cd403a8b9080f72e1c01981aa801b16e400640778006312c1ba8b4480eb0dd4039c00317b601cc63d800305262e843418663191101ce001830280c705ec3648dd680a7000c1c38b30809b1c6c035400f84d202c4383800e807b01dc1e5807b009a007474a908300a63bb403981850146063c8568063007901ce03b804d003a0f2c0298eed00f6415c0d0803d028a284c3bc82de80a701dc026801d079601ec0da823720ae0b7c0348a13028a00f61e5807b00ee013400e9083007a3bb40da823701420b7c7f08a83142604e40e9902512121dcc16d9098807b0f2c03d8077009a0074841803d215a028c45d403d80ee013400e8127079601ec17f803d045206143f382df1fc24094541838d07ae45643ed87590bae037c0fc403d80e60f2c03d8077009a0074841833520ae00f403a80530e3621f40f781c30fe6242203acf65061e057c1678909013d014e0268077003a0f2c19a807b2106415c01e8f6501be1d641df805305be) (ReplayFast.packedGroup 6 0xba016c06102dd00a603082a6804301841c7401f80c22e3200bc01f0f19003e00f80d280170034366804c801300b401486670b2e00c41108003080e1e940028063047205444b085090cca003c0af80090016013c33f806680170f1c123801700160a3c17a822f0ade41ca00bc247002d00261e3824700ee0bdc0048017a0b208f433f80168013009427780090042073c0349004806300a411c802d02a200142cb85b90f4a17741c1873b09d6090a016c0290cce199402e402b8cfe2c8a014c06b006e0534036400f82a616e451b81310522003a00ec00d00390096014836d004900a6001800d1669009601280290cce003401680f716d500a60158028805b0a4c015802d0cca2efc3418d64805b00ac33080288057000c0068852805300345b74025801a2c7a00fc6f10dee01b200dc00d009900260528009012e2b4200cc00d16c900060008110802b00041274011848e0122006c37506fa001c1c48072800f000c33386650489001603f814d13f10006001800500020e24466400586f200060008005000e000c47c4007800a00041ba88c2800b007c0008007000a00341148233045a237444385a10d060284331811f067500360038005001a0c1405086870cc22382006c003000a233400f800701160224046836d118e23dc1db80cf07ae23443ed91770bae049c0f840058006001c002826b0d060dd44a2866112990016180801f0112023416b800d045a0012006c01f0f6e11ec045808903e90016001800506ea253433186871289001600f83010112023416b87b708f621343da911d0006001c1ba83d112aa25044468c57018a1c344364001800e0004045808f0112001400689c7117e275c0088997108e140c41381050a4608b442a81f7114224ac0938019054100460038005001a275c39d8001117e271c045808f01120d044d785050b5e04144138229045a148c45081f7024e0042006c005000e022c047801f002a26c400d8045001a1e248b685b1133a1c3c001894106da027c1bb807f113100360038005002a007c045808903ee049c00d8045001a272c33c89cc801b00344bd86810cc2274200dc9b1000e022c04780890a26211c05788270a4621540fb82c3013d0056003873b003e022c0478089002a2114421852309be006c01280290b5a170433c81f50cf619dc4ee816d12f900a633c89b4804b001c39d80151086137c00d8663004a19dc4e040258cc6001c39d80151086137c00d80870116023c42380650815006e045808f137a211c2d885ad131e26942e0800302410056003808f011a005401286770cea006c10e4025800e1bc4000802b13b619fc4f78685018e25fa00ac0070e7600040158663002a27bc02d80c2802b001c047808d0029007e0008024800b000400f88bf115e0014014401f805a00c400f892a806300b4045808f109a1e248b6888312220db4001893a805b00b4045808f109a1e248b6888311b200c405389b50cf226f2018c375127500b6003808b011e02244e3884d04661e24082916d017613fc28185050b5a0c8c4cb89af0b821c3c001858100fe068c2ae401f86da007a012c8a300060dd445340158cea02fa008c0410132293402b912f03c607ca000c001000f01d4478400180960002002c3b70116023c44192dd1471000600280010159001600180050002022c0478089004a0f1c00388fb12ea24bc1db90231ec60814008896f060a00e485540118e7221443e18720800f000400283c7004a022c0478089000e24144aa83b320463d8c1028050800f000400283c7011e02341da91c9212900166f1808d006200140088047000d00460468031000a004400183c7125e0edc84d4011800a023401883b5000f01f484d4005802221b40008005000e273433c865513950016018801110da00540028089011a000c32d83c71ea207f4113904f0bd6425a00ac031000a00b400a40118062001400a802d000a00fc0088201006207f4000808d00060f1c8278f9b078e02340cb80430b1e426417785e9000d010e4468375009900fe0028031002a02240468055005b0edc00183b5125d005600a8001007d00564ba8089011a0f240218f50802318ac0188005000202240468755002a004401689af007e0abc29785391eb23c742d1875e807f241410281fd007e014634189ed13f900b6045808d0b921c041cd895a802b00c4002806f03fa01f4028808d209e00b484b85eb002901be044808d00a201561e48f5080630724002c00123920012016c667044d005600080070cc200b2002c08b011a406400a8004800f001c47f402d91fe1a1c4e54005811a022c80d800513ae2734347869513a2006e32d886c800b022c04680f90002001480a8e190de217ac2f39001202e1c8c10440158116023480c80f90002005439c8227202a1a2c045808d0022179c3919016802b1a2c07c8e1900021bc4045808d0412400400885eb202a1af41134011811602344eb807711fe0e6c380886d0cb6001e34189d08003000401680070112023c0468f55039207ca003c001000e132c1e480550021001e0038001005a01c407c8089011a021c1e48f510036005449b401b811a022407c91bd1e3a3d6c23c80b1055e14e40664015a33a01bc0188115002a2ae419b401180020f24044802d011a3d740038f5b01f237540008f5101be006c05880110f86))) (q (ReplayFast.packedGroup 5 0x5fc3cd8a588003007c000865f0539000600f800d0062013400e8021004a007c000822900420034018804d000a007400d8565006a06fc09381450cce197c050802716ea2dec348805f0d6e3f92000c01f00360034018804d000a00740098001006a00ca000c01f003a00c4006804d000a008400c800116a60054012c5a31fc1005600e8f850aca14540e084571fb9000600f801d006200340268005003600847e480130032268c7c280010b92177446740019f7a00340268b41169a2da45ae834f0ace14047f081b91da600ec00081590a7900062e585c700020f5c06787dd05e613dc2f980148033007c0098021003a3ef40068031009a001400d8145036e05ac01e85e1006a3f8c00c811b16d1006600f85c90cce197c05086b1004a0062009c01f004200747de8fc9001a00c4026801b166e2dec1a38013028a05ac333865f01421ac45ba80258d22240a009c01f00362d840268005008a14045bd8705003a3f2415086e10dd600bc2e080a30bc20ff448180130c5a2dd2010c025003e0034018804d000a007400d8335045200841a680290aca06fc09381450cce197c050802716ea2dec348805f0d6e421a014c039003d009e01380291492052a014c233150d009e1198a92804300345998b371682008459887c5004e2922012c01b001a00740128029003e009401cc00d006201342d182de804b007c012800d00620134002801d003600d4163801f00360034018804d000a00d41a6801d02d61784467853116d2199c32f80a10d6200643489086806b2ccc59b85671661009600f800d0062013451f86e1004a15948b986650e7206f2012c01b001a0074012802980662cda012c01b003a00341a680250bba00a48424031801a007400d8181001600c40c5819306ee00ce5998aad168100c60c0801d006201a47de81b5189209c2018c01d00360604006818f05e22174639802f9fc600a4012401d8006007c332801d001a0edc5c18679171d00760068b3b0cf22ce200bc01f1346067c71a82571312382c08a8059006a0c8c393871f002d006e00f873b00360ec400e8e0b1346045446985ce803b000c00e801b803e006c06286db0e760fbc00f800d0cce19942da828c805b00cc0188b888037000c1e58003003e00b445b801b005e05f401b402f82f600ba01bc19b1892061a017c59d007a063c0da82fa805b007c39d859d026500a601480c116c100a62e185cd16f5008e2af81e31045007e01180850cf2007a011c0230cc600ba011c677003d00260168663006e00240118028805b008c004802d006f008c332866700120b92010c00d004100c6315807a803f003400f402f80c2) (q (ReplayFast.packedGroup 3 0x141e380010012003400e801b0302003c00585750022294c123858b20ad004600f80010b16007c00d818100160004004800f0aea00141e3801d007a26ec138872d01fe00da002c01f00020024006801b1346162c01e800522f201340058575001f0ddc0294005803e00042c583231346003400d8005001e01340d18010801f007c00089a3000a197c33386651182067c02c898906461c9c387800d003a060409c801307960354040801704ae08ec6f8800f005a0b3c8638eef1ece433c24583508027007c32f8667033e006c006801d01260f2c12486ab005a0b82002c01f0b160c8c38782370896008a000c3cb0002) (ReplayFast.packedGroup 1 0x3e000c1b6800d0002199c05086650055000e003801e8003000c00f80010cca0034002804d0b1e0bbc0de4005803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39461 : (runProg 6 (evenMask 217) (s39461,get4 s39461 0) p39461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h87 h94 h96 h100 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s39461 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z7295,(R u1 Z4 1)⟩,⟨Z683,(R Z4731 u127 127),Z683,Z683⟩,⟨(R u100 Z1740 100),Z5383,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2497,Z6180,Z2497,Z2497⟩⟩,⟨⟨(R u100 Z182 100),Z3967,Z7587,(R u100 Z182 100)⟩,⟨(R Z911 u84 84),(R Z4905 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5502 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6508,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4240 u117 117),Z7836,(R u71 Z368 71)⟩,⟨(R u32 Z1193 32),(R Z5058 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2086 57),Z5774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z6887,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z546,Z4543,Z546,Z546⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5181 u84 84),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2271,(R Z5851 u127 127),Z2271,Z2271⟩,⟨Z3443,Z7035,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,Z7349,(R u65 Z24 65)⟩,⟨(R u7 Z720 7),(R Z4766 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),Z5400,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2556 u117 117),Z6260,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z269,(R Z4047 u127 127),Z7668,Z269⟩,⟨(R Z969 u87 87),Z4946,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1973 u118 118),(R Z5560 u109 109),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2848,Z6628,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),Z4301,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5081 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,(R Z5793 u109 109),Z2180,Z2180⟩,⟨(R u116 Z3105 116),Z6909,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u28 Z563 28),Z4602,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1485,Z5220,Z1485,Z1485⟩,⟨Z2287,(R (R Z5871 u117 117) u127 127),Z2287,Z2287⟩,⟨Z3501,Z7142,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,Z7391,(R u1 Z40 1)⟩,⟨Z802,(R Z4822 u117 117),Z802,Z802⟩,⟨(R u100 Z1849 100),(R Z5416 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2646 116),Z6336,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4120 u127 127),Z7727,(R u7 Z308 7)⟩,⟨Z1047,(R Z4978 u127 127),Z1047,Z1047⟩,⟨(R u71 Z2010 71),(R Z5580 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2914,Z6713,Z2914,Z2914⟩⟩,⟨⟨Z476,Z4343,Z476,Z476⟩,⟨(R Z1339 u94 94),(R (R Z5101 u84 84) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2219,(R Z5815 u127 127),Z2219,Z2219⟩,⟨Z3318,Z6934,Z3318,Z3318⟩⟩,⟨⟨(R Z596 u92 92),(R Z4639 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1569,Z5296,Z1569,Z1569⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨Z3566,Z7197,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7464,Z88⟩,⟨(R u65 Z853 65),(R Z4876 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨(R u116 Z2703 116),Z6424,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4167 u84 84),Z7811,(R u7 Z336 7)⟩,⟨(R Z1123 u94 94),(R Z5041 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u36 36),(R Z5747 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2957 121),Z6814,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4392 u109 109),Z493,Z493⟩,⟨(R Z1388 u92 92),(R Z5158 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2240,(R (R Z5833 u109 109) u117 117),Z2240,Z2240⟩,⟨Z3373,Z6986,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4688,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u1 Z1674 1),Z5337,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6092,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3632,Z7261,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,Z7302,(R u1 Z12 1)⟩,⟨Z693,Z4745,Z693,Z693⟩,⟨(R u100 Z1750 100),Z5387,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2502,Z6200,Z2502,Z2502⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3986,Z7615,(R u7 (R u1 Z195 1) 7)⟩,⟨Z924,(R Z4912 u84 84),Z924,Z924⟩,⟨Z1928,Z5506,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6524,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z387,Z4256,Z7845,Z387⟩,⟨Z1205,(R (R Z5065 u84 84) u109 109),Z1205,Z1205⟩,⟨(R u121 Z2117 121),(R Z5778 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z6892,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z551,Z4562,Z551,Z551⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5186 u84 84) u127 127),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2275,(R Z5858 u117 117),Z2275,Z2275⟩,⟨Z3451,Z7050,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z7369,(R u65 Z28 65)⟩,⟨Z758,Z4782,Z758,Z758⟩,⟨Z1791,(R Z5404 u117 117),Z1791,Z1791⟩,⟨(R Z2611 u118 118),Z6276,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z289,Z4064,Z7678,Z289⟩,⟨(R u28 Z975 28),Z4950,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1977,(R Z5564 u109 109),Z1977,Z1977⟩,⟨(R (R Z2872 u117 117) u127 127),Z6644,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z452,(R Z4310 u127 127),Z452,Z452⟩,⟨(R u121 Z1274 121),(R Z5086 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z5800,Z2187,Z2187⟩,⟨(R u126 Z3195 126),Z6917,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z573,Z4611,Z573,Z573⟩,⟨(R Z1496 u94 94),Z5233,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5964,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7163,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,Z7414,(R u1 Z45 1)⟩,⟨(R (R Z808 u79 79) u96 96),Z4856,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u100 Z1853 100),(R Z5423 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2655,Z6356,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z314 7),(R Z4128 u84 84),Z7778,(R u7 Z314 7)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5017 u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2018 71),Z5584,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2924,Z6733,Z2924,Z2924⟩⟩,⟨⟨Z480,(R Z4356 u117 117),Z480,Z480⟩,⟨(R u28 Z1346 28),(R (R Z5111 u84 84) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2224,(R Z5820 u109 109),Z2224,Z2224⟩,⟨Z3323,Z6942,Z3323,Z3323⟩⟩,⟨⟨Z602,(R (R Z4648 u109 109) u127 127),Z602,Z602⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R Z5307 u117 117),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨Z2407,Z6032,Z2407,Z2407⟩,⟨Z3589,Z7218,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z7470,(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z4885 u117 117),Z864,Z864⟩,⟨Z1885,(R Z5480 u127 127),Z1885,Z1885⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6440,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4172 u84 84),Z7818,(R u7 Z340 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5045,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u100 Z2061 100),Z5754,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2961 121),Z6836,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R Z4406 u117 117),Z517,Z517⟩,⟨(R Z1392 u92 92),(R (R Z5164 u84 84) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,(R (R Z5837 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3384,Z7016,Z3384,Z3384⟩⟩,⟨⟨Z653,Z4703,Z653,Z653⟩,⟨(R u65 Z1695 65),Z5367,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z6112,Z2461,Z2461⟩,⟨Z3644,Z7266,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,Z7334,(R u1 Z16 1)⟩,⟨(R Z703 u94 94),(R Z4752 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1754 100),(R Z5391 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2506,Z6220,Z2506,Z2506⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4007,Z7631,(R u71 (R u65 Z221 65) 71)⟩,⟨Z941,(R Z4919 u84 84),Z941,Z941⟩,⟨Z1951,(R Z5538 u117 117),Z1951,Z1951⟩,⟨Z2830,Z6580,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z402 1),(R Z4283 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5070 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2131 u109 109),(R Z5784 u117 117),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3048 121),Z6896,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z555,Z4579,Z555,Z555⟩,⟨Z1447,(R Z5190 u84 84),Z1447,Z1447⟩,⟨(R u100 Z2279 100),(R Z5862 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3458,Z7077,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7377,(R u65 Z32 65)⟩,⟨Z773,Z4796,Z773,Z773⟩,⟨(R u100 Z1797 100),(R Z5408 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2630,Z6296,Z2630,Z2630⟩⟩,⟨⟨Z294,(R Z4092 u109 109),Z7708,Z294⟩,⟨Z982,Z4963,Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z5571 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6664,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z460,Z4316,Z460,Z460⟩,⟨(R u121 Z1280 121),(R Z5092 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5805,Z2196,Z2196⟩,⟨Z3231,Z6923,Z3231,Z3231⟩⟩,⟨⟨Z579,(R Z4623 u109 109),Z579,Z579⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z5980,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z7179,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,Z7437,(R u65 Z65 65)⟩,⟨(R u1 Z817 1),Z4862,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1857 100),Z5429,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2659,Z6380,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z318 71),(R Z4135 u84 84),Z7793,(R u71 Z318 71)⟩,⟨Z1077,(R Z5028 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z5717 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6749,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z485,Z4364,Z485,Z485⟩,⟨Z1358,(R Z5145 u84 84),Z1358,Z1358⟩,⟨Z2232,(R Z5825 u109 109),Z2232,Z2232⟩,⟨Z3341,Z6973,Z3341,Z3341⟩⟩,⟨⟨Z615,Z4663,Z615,Z615⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5313,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2423,Z6048,Z2423,Z2423⟩,⟨Z3595,Z7227,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,Z7482,(R u71 (R u65 Z127 65) 71)⟩,⟨Z887,(R Z4890 u117 117),Z887,Z887⟩,⟨Z1895,(R Z5486 u109 109),Z1895,Z1895⟩,⟨Z2735,Z6464,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),(R Z4183 u84 84),Z7823,(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5050 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,(R Z5761 u109 109),Z2070,Z2070⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6866,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z523,Z4416,Z523,Z523⟩,⟨(R u28 Z1397 28),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2252,(R Z5842 u127 127),Z2252,Z2252⟩,⟨Z3390,Z7022,Z3390,Z3390⟩⟩,⟨⟨(R Z673 u30 30),(R Z4712 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1703 65),(R Z5372 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6136,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,Z7274,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7340,(R u65 Z20 65)⟩,⟨(R u7 Z713 7),(R Z4759 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,(R (R Z5396 u109 109) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6240,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z247,Z4023,Z7656,Z247⟩,⟨(R (R Z964 u84 84) u87 87),Z4941,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1957,Z5549,Z1957,Z1957⟩,⟨Z2839,Z6600,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5077 u84 84),Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5788 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3069 u127 127),Z6901,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z559,(R Z4590 u109 109),Z559,Z559⟩,⟨(R (R Z1470 u30 30) u61 61),Z5202,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u100 Z2283 100),(R Z5867 u127 127),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3488,Z7106,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,Z7383,(R u1 Z36 1)⟩,⟨Z780,(R Z4809 u117 117),Z780,Z780⟩,⟨(R u100 Z1845 100),(R Z5412 u117 117),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2640 116),Z6316,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4111,Z7717,(R u7 Z302 7)⟩,⟨Z1032,(R Z4971 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5576 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u54 Z2882 54),Z6688,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z469,Z4334,Z469,Z469⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5096 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2207,(R Z5810 u127 127),Z2207,Z2207⟩,⟨(R u126 Z3301 126),Z6927,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z590,(R Z4632 u109 109),Z590,Z590⟩,⟨(R u32 Z1562 32),Z5283,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u126 Z2391 126),Z6000,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,Z7190,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,Z7458,(R u65 Z69 65)⟩,⟨(R u65 Z845 65),(R Z4868 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5459,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6404,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4159 u84 84) u109 109),Z7802,(R u71 Z329 71)⟩,⟨Z1103,(R (R Z5035 u109 109) u127 127),Z1103,Z1103⟩,⟨Z2046,(R Z5739 u117 117),Z2046,Z2046⟩,⟨(R u121 Z2953 121),Z6775,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z489,Z4380,Z489,Z489⟩,⟨Z1384,(R (R Z5153 u84 84) u117 117),Z1384,Z1384⟩,⟨Z2236,(R Z5829 u109 109),Z2236,Z2236⟩,⟨Z3355,Z6978,Z3355,Z3355⟩⟩,⟨⟨Z623,Z4675,Z623,Z623⟩,⟨Z1659,(R Z5323 u117 117),Z1659,Z1659⟩,⟨Z2432,Z6068,Z2432,Z2432⟩,⟨Z3614,Z7244,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3884,Z7535,(R Z163 u36 36)⟩,⟨Z907,(R Z4899 u117 117),Z907,Z907⟩,⟨(R Z1919 u109 109),Z5496,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6480,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4195,Z7829,(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),Z5054,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),Z5768,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3018,Z6880,Z3018,Z3018⟩⟩,⟨⟨(R Z541 u79 79),(R Z4524 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5176 u84 84),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2261,(R Z5847 u117 117),Z2261,Z2261⟩,⟨Z3425,Z7027,Z3425,Z3425⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4720 u117 117) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1732,(R Z5378 u117 117),Z1732,Z1732⟩,⟨Z2486,Z6160,Z2486,Z2486⟩,⟨Z3666,Z7284,Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z7296,(R u1 Z5 1)⟩,⟨Z685,(R Z4733 u84 84),Z685,Z685⟩,⟨(R u100 Z1741 100),Z5384,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2498,Z6184,Z2498,Z2498⟩⟩,⟨⟨(R u100 Z185 100),Z3976,Z7601,(R u100 Z185 100)⟩,⟨(R Z913 u84 84),(R Z4906 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z5503 u117 117),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6512,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4244,Z7837,(R u71 Z369 71)⟩,⟨Z1195,(R Z5059 u84 84),Z1195,Z1195⟩,⟨(R u57 Z2089 57),(R Z5775 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z6888,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z547,Z4546,Z547,Z547⟩,⟨(R u28 Z1408 28),(R (R Z5182 u84 84) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2272,(R Z5852 u127 127),Z2272,Z2272⟩,⟨Z3445,Z7038,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3738,Z7364,(R u65 Z25 65)⟩,⟨(R u7 Z722 7),(R (R Z4767 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),Z5401,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2560,Z6264,Z2560,Z2560⟩⟩,⟨⟨Z270,(R Z4051 u84 84),Z7669,Z270⟩,⟨Z971,Z4947,Z971,Z971⟩,⟨(R Z1974 u118 118),(R Z5561 u109 109),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2849,Z6632,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),Z4303,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5082 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2183,(R (R Z5795 u109 109) u127 127),Z2183,Z2183⟩,⟨(R u116 Z3114 116),Z6910,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z564,Z4603,Z564,Z564⟩,⟨Z1487,Z5224,Z1487,Z1487⟩,⟨(R u100 Z2288 100),(R Z5872 u127 127),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3503,Z7144,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,Z7392,(R u1 Z41 1)⟩,⟨(R (R Z805 u79 79) u96 96),(R Z4825 u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5417 u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2648 116),Z6340,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4123 u84 84),Z7729,(R u7 Z309 7)⟩,⟨Z1049,Z5005,Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5581 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2921 116),Z6715,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z477,Z4344,Z477,Z477⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5107 u84 84) u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2220,(R Z5817 u109 109),Z2220,Z2220⟩,⟨Z3319,Z6938,Z3319,Z3319⟩⟩,⟨⟨(R Z597 u92 92),(R Z4640 u109 109),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1579,(R Z5299 u117 117),Z1579,Z1579⟩,⟨Z2402,Z6020,Z2402,Z2402⟩,⟨Z3569,Z7198,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7465,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4879 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5469 u117 117),Z1873,Z1873⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6428,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4168 u84 84),Z7812,(R u7 Z337 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5042,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u100 Z2057 100),(R Z5748 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2958 121),Z6815,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z499,Z4396,Z499,Z499⟩,⟨(R Z1389 u92 92),(R Z5159 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2241,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2241,Z2241⟩,⟨Z3375,Z7003,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u109 109),(R Z4691 u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1689 65),Z5363,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6100,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3633,Z7262,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,Z7304,(R u1 Z13 1)⟩,⟨(R Z699 u94 94),(R Z4747 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1751 100),Z5388,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2503,Z6208,Z2503,Z2503⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3990,Z7623,(R u7 (R u1 Z205 1) 7)⟩,⟨Z926,(R Z4914 u84 84),Z926,Z926⟩,⟨Z1931,(R Z5508 u127 127),Z1931,Z1931⟩,⟨Z2825,Z6532,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4260,Z7847,(R u1 Z389 1)⟩,⟨Z1224,(R Z5066 u84 84),Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z5780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z6893,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4563,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5187 u84 84) u117 117),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2276 100),(R (R Z5859 u117 117) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3452,Z7052,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,Z7370,(R u65 Z29 65)⟩,⟨Z762,Z4788,Z762,Z762⟩,⟨(R u100 Z1793 100),Z5405,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2613,Z6280,Z2613,Z2613⟩⟩,⟨⟨Z291,Z4068,Z7699,Z291⟩,⟨Z976,(R Z4951 u127 127),Z976,Z976⟩,⟨(R u7 Z1981 7),(R (R Z5565 u109 109) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6652,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z453,(R Z4311 u127 127),Z453,Z453⟩,⟨(R u121 Z1276 121),(R (R Z5087 u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,(R Z5801 u127 127),Z2188,Z2188⟩,⟨(R u126 Z3198 126),Z6919,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z574,Z4614,Z574,Z574⟩,⟨(R Z1497 u94 94),Z5262,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5968,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7164,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,Z7419,(R u65 Z62 65)⟩,⟨(R (R Z809 u79 79) u96 96),Z4857,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5424,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2656,Z6360,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),(R Z4130 u84 84),Z7781,(R u7 Z315 7)⟩,⟨(R Z1074 u117 117),Z5018,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R Z5585 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2928 u118 118),Z6739,(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨Z481,Z4358,Z481,Z481⟩,⟨(R u28 Z1347 28),(R Z5112 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,(R (R Z5822 u109 109) u127 127),Z2226,Z2226⟩,⟨Z3326,Z6945,Z3326,Z3326⟩⟩,⟨⟨Z603,Z4651,Z603,Z603⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R Z5308 u117 117),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨Z2408,Z6036,Z2408,Z2408⟩,⟨Z3591,Z7223,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z7474,(R u71 (R u65 Z115 65) 71)⟩,⟨Z877,Z4886,Z877,Z877⟩,⟨Z1888,(R Z5482 u109 109),Z1888,Z1888⟩,⟨(R u54 Z2722 54),Z6448,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4176 u84 84) u117 117),Z7819,(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5046 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2067 100),(R Z5757 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2962 121),Z6838,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,(R Z4407 u117 117),Z518,Z518⟩,⟨Z1393,(R (R Z5166 u84 84) u109 109),Z1393,Z1393⟩,⟨Z2246,(R Z5839 u117 117),Z2246,Z2246⟩,⟨Z3385,Z7017,Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4706 u127 127),Z654,Z654⟩,⟨(R u65 Z1698 65),Z5368,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6120,Z2463,Z2463⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,Z7336,(R u1 Z17 1)⟩,⟨(R Z704 u94 94),(R Z4753 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1755,(R (R Z5393 u109 109) u117 117),Z1755,Z1755⟩,⟨(R u57 Z2509 57),Z6224,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4010,Z7636,(R u71 (R u65 Z231 65) 71)⟩,⟨Z942,(R (R Z4920 u84 84) u127 127),Z942,Z942⟩,⟨Z1952,(R Z5541 u127 127),Z1952,Z1952⟩,⟨Z2834,Z6584,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z415 65),Z4286,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5071 u84 84),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2136,(R (R Z5785 u117 117) u127 127),Z2136,Z2136⟩,⟨(R u121 Z3058 121),Z6897,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z556 28),Z4582,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1458,(R (R Z5191 u84 84) u127 127),Z1458,Z1458⟩,⟨Z2280,(R Z5863 u117 117),Z2280,Z2280⟩,⟨Z3469,Z7078,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7378,(R u65 Z33 65)⟩,⟨(R u32 Z774 32),Z4797,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1799 100),Z5409,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2632,Z6300,Z2632,Z2632⟩⟩,⟨⟨Z295,Z4096,Z7713,Z295⟩,⟨(R u28 Z984 28),Z4964,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),(R Z5573 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6672,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z461,Z4328,Z461,Z461⟩,⟨Z1282,(R Z5093 u84 84),Z1282,Z1282⟩,⟨Z2198,(R Z5806 u127 127),Z2198,Z2198⟩,⟨(R (R Z3232 u61 61) u64 64),Z6924,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z581,(R Z4624 u109 109),Z581,Z581⟩,⟨(R u32 Z1554 32),Z5272,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2386 126),Z5984,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,Z7183,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z7440,(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R Z4864 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5430 u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2665,Z6384,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z319 71),(R Z4146 u84 84),Z7795,(R u71 Z319 71)⟩,⟨Z1079,(R Z5029 u109 109),Z1079,Z1079⟩,⟨Z2024,(R Z5725 u109 109),Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z6755,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,(R Z4366 u127 127),Z486,Z486⟩,⟨Z1378,(R Z5148 u84 84),Z1378,Z1378⟩,⟨Z2233,(R Z5826 u109 109),Z2233,Z2233⟩,⟨Z3351,Z6975,Z3351,Z3351⟩⟩,⟨⟨Z618,Z4666,Z618,Z618⟩,⟨(R u32 Z1614 32),(R Z5319 u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2425,Z6052,Z2425,Z2425⟩,⟨Z3596,Z7239,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z7483,Z141⟩,⟨Z895,Z4891,Z895,Z895⟩,⟨Z1897,(R (R Z5487 u109 109) u127 127),Z1897,Z1897⟩,⟨Z2738,Z6468,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z361 71),(R Z4184 u84 84),Z7824,(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5051 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z5762 u109 109),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6874,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z529,(R Z4418 u127 127),Z529,Z529⟩,⟨(R u28 Z1398 28),(R Z5172 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,(R Z5843 u117 117),Z2254,Z2254⟩,⟨Z3412,Z7023,Z3412,Z3412⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4715 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5373,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6144,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3661,Z7278,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7342,(R u65 Z21 65)⟩,⟨(R u7 Z714 7),(R Z4761 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,Z5397,Z1763,Z1763⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z259,(R Z4035 u117 117),Z7657,Z259⟩,⟨(R (R Z966 u84 84) u87 87),Z4943,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1959,(R Z5551 u109 109),Z1959,Z1959⟩,⟨Z2840,Z6604,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z424 65),(R Z4297 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5078 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5790 u109 109),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3071,Z6902,Z3071,Z3071⟩⟩,⟨⟨(R u28 Z560 28),Z4594,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5204 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2284,(R Z5868 u127 127),Z2284,Z2284⟩,⟨Z3495,Z7109,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,Z7384,(R u1 Z37 1)⟩,⟨Z795,Z4811,Z795,Z795⟩,⟨(R u100 Z1846 100),(R Z5413 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2643 116),Z6324,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4112,Z7719,(R u7 Z304 7)⟩,⟨Z1038,Z4973,Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z5577 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,Z6692,Z2888,Z2888⟩⟩,⟨⟨Z470,(R Z4339 u109 109),Z470,Z470⟩,⟨Z1322,(R (R Z5098 u84 84) u117 117),Z1322,Z1322⟩,⟨Z2210,(R Z5811 u117 117),Z2210,Z2210⟩,⟨(R u126 Z3302 126),Z6928,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4633 u109 109) u117 117),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 Z1563 32),(R Z5284 u127 127),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u126 Z2393 126),Z6004,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z7191,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,Z7460,(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4869,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5460 u117 117),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2697 116),Z6408,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4162 u84 84),Z7804,(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨(R Z2052 u36 36),Z5740,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2954 121),Z6784,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z490,Z4387,Z490,Z490⟩,⟨Z1385,(R Z5154 u84 84),Z1385,Z1385⟩,⟨Z2237,(R Z5830 u109 109),Z2237,Z2237⟩,⟨Z3357,Z6979,Z3357,Z3357⟩⟩,⟨⟨Z625,(R Z4679 u117 117),Z625,Z625⟩,⟨(R u1 Z1663 1),Z5325,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6076,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3615,Z7247,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3885,Z7579,(R Z164 u36 36)⟩,⟨Z908,(R (R Z4900 u117 117) u127 127),Z908,Z908⟩,⟨(R Z1920 u117 117),Z5497,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6484,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4199,Z7831,(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5055 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,(R Z5770 u117 117),Z2076,Z2076⟩,⟨(R u57 Z3019 57),Z6884,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z543,Z4527,Z543,Z543⟩,⟨(R u28 Z1403 28),(R (R Z5177 u84 84) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2264 u36 36),(R Z5848 u117 117),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3427,Z7030,Z3427,Z3427⟩⟩,⟨⟨Z679,Z4722,Z679,Z679⟩,⟨(R Z1734 u36 36),Z5379,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2487,Z6168,Z2487,Z2487⟩,⟨Z3668,Z7286,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,Z7298,(R u1 Z6 1)⟩,⟨Z687,Z4735,Z687,Z687⟩,⟨Z1744,Z5385,Z1744,Z1744⟩,⟨Z2500,Z6188,Z2500,Z2500⟩⟩,⟨⟨(R Z188 u84 84),(R Z3978 u84 84),Z7602,(R Z188 u84 84)⟩,⟨(R Z914 u84 84),(R Z4907 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1925,(R Z5504 u117 117),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6516,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4251 u127 127),Z7839,(R u71 Z370 71)⟩,⟨(R u32 Z1197 32),(R Z5062 u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),Z5776,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z6889,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z548,(R Z4551 u127 127),Z548,Z548⟩,⟨(R u28 Z1409 28),(R (R Z5183 u84 84) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u100 Z2273 100),Z5854,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3446,Z7044,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7366,(R u65 Z26 65)⟩,⟨(R u7 Z723 7),Z4778,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u36 36),(R Z5402 u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u54 Z2579 54),Z6268,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z271,Z4058,Z7672,Z271⟩,⟨(R u28 Z972 28),(R Z4948 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1975 u118 118),(R (R Z5562 u109 109) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2850,Z6636,Z2850,Z2850⟩⟩,⟨⟨Z436,Z4306,Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R Z5084 u84 84) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2185,Z5796,Z2185,Z2185⟩,⟨(R Z3120 u92 92),Z6911,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4607 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1490,(R Z5227 u109 109),Z1490,Z1490⟩,⟨Z2291,Z5956,Z2291,Z2291⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,Z7394,(R u1 Z42 1)⟩,⟨(R Z806 u79 79),Z4849,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u100 Z1851 100),Z5420,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2649 116),Z6348,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4126 u84 84),Z7772,(R u7 Z310 7)⟩,⟨Z1054,Z5007,Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z5582 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2922 116),Z6727,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z478,Z4347,Z478,Z478⟩,⟨Z1341,(R Z5108 u84 84),Z1341,Z1341⟩,⟨Z2222,(R Z5818 u109 109),Z2222,Z2222⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4646 u109 109) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5300,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2404,Z6028,Z2404,Z2404⟩,⟨Z3581,Z7199,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z7467,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z4882 u109 109) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5473 u109 109),Z1876,Z1876⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6432,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4170 u84 84),Z7814,(R u7 Z338 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5043 u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2058,Z5750,Z2058,Z2058⟩,⟨(R u121 Z2959 121),Z6832,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,Z4402,Z514,Z514⟩,⟨(R Z1390 u92 92),(R Z5160 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,(R Z5835 u109 109),Z2242,Z2242⟩,⟨Z3380,Z7005,Z3380,Z3380⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z4699,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5365 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z6104,Z2454,Z2454⟩,⟨Z3635,Z7264,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,Z7306,(R u1 Z14 1)⟩,⟨(R Z701 u94 94),Z4748,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1752 100),(R Z5389 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2504,Z6212,Z2504,Z2504⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3991,Z7627,(R u7 (R u1 Z206 1) 7)⟩,⟨Z938,(R (R Z4917 u84 84) u117 117),Z938,Z938⟩,⟨(R u54 Z1936 54),(R Z5534 u109 109),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2826,Z6572,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),Z4270,Z7850,(R u1 Z392 1)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5067 u84 84),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z5781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z6894,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z553,Z4567,Z553,Z553⟩,⟨(R u28 Z1414 28),(R (R Z5188 u84 84) u117 117),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2277 100),Z5860,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3454,Z7067,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7372,(R u65 Z30 65)⟩,⟨(R u32 Z770 32),Z4793,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1794 100),Z5406,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2626,Z6284,Z2626,Z2626⟩⟩,⟨⟨Z292,Z4083,Z7701,Z292⟩,⟨(R u28 Z978 28),Z4952,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1984 7),(R Z5568 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6656,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z456,Z4313,Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z5088 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z5803 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3202 126),Z6920,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z576,(R Z4618 u127 127),Z576,Z576⟩,⟨(R Z1498 u94 94),(R Z5264 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5972,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z7167,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,Z7420,(R u65 Z63 65)⟩,⟨Z811,Z4859,Z811,Z811⟩,⟨(R u100 Z1855 100),Z5426,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2657,Z6368,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z316 7),(R Z4131 u84 84),Z7783,(R u7 Z316 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5021 u109 109),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5586 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6744,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z482,Z4359,Z482,Z482⟩,⟨(R u28 Z1349 28),(R (R Z5114 u84 84) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2228,(R Z5823 u109 109),Z2228,Z2228⟩,⟨Z3328,Z6965,Z3328,Z3328⟩⟩,⟨⟨Z606,(R Z4659 u117 117),Z606,Z606⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5310,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨Z2413,Z6040,Z2413,Z2413⟩,⟨Z3593,Z7224,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7478,(R u71 (R u65 Z125 65) 71)⟩,⟨Z879,Z4887,Z879,Z879⟩,⟨Z1893,(R Z5483 u109 109),Z1893,Z1893⟩,⟨(R u54 Z2723 54),Z6452,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4178 u84 84),Z7820,(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5047 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),Z5758,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2963 121),Z6852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4408 u117 117),Z519,Z519⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2248,Z5840,Z2248,Z2248⟩,⟨Z3386,Z7019,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z4707 u127 127),Z657,Z657⟩,⟨(R u65 Z1700 65),(R Z5369 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6124,Z2472,Z2472⟩,⟨Z3647,Z7272,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7338,(R u1 Z18 1)⟩,⟨(R u7 Z707 7),(R Z4757 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R Z5394 u109 109),Z1756,Z1756⟩,⟨(R u57 Z2518 57),Z6232,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4014,Z7654,(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z4935,Z943,Z943⟩,⟨Z1954,Z5545,Z1954,Z1954⟩,⟨Z2836,Z6588,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),Z4287,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z5072 u84 84) u127 127),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2151,Z5786,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6898,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z557,(R Z4586 u127 127),Z557,Z557⟩,⟨Z1461,(R (R Z5192 u84 84) u127 127),Z1461,Z1461⟩,⟨Z2281,(R (R Z5865 u117 117) u127 127),Z2281,Z2281⟩,⟨Z3471,Z7079,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7379,(R u65 Z34 65)⟩,⟨(R u32 Z777 32),(R Z4798 u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1805,Z5410,Z1805,Z1805⟩,⟨(R Z2634 u52 52),Z6304,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z296,(R Z4107 u117 117),Z7714,Z296⟩,⟨(R u28 Z987 28),(R Z4965 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),Z5574,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z6676,Z2878,Z2878⟩⟩,⟨⟨Z462,Z4330,Z462,Z462⟩,⟨Z1288,(R (R Z5094 u84 84) u109 109),Z1288,Z1288⟩,⟨Z2200,Z5808,Z2200,Z2200⟩,⟨(R (R Z3233 u61 61) u64 64),Z6925,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z583,(R Z4627 u109 109),Z583,Z583⟩,⟨(R u32 Z1557 32),(R Z5273 u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u126 Z2388 126),Z5988,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3527,Z7185,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,Z7443,(R u65 Z67 65)⟩,⟨(R u65 Z840 65),Z4865,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),Z5455,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2693 116),Z6392,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4150 u84 84),Z7798,(R u71 Z322 71)⟩,⟨(R u54 Z1089 54),(R Z5030 u109 109),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2030,(R (R Z5731 u109 109) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2950 121),Z6760,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z487,(R Z4367 u127 127),Z487,Z487⟩,⟨Z1379,(R Z5150 u84 84),Z1379,Z1379⟩,⟨Z2234,(R (R Z5827 u109 109) u127 127),Z2234,Z2234⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩,⟨⟨Z620,(R Z4670 u127 127),Z620,Z620⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5320,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2426,Z6056,Z2426,Z2426⟩,⟨Z3610,Z7242,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z158,Z3882,Z7485,Z158⟩,⟨Z897,Z4892,Z897,Z897⟩,⟨Z1898,(R Z5493 u127 127),Z1898,Z1898⟩,⟨(R Z2745 u61 61),Z6472,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4186 u84 84) u127 127),Z7826,(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5052 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,(R (R Z5764 u109 109) u117 117),Z2072,Z2072⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6875,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z535,(R Z4419 u127 127),Z535,Z535⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5173 u84 84),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2255,Z5844,Z2255,Z2255⟩,⟨Z3422,Z7024,Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4716 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1706,Z5375,Z1706,Z1706⟩,⟨Z2481,Z6148,Z2481,Z2481⟩,⟨Z3663,Z7279,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7346,(R u65 Z22 65)⟩,⟨(R u7 Z716 7),(R Z4762 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6248,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z4042,Z7659,Z267⟩,⟨(R Z967 u84 84),(R Z4944 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1963,(R Z5558 u127 127),Z1963,Z1963⟩,⟨Z2842,Z6612,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z427 65),(R Z4298 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z5079 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5791 u109 109),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6905,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4595,Z561,Z561⟩,⟨(R (R Z1472 u30 30) u61 61),Z5205,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u100 Z2285 100),(R Z5869 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3498,Z7127,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z7388,(R u1 Z38 1)⟩,⟨Z797,(R Z4812 u127 127),Z797,Z797⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5414 u117 117) u127 127),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2644 116),Z6328,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4114,Z7723,(R u7 Z305 7)⟩,⟨Z1044,(R Z4975 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5578,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2910 116),Z6700,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z472,(R Z4340 u109 109),Z472,Z472⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5099 u84 84),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2212,(R Z5812 u117 117),Z2212,Z2212⟩,⟨(R u126 Z3304 126),Z6929,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z594,(R (R Z4635 u109 109) u117 117),Z594,Z594⟩,⟨Z1566,(R (R Z5288 u109 109) u117 117),Z1566,Z1566⟩,⟨(R u126 Z2394 126),Z6008,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3550,Z7193,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z7462,(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4874,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5463 u127 127),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6416,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z334,(R Z4163 u84 84),Z7808,Z334⟩,⟨Z1108,(R Z5038 u117 117),Z1108,Z1108⟩,⟨(R Z2053 u36 36),Z5741,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),Z6789,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,(R Z4390 u109 109),Z491,Z491⟩,⟨Z1386,(R (R Z5156 u84 84) u127 127),Z1386,Z1386⟩,⟨Z2238,(R (R Z5831 u109 109) u127 127),Z2238,Z2238⟩,⟨Z3359,Z6981,Z3359,Z3359⟩⟩,⟨⟨Z631,Z4683,Z631,Z631⟩,⟨(R u1 Z1666 1),Z5334,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6080,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3618,Z7257,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3886,Z7584,(R Z165 u36 36)⟩,⟨Z909,Z4901,Z909,Z909⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5498 u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6492,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4200,Z7833,(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5056 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,Z5771,Z2080,Z2080⟩,⟨(R u57 Z3020 57),Z6885,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4531,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5179 u84 84) u117 117),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2269,(R (R Z5849 u117 117) u127 127),Z2269,Z2269⟩,⟨Z3428,Z7031,Z3428,Z3428⟩⟩,⟨⟨Z680,(R Z4727 u127 127),Z680,Z680⟩,⟨(R Z1735 u36 36),Z5380,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2489,Z6172,Z2489,Z2489⟩,⟨Z3670,Z7287,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,Z7300,(R u1 Z7 1)⟩,⟨Z689,Z4744,Z689,Z689⟩,⟨(R u100 Z1749 100),(R Z5386 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2501,Z6192,Z2501,Z2501⟩⟩,⟨⟨Z194,(R Z3979 u84 84),Z7604,Z194⟩,⟨Z917,(R Z4911 u84 84),Z917,Z917⟩,⟨(R u54 Z1927 54),(R (R Z5505 u117 117) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6520,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z386,Z4254,Z7843,Z386⟩,⟨(R u32 Z1200 32),(R Z5064 u84 84),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z6890,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4554,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5184 u84 84),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2274,(R Z5857 u117 117),Z2274,Z2274⟩,⟨Z3449,Z7049,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7367,(R u65 Z27 65)⟩,⟨(R u7 Z725 7),Z4781,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u36 36),Z5403,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2602 116),Z6272,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z287,Z4063,Z7674,Z287⟩,⟨Z973,Z4949,Z973,Z973⟩,⟨(R Z1976 u118 118),(R Z5563 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2851,Z6640,Z2851,Z2851⟩⟩,⟨⟨Z440,Z4308,Z440,Z440⟩,⟨(R u121 Z1271 121),(R Z5085 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2186,Z5799,Z2186,Z2186⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6912,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u28 Z566 28),Z4610,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1495 u94 94),(R Z5231 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2310,Z5960,Z2310,Z2310⟩,⟨Z3506,Z7158,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,Z7408,(R u1 Z43 1)⟩,⟨(R (R Z807 u79 79) u96 96),Z4852,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5422,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2651,Z6352,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),(R Z4127 u84 84),Z7775,(R u7 Z312 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5015,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5583 u117 117) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2923 116),Z6731,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z479,Z4350,Z479,Z479⟩,⟨(R u28 Z1343 28),(R Z5110 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2223,(R (R Z5819 u109 109) u117 117),Z2223,Z2223⟩,⟨Z3322,Z6941,Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R Z4647 u109 109) u127 127),Z599,Z599⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5301,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2406,Z6030,Z2406,Z2406⟩,⟨Z3585,Z7201,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7469,(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z4883,Z859,Z859⟩,⟨Z1879,(R Z5477 u117 117),Z1879,Z1879⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6436,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4171 u84 84),Z7816,(R u7 Z339 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5044,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2059,(R Z5753 u109 109),Z2059,Z2059⟩,⟨(R u121 Z2960 121),Z6835,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z515,(R Z4405 u117 117),Z515,Z515⟩,⟨(R Z1391 u92 92),(R (R Z5161 u84 84) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2243,(R (R Z5836 u109 109) u127 127),Z2243,Z2243⟩,⟨Z3382,Z7008,Z3382,Z3382⟩⟩,⟨⟨Z652,Z4702,Z652,Z652⟩,⟨(R u65 Z1694 65),Z5366,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6108,Z2459,Z2459⟩,⟨Z3642,Z7265,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z7328,(R u1 Z15 1)⟩,⟨(R Z702 u94 94),(R Z4751 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1753 100),(R Z5390 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2505,Z6216,Z2505,Z2505⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3996,Z7629,(R u7 (R u1 Z207 1) 7)⟩,⟨Z940,(R Z4918 u84 84),Z940,Z940⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨Z2827,Z6576,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),Z4278,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5069 u84 84) u117 117),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R Z5783 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z6895,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4575 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1418 28),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2278,(R Z5861 u127 127),Z2278,Z2278⟩,⟨Z3456,Z7073,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7376,(R u65 Z31 65)⟩,⟨Z771,(R Z4795 u117 117),Z771,Z771⟩,⟨(R u100 Z1796 100),(R Z5407 u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2629,Z6292,Z2629,Z2629⟩⟩,⟨⟨Z293,(R Z4091 u109 109),Z7704,Z293⟩,⟨(R u28 Z981 28),Z4955,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1986 7),Z5570,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6660,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z459,Z4315,Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5091 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z5804,Z2194,Z2194⟩,⟨(R u126 (R (R Z3210 u94 94) u118 118) 126),Z6921,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R u126 (R (R Z3210 u94 94) u118 118) 126)⟩⟩,⟨⟨Z577,(R Z4619 u127 127),Z577,Z577⟩,⟨Z1499,Z5265,Z1499,Z1499⟩,⟨(R (R Z2320 u46 46) u61 61),Z5976,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z7171,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,Z7425,(R u65 Z64 65)⟩,⟨(R u1 Z814 1),Z4861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5427 u117 117),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2658,Z6376,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),(R Z4132 u84 84),Z7786,(R u7 Z317 7)⟩,⟨Z1076,Z5022,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z5715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6745,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,Z4362,Z483,Z483⟩,⟨(R u28 Z1350 28),(R Z5142 u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2230,(R (R Z5824 u109 109) u117 117),Z2230,Z2230⟩,⟨Z3333,Z6968,Z3333,Z3333⟩⟩,⟨⟨Z609,(R Z4660 u117 117),Z609,Z609⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5312 u127 127),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2415,Z6044,Z2415,Z2415⟩,⟨Z3594,Z7226,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,Z7480,(R u71 (R u65 Z126 65) 71)⟩,⟨Z885,(R Z4888 u127 127),Z885,Z885⟩,⟨Z1894,(R (R Z5484 u109 109) u117 117),Z1894,Z1894⟩,⟨(R u54 Z2729 54),Z6460,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4182 u84 84),Z7822,(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5048,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z5759,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2964 121),Z6855,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z522,Z4411,Z522,Z522⟩,⟨(R u28 Z1396 28),(R (R Z5170 u84 84) u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2249,Z5841,Z2249,Z2249⟩,⟨Z3388,Z7021,Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z4711 u117 117),Z663,Z663⟩,⟨(R u65 Z1701 65),Z5370,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6128,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,Z7273,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7339,(R u65 Z19 65)⟩,⟨(R u7 Z710 7),(R Z4758 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R Z5395 u109 109),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6236,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4022,Z7655,(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z4937,Z958,Z958⟩,⟨Z1955,(R Z5547 u117 117),Z1955,Z1955⟩,⟨Z2838,Z6592,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5073 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5787 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z6900,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4587 u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5198,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u100 Z2282 100),Z5866,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3472,Z7104,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7382,Z35⟩,⟨(R u32 Z778 32),Z4799,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1817,(R Z5411 u127 127),Z1817,Z1817⟩,⟨(R Z2635 u52 52),Z6308,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z297,(R Z4108 u117 117),Z7715,Z297⟩,⟨Z1023,Z4968,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5575,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u54 Z2881 54),Z6680,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z467,Z4332,Z467,Z467⟩,⟨(R u28 Z1302 28),(R Z5095 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2206,Z5809,Z2206,Z2206⟩,⟨(R (R Z3234 u61 61) u64 64),Z6926,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z585,(R Z4630 u109 109),Z585,Z585⟩,⟨(R u32 Z1560 32),Z5275,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u126 Z2390 126),Z5996,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3533,Z7187,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,Z7457,(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4866,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5456 u109 109),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2694 116),Z6400,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4154 u84 84),Z7799,(R u71 Z326 71)⟩,⟨(R Z1097 u30 30),(R (R Z5032 u109 109) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2044,(R Z5734 u117 117),Z2044,Z2044⟩,⟨(R u121 Z2952 121),Z6761,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z488,(R Z4368 u127 127),Z488,Z488⟩,⟨Z1381,(R Z5151 u84 84),Z1381,Z1381⟩,⟨Z2235,(R (R Z5828 u109 109) u117 117),Z2235,Z2235⟩,⟨Z3353,Z6977,Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z4671 u127 127),Z621,Z621⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5321,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2427,Z6060,Z2427,Z2427⟩,⟨Z3613,Z7243,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z162,Z3883,Z7487,Z162⟩,⟨Z899,(R Z4898 u117 117),Z899,Z899⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5495 u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6476,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4187 u84 84) u127 127),Z7827,(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R Z5053 u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2073 100),(R Z5765 u109 109),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6878,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4420 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z5174 u84 84) u117 117),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2258,Z5845,Z2258,Z2258⟩,⟨Z3424,Z7026,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4719 u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z5376,Z1712,Z1712⟩,⟨Z2485,Z6152,Z2485,Z2485⟩,⟨Z3665,Z7283,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7348,(R u65 Z23 65)⟩,⟨(R u7 Z719 7),(R Z4765 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,(R Z5399 u117 117),Z1779,Z1779⟩,⟨(R u121 Z2548 121),Z6252,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,(R Z4046 u127 127),Z7660,Z268⟩,⟨(R (R Z968 u84 84) u87 87),Z4945,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1971 u118 118),(R Z5559 u109 109),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2843,Z6620,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z428 65),(R Z4299 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5080 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2177,(R (R Z5792 u109 109) u117 117),Z2177,Z2177⟩,⟨(R u116 Z3102 116),Z6906,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u28 Z562 28),Z4598,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1484,Z5206,Z1484,Z1484⟩,⟨(R u100 Z2286 100),(R (R Z5870 u117 117) u127 127),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3500,Z7141,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z7389,(R u1 Z39 1)⟩,⟨Z799,(R Z4818 u109 109),Z799,Z799⟩,⟨(R u100 Z1848 100),Z5415,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2645 116),Z6332,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4119 u127 127),Z7726,(R u7 Z306 7)⟩,⟨Z1046,Z4976,Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5579,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2911 116),Z6708,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z473,Z4342,Z473,Z473⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5100 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2217,Z5814,Z2217,Z2217⟩,⟨(R (R Z3315 u96 96) u127 127),Z6931,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4636 u109 109) u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1568,(R Z5290 u109 109),Z1568,Z1568⟩,⟨(R Z2396 u109 109),Z6012,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3563,Z7195,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z87,Z3858,Z7463,Z87⟩,⟨(R u65 Z851 65),(R Z4875 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1866 100),Z5466,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6420,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4166 u84 84),Z7809,(R u7 Z335 7)⟩,⟨Z1114,Z5039,Z1114,Z1114⟩,⟨Z2054,(R Z5746 u127 127),Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z6802,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z492,(R Z4391 u109 109),Z492,Z492⟩,⟨Z1387,(R (R Z5157 u84 84) u109 109),Z1387,Z1387⟩,⟨Z2239,(R (R Z5832 u109 109) u117 117),Z2239,Z2239⟩,⟨Z3372,Z6985,Z3372,Z3372⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4686,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5336 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6084,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3620,Z7258,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3918,Z7585,(R Z166 u36 36)⟩,⟨Z910,(R Z4904 u84 84),Z910,Z910⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5499 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6500,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4227,Z7834,(R u71 Z367 71)⟩,⟨Z1182,(R Z5057 u84 84),Z1182,Z1182⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6886,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4539 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5180 u84 84),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2270 100),Z5850,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3430,Z7033,Z3430,Z3430⟩⟩,⟨⟨Z682,(R Z4730 u127 127),Z682,Z682⟩,⟨(R u100 Z1739 100),(R Z5382 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2495,Z6176,Z2495,Z2495⟩,⟨Z3689,Z7291,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39461 ok39461)
