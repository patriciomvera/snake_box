import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25050 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131955623329876) (lf 286725) (lf 286725)) (node (lf 1351106279510458404) (lf 900819987475267638) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972254741) (lf 1130504672948715562) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7453367401470543560740) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479126669) (lf 8486403079600620503068) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407855638) (lf 1053952272424058952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066907) (lf 720650714149552136) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326247) (lf 972885278631592004) (lf 3326247) (lf 3326247))) (node (node (lf 10404369013426366930962) (lf 112158642372648) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 104466222612656) (lf 1053962168028708954) (lf 104466222612656) (lf 104466222612656)) (node (lf 1892455) (lf 6051252709085342334988) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 99517413499043) (lf 8634058105779951190060) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745161) (lf 1130514566540247052) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856929895) (lf 8191183112428646236180) (lf 62129856929895) (lf 62129856929895)) (lf 119857237147676))) (node (node (node (lf 1597587) (lf 14630764634) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 8486529194683838267446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834291348) (lf 1130525564609478712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056413) (lf 7231952430489609371686) (lf 2056413) (lf 2056413))) (node (node (lf 10805715085) (lf 1035913683048071196) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 9150611993433217990732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 8191102041038283653128) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 1279038238836817932) (lf 1080990361923141672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 131949851967584) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755045) (lf 7969759128750899150860) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 1324114368224616482) (lf 9150666019036560490540) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 129207314800843) (lf 1130500273559961622) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211049) (lf 8191147084731138834454) (lf 7584211049) (lf 7584211049)) (lf 116559775957036))) (node (node (node (lf 13221568645) (lf 136355548954736) (lf 13221568645) (lf 13221568645)) (node (lf 3557187619) (lf 981886981804605498) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 1130534361910591562) (lf 1777753) (lf 1777753)) (node (lf 925793) (lf 999890383721447462) (lf 925793) (lf 925793))) (node (node (lf 14161240211) (lf 810742494416699432) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 1080980466318442580) (lf 105016045559979) (lf 105016045559979)) (node (lf 794713) (lf 8191237149027105013768) (lf 794713) (lf 794713)) (lf 3227973)) (node (node (lf 516129) (lf 7896026213243641315372) (lf 516129) (lf 516129)) (node (lf 125908377247941) (lf 1080992561886003306) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 693635711173345300) (lf 66528037642281) (lf 66528037642281)) (lf 3187075)) (node (node (lf 57728185999399) (lf 8633995059783214399540) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793849485) (lf 137999044902938) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056437) (lf 6493992592248802672672) (lf 2056437) (lf 2056437)) (lf 112162400469046))) (node (node (node (lf 79174032212100) (lf 8486276978811053899804) (lf 79174032212100) (lf 79174032212100)) (node (lf 11363446580124630417428) (lf 9150548940839411433544) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 136903762043081) (lf 6051198663690790535176) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195149) (lf 7453367412465659838520) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 1080962874132037672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12684992669) (lf 117656200675414) (lf 12684992669) (lf 12684992669)) (node (lf 8634112179769926238370) (lf 6493920523659648335884) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539277)) (node (node (lf 11476967587) (lf 8855355984270085161004) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 137997836664840) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498250) (lf 7969732111551181389844) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 981886982677020730)) (node (node (lf 1342130966025822242) (lf 98964503003188) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1728595) (lf 1130504672546062372) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7969741127546529169444) (lf 2007269) (lf 2007269)) (lf 117661166649416)))) (node (node (node (node (lf 1161964990027153412) (lf 14362083414) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 97318390292621) (lf 9150503894947532996662) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 1130525563669954602) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 66527500640313) (lf 972867685371658276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6346382602072256233604) (lf 918820094346887196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 954875277631717452) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 6789140484234552836104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 1071978764487606342) (lf 3195179) (lf 3195179))) (node (node (lf 120409073868947) (lf 116556688949288) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 1053967664244621408) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 720652910891106316) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 125906229502117) (lf 1026915279752134700) (lf 125906229502117) (lf 125906229502117)) (node (lf 14497161352) (lf 1130488178797658132) (lf 14497161352) (lf 14497161352)) (node (lf 13503584177088541573222) (lf 855765300040679444) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 131951865233436))) (node (node (node (lf 872488965) (lf 16107044960) (lf 872488965) (lf 872488965)) (node (lf 62125695672361) (lf 1035927978309894198) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 138001460543550) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941693) (lf 8191183122324250886182) (lf 1941693) (lf 1941693))) (node (node (lf 11879587985) (lf 85770363469852) (lf 11879587985) (lf 11879587985)) (node (lf 66524279136309) (lf 1035940072937799756) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451415) (lf 6789194527430081380360) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 121506840682651) (lf 128651317035048) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926681079912863791333380) (lf 1035953267077333092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 7453313345080875483148) (lf 62129454243913) (lf 62129454243913)) (lf 3244399)) (node (node (lf 126455045701766) (lf 819754094670823476) (lf 126455045701766) (lf 126455045701766)) (node (lf 8634058124478226456714) (lf 1130525562327777302) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175186156) (lf 8191210135125922136086) (lf 16175186156) (lf 16175186156)) (lf 128654404042796))) (node (node (node (lf 11074183301) (lf 810733698323644444) (lf 11074183301) (lf 11074183301)) (node (lf 12148170915) (lf 8855473085556978401338) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 1130534363252768862) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 7969786166841337839658) (lf 3227907) (lf 3227907))) (node (node (lf 10182836931262867980292) (lf 963864884028997672) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 1035944470984310868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 74773770584072) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 778267) (lf 9150404810258172526636) (lf 778267) (lf 778267)) (node (lf 8412670172896167502018) (lf 1130484879457419272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807456308923179341512744) (lf 6125039689778361270292) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3539327)) (node (node (lf 57727649128485) (lf 8412670159695316156468) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 1130496975696117792) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056439) (lf 6494001599448057430048) (lf 2056439) (lf 2056439)) (lf 12214599734))) (node (node (node (lf 109960827576454) (lf 810733701276532764) (lf 109960827576454) (lf 109960827576454)) (node (lf 99517816152213) (lf 1026930672914923592) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006221000) (lf 7010429355525432049672) (lf 136354006221000) (lf 136354006221000)) (node (lf 3227925) (lf 999900278654812216) (lf 3227925) (lf 3227925))) (node (node (lf 5838921751) (lf 1026920777309929512) (lf 5838921751) (lf 5838921751)) (node (lf 12819325111) (lf 1117010363788755030) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727339076) (lf 666609715362562060) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3293521)) (node (node (lf 12013854883) (lf 954857685445673004) (lf 12013854883) (lf 12013854883)) (node (lf 7047028807) (lf 137997836943368) (lf 7047028807) (lf 7047028807)) (node (lf 16175177963) (lf 6789149498030877360148) (lf 16175177963) (lf 16175177963)) (lf 136348502524000)) (node (node (lf 129205167038635) (lf 1026919679543509044) (lf 129205167038635) (lf 129205167038635)) (node (lf 14430150867) (lf 1130534359360454692) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 765702101304426532) (lf 8121147447) (lf 8121147447)) (lf 13422805064)))) (node (node (node (node (lf 1597573) (lf 131955757547606) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 963870382258569270) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 138000521019440) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437688) (lf 972867686445547556) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7527046286980775231620) (lf 954848891365916700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617327796375) (lf 981896875395989580) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 738665112659066888) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 1071978764487688286) (lf 3457325) (lf 3457325))) (node (node (lf 8043618171440365453450) (lf 128649974775848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161584323) (lf 1053968763756265568) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 7969732107153134878732) (lf 135805726941351) (lf 135805726941351)) (lf 3457381)) (node (node (lf 1026919682631049378) (lf 94566456492076) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979607107) (lf 1130507970007253012) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090855) (lf 6125057705276382412822) (lf 132507192090855) (lf 132507192090855)) (lf 13422362664))) (node (node (node (lf 1409392645) (lf 131956697071716) (lf 1409392645) (lf 1409392645)) (node (lf 11879686289) (lf 7896125300132025040954) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 138001460822078) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523735103) (lf 855775195645329446) (lf 8523735103) (lf 8523735103))) (node (node (lf 10134659219) (lf 8634112140179386712092) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 1117004866230616140) (lf 12416639157) (lf 12416639157)) (node (lf 122610177982670) (lf 7231952413996934955016) (lf 122610177982670) (lf 122610177982670)) (lf 3277113)) (node (node (lf 121506840682645) (lf 6862999537914772619308) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311491) (lf 1080989263351119972) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273269289) (lf 8191237151226128269324) (lf 57731273269289) (lf 57731273269289)) (lf 3359091)) (node (node (lf 26940786663461) (lf 7822320306140008218676) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996997) (lf 1130494776270176282) (lf 5167996997) (lf 5167996997)) (node (lf 16175169712) (lf 6125039693076896153626) (lf 16175169712) (lf 16175169712)) (lf 109963242962996))) (node (node (node (lf 1237127) (lf 85768349745180) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 1080966173606936634) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 5903588682303826657288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 855780693203468336) (lf 3383707) (lf 3383707))) (node (node (lf 117110136283283) (lf 1053936877918584872) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107381) (lf 981902372954128470) (lf 12685107381) (lf 12685107381)) (node (lf 15772459235) (lf 999873891047030792) (lf 15772459235) (lf 15772459235)) (lf 3162443)) (node (node (lf 158336117121052) (lf 900814489917128748) (lf 158336117121052) (lf 158336117121052)) (node (lf 8412670172895966150788) (lf 1130491476527284232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098570) (lf 7969714097152671875092) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1138784)) (node (node (lf 31339370061833) (lf 981883681256456244) (lf 31339370061833) (lf 31339370061833)) (node (lf 16040845519) (lf 1130514567882424352) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 828750299346173984) (lf 2056419) (lf 2056419)) (lf 131953610063926))) (node (node (node (lf 1400971) (lf 810733703289798684) (lf 1400971) (lf 1400971)) (node (lf 9002857884217955877012) (lf 8486529204579442917448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558297154224275530) (lf 6124994647185017716744) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 909828286778523704) (lf 3490077) (lf 3490077))) (node (node (lf 963870385950048390) (lf 963872580610506792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819341473) (lf 1080983764853325914) (lf 12819341473) (lf 12819341473)) (node (lf 1603338648727093284) (lf 666609717644263436) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473749)) (node (node (lf 8338730055520019054755) (lf 963864884700430380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286981) (lf 1130485979237498892) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 8191102047635353419796) (lf 16175177957) (lf 16175177957)) (lf 136348502573176)) (node (node (lf 1053944578930204810) (lf 1053941277307781172) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14698602707) (lf 1130504672680280102) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 7969786163542802956324) (lf 7986798679) (lf 7986798679)) (lf 126457528238156)))) (node (node (node (node (lf 1204363) (lf 125358956118106) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1035927976699232310) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 1130534360165761072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 6789194543922755797030) (lf 2056427) (lf 2056427))) (node (node (lf 1695883) (lf 8486484144393913319452) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 1080976068271931468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 7010510420318724866056) (lf 14832803997) (lf 14832803997)) (lf 3244337)) (node (node (lf 18143888236557) (lf 1080989262411497512) (lf 18143888236557) (lf 18143888236557)) (node (lf 1017928978064244931) (lf 1080992560946430048) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135255434215590) (lf 6789149493632830849036) (lf 135255434215590) (lf 135255434215590)) (lf 3457383)) (node (node (lf 1026919682631049348) (lf 1035922480751755308) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1486246157188948034) (lf 1130491477466808342) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 131957436268750) (lf 6789149499130388987926) (lf 131957436268750) (lf 131957436268750)) (lf 16107044904))) (node (node (node (lf 4630814725) (lf 15436071014) (lf 4630814725) (lf 4630814725)) (node (lf 131953275011216) (lf 8412679170193105797178) (lf 131953275011216) (lf 131953275011216)) (node (lf 999917878962176150) (lf 138003608223814) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1040497) (lf 999890383050162214) (lf 1040497) (lf 1040497))) (node (node (lf 10403111059) (lf 1053928083168247836) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 981901273442500692) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338137) (lf 855758700689211400) (lf 6510338137) (lf 6510338137)) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 8412526040109193527340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342661) (lf 9150666050922397696102) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500738633) (lf 6125012668180596998164) (lf 66527500738633) (lf 66527500738633)) (lf 3539315)) (node (node (lf 31339370061863) (lf 7822338320538517733428) (lf 31339370061863) (lf 31339370061863)) (node (lf 1495237412451287052) (lf 1130507970409906202) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 7969714100451206758426) (lf 811059) (lf 811059)) (lf 128654940913716))) (node (node (node (lf 145140366778372) (lf 6641602571436743295004) (lf 145140366778372) (lf 145140366778372)) (node (lf 1482805) (lf 954873078608461896) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498056) (lf 6493884492663606050824) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 855785088968278072) (lf 3260681) (lf 3260681))) (node (node (lf 117110136283269) (lf 819754091852234792) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548461) (lf 1026938369496318038) (lf 1548461) (lf 1548461)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363)) (lf 3375437)) (node (node (lf 2617548835) (lf 9150485875051465343020) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558448218178) (lf 1130500272620437512) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 131407546245323) (lf 6789140490831622602772) (lf 131407546245323) (lf 131407546245323)) (lf 94567328481320)) (node (node (lf 89464347826477860678582308) (lf 1035926877187604532) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7584096329) (lf 1130494776941264932) (lf 7584096329) (lf 7584096329)) (node (lf 1859763) (lf 6494001601647080685604) (lf 1859763) (lf 1859763)) (lf 128655343566906))) (node (node (node (lf 1206988891270258692) (lf 819740900531290140) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 34638441930775) (lf 8634112164368642523208) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350171) (lf 693629114103578632) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 1071957873766760504) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 1026930672914726952) (lf 6107144219) (lf 6107144219)) (node (lf 12685090993) (lf 8634112174264247173210) (lf 12685090993) (lf 12685090993)) (node (lf 1099008066820260004) (lf 6789095450437302304780) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227993)) (node (node (lf 55528357437477) (lf 9150548925446248644652) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 1130493675819008012) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 7010555462912068419604) (lf 15906676909) (lf 15906676909)) (lf 102265050841116)) (node (node (lf 26941055131685) (lf 7379535399074901999670) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 1130525563401519142) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 828752498369429540) (lf 16712130775) (lf 16712130775)) (lf 14227865684))))) (node (node (node (node (node (lf 548869) (lf 136353669906516) (lf 548869) (lf 548869)) (node (lf 1351104630041640972) (lf 900819989488533558) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1531272257522516036) (lf 1130507971483648042) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2039929) (lf 8191237164420267802660) (lf 2039929) (lf 2039929))) (node (node (lf 112711552868493) (lf 900805695837372444) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 9150666034429723279432) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 6125057697579801018376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408169) (lf 999906876395864132) (lf 3408169) (lf 3408169))) (node (node (lf 102814874558611) (lf 963886874261880872) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466222612640) (lf 1080983765792981082) (lf 104466222612640) (lf 104466222612640)) (node (lf 61029942616135) (lf 6125039685380314759180) (lf 61029942616135) (lf 61029942616135)) (lf 3490139)) (node (node (lf 125905692565667) (lf 8855419034664868462636) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 1103503963892465676) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826572574827) (lf 828743702276407316) (lf 69826572574827) (lf 69826572574827)) (lf 10469769244))) (node (node (node (lf 1597603) (lf 15301640288) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 8855464076158700388406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 138001058168888) (lf 1761367) (lf 1761367)) (node (lf 2056381) (lf 828753595599355942) (lf 2056381) (lf 2056381))) (node (node (lf 11879456909) (lf 1053928081825988636) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 1026932873683042380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 747672311913824264) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 1279039888305586188) (lf 1117019159478976552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55531042054213) (lf 136347898544224) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498697) (lf 792710504929165324) (lf 57731273498697) (lf 57731273498697)) (lf 3506539)) (node (node (lf 10847144912192706764834) (lf 1116987274044571692) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 129207314768067) (lf 1130504671606538262) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584210993) (lf 8191183113528157863958) (lf 7584210993) (lf 7584210993)) (lf 11543511084))) (node (node (node (lf 10000375941) (lf 16107159664) (lf 10000375941) (lf 10000375941)) (node (lf 3959873587) (lf 1080966172667281466) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 1130534362850115672) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 8781650069469870669862) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 819749693805658152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 1117009263874277460) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288929) (lf 882780300735184904) (lf 6510288929) (lf 6510288929)) (lf 3342661)) (node (node (lf 778273) (lf 819749696624312364) (lf 778273) (lf 778273)) (node (lf 117111747289221) (lf 1117021358905032810) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 7969687075554907602964) (lf 62129453998121) (lf 62129453998121)) (lf 3219847)) (node (node (lf 57727112241161) (lf 9150503893848021368884) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793800333) (lf 1130534358689366042) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 7969732118148251156512) (lf 2007267) (lf 2007267)) (lf 116560447045686))) (node (node (node (lf 900799099506311300) (lf 774704906270769180) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387137825643986964) (lf 963880279876485192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762026697) (lf 6124985639985762959368) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244301) (lf 8191237175415384080440) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 1116991671687872552) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 1026938371241181270) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 6789068428839538032652) (lf 1876069) (lf 1876069)) (lf 3178833)) (node (node (lf 12013838499) (lf 9150503889449974857772) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 1130514566271811592) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234498218) (lf 8191093040436098662420) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 981896878281670732)) (node (node (lf 1342130966965354539) (lf 8486529193584326639668) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5839167571) (lf 1130507971080994852) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 8191102056431446442020) (lf 2007253) (lf 2007253)) (lf 13422559304)))) (node (node (node (node (lf 1138821) (lf 125358687682646) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 918834387998048310) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1130534359763107882) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543862660726840) (lf 90166933372964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7526974222789667537028) (lf 954848889352650780) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669479) (lf 954875279644983372) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 738665110377365512) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 130849266532422) (lf 3244331) (lf 3244331))) (node (node (lf 837755303000948874) (lf 117654187327528) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 1080989262411497568) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 7969714092754625363980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461)) (node (node (lf 125905692565637) (lf 1035922479141093420) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746287240) (lf 1103469879568367636) (lf 118760746287240) (lf 118760746287240)) (node (lf 1648379043718709350) (lf 8191327227616722354196) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 10470015004))) (node (node (node (lf 1409359877) (lf 16643981408) (lf 1409359877) (lf 1409359877)) (node (lf 167129056116776) (lf 1053942376819408950) (lf 167129056116776) (lf 167129056116776)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 828753597881057318) (lf 1810621) (lf 1810621))) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 9150639015030982262860) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523604059) (lf 7010555456314998652936) (lf 8523604059) (lf 8523604059)) (lf 3359031)) (node (node (lf 86322065875085) (lf 1117024657037197352) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853827) (lf 9150639028225121796196) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243881) (lf 8191183108030599725068) (lf 62129454243881) (lf 62129454243881)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 8412535051706494795828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 1130534358420930582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507124990128) (lf 855766399552307222) (lf 132507124990128) (lf 132507124990128)) (lf 131952938975276))) (node (node (node (lf 13221666949) (lf 837755296490520604) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1035930177333149754) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 138004682096744) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 8781478934883053535274) (lf 3252619) (lf 3252619))) (node (node (lf 10182981046450943836164) (lf 981879282806915112) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 1053958869493825620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181475939) (lf 1071931485487415304) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 516119) (lf 819749698637578284) (lf 516119) (lf 516119)) (node (lf 7822338331541218279556) (lf 1130485978969063432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 6789122476433113088020) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 1105960)) (node (node (lf 31338833158153) (lf 8486457135990288580660) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097415308) (lf 1130504672277626912) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023651) (lf 6789149504627947126816) (lf 2023651) (lf 2023651)) (lf 125356540198966))) (node (node (node (lf 109960827576452) (lf 8412526031313100505116) (lf 109960827576452) (lf 109960827576452)) (node (lf 101716973625493) (lf 1080973869248675912) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354006204616) (lf 7969660047360073564168) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326229) (lf 101162049650744) (lf 3326229) (lf 3326229))) (node (node (lf 1252047979033059346) (lf 1035927976698888232) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12819316918) (lf 1026940568519573594) (lf 12819316918) (lf 12819316918)) (node (lf 1603338648727339044) (lf 7453151215494289850380) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342673)) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 4899528713) (lf 1130534357481406472) (lf 4899528713) (lf 4899528713)) (node (lf 15906726117) (lf 7231871355800711905300) (lf 15906726117) (lf 15906726117)) (lf 136348770959456)) (node (node (lf 129205167022243) (lf 8634112153373526245428) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698586323) (lf 1130496976098770982) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 7969759141945038684196) (lf 8523800679) (lf 8523800679)) (lf 117661435084876)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 963870384271835190) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237781) (lf 1130514568956166192) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 999889284209819684) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187979) (lf 963856088607408156) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 1026932871938179148) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 8781388844198808289288) (lf 14832853197) (lf 14832853197)) (lf 3522861)) (node (node (lf 981886983751221386) (lf 136347495694376) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235326147) (lf 1080990361923141728) (lf 15235326147) (lf 15235326147)) (node (lf 135255904018658) (lf 8191093036038052151308) (lf 135255904018658) (lf 135255904018658)) (lf 3506533)) (node (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1486237360156401730) (lf 1103503964429336596) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 132507192090831) (lf 6789140491931134230550) (lf 132507192090831) (lf 132507192090831)) (lf 786472))) (node (node (node (lf 2483134469) (lf 15301853284) (lf 2483134469) (lf 2483134469)) (node (lf 16174686381) (lf 8486421110491804434490) (lf 16174686381) (lf 16174686381)) (node (lf 122609976631447) (lf 1130534361105285182) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826438225983) (lf 882796791127900198) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 8855473069064303984668) (lf 10403094675) (lf 10403094675)) (node (lf 136901614297269) (lf 963886874932985940) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967062742) (lf 828737102924939272) (lf 14967062742) (lf 14967062742)) (lf 3359035)) (node (node (lf 6936696433977169445004) (lf 7527082324569524437036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125908377182403) (lf 1117018060370149476) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642341) (lf 8781532961585907662860) (lf 66528037642341) (lf 66528037642341)) (lf 3424627)) (node (node (lf 31338833174565) (lf 900818887963639860) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996941) (lf 1130496975293464602) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 6789122479731647971354) (lf 974931) (lf 974931)) (lf 12080382004))) (node (node (node (lf 1368199) (lf 1026906483658653724) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 918844281589432392) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 6051162634893771505672) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 999895880608301104) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626117) (lf 1080958476085461032) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685107373) (lf 8412697199984778100822) (lf 12685107373) (lf 12685107373)) (node (lf 15369789635) (lf 1071931485487693832) (lf 15369789635) (lf 15369789635)) (lf 3195211)) (node (node (lf 10805813393) (lf 8486403088396713525292) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167501956) (lf 1130493675550572552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545428901930) (lf 6125057704176870785044) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1106046)) (node (node (lf 57728186064937) (lf 8486484157588052852788) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510190665) (lf 1130525562998865952) (lf 6510190665) (lf 6510190665)) (node (lf 2056403) (lf 87967910117408) (lf 2056403) (lf 2056403)) (lf 12214845494))) (node (node (node (lf 1663115) (lf 6863008536317934354460) (lf 1663115) (lf 1663115)) (node (lf 9002857885867424645268) (lf 8855464086054305038408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275482) (lf 675614715594063880) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 972878681561825336) (lf 3522845) (lf 3522845))) (node (node (lf 117659959222406) (lf 1035930175722176552) (lf 117659959222406) (lf 117659959222406)) (node (lf 12819308721) (lf 1117012562409160794) (lf 12819308721) (lf 12819308721)) (node (lf 130307497681093) (lf 8781316788803793485836) (lf 130307497681093) (lf 130307497681093)) (lf 3490133)) (node (node (lf 1351717) (lf 8412679162496524402732) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 1130488178260787212) (lf 7047028805) (lf 7047028805)) (node (lf 16175177933) (lf 747678908983590932) (lf 16175177933) (lf 16175177933)) (lf 136348771008632)) (node (node (lf 8633913990596238000266) (lf 9150666023434607001652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134467) (lf 1130507971215212582) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 792723701350400036) (lf 7986798647) (lf 7986798647)) (lf 131955086458956)))) (node (node (node (node (lf 1335435) (lf 126458467762266) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1053942375477149750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 1130507972423172152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 7010555472807673069606) (lf 2056411) (lf 2056411))) (node (node (lf 1695879) (lf 8634058096983858167836) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 1117004865827766348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 7231871349203642138632) (lf 14832738461) (lf 14832738461)) (lf 3309873)) (node (node (lf 15944730714125) (lf 1117018059967332392) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1117021358502264928) (lf 1613893) (lf 1613893)) (node (lf 135255904018598) (lf 8191102043237306908684) (lf 135255904018598) (lf 135255904018598)) (lf 3309929)) (node (node (lf 1368103) (lf 8855491092258906521644) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1130493676490096662) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 8191102048734865047574) (lf 131957436235982) (lf 131957436235982)) (lf 1032232))) (node (node (node (lf 9463472261) (lf 131957099724906) (lf 9463472261) (lf 9463472261)) (node (lf 1466419) (lf 8855401027962940342330) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 16845176902) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1040481) (lf 8191264187117543702566) (lf 1040481) (lf 1040481))) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 1026937269984690260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510338137) (lf 855758702970912776) (lf 6510338137) (lf 6510338137)) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 9150395803058917769260) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377215173) (lf 1080990362862747750) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 6493947549655459119124) (lf 66527500738601) (lf 66527500738601)) (lf 3252619)) (node (node (lf 26940786663433) (lf 918833286473154612) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849541) (lf 137999044624410) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 7969732114849716273178) (lf 679987) (lf 679987)) (lf 131953475846196))) (node (node (node (lf 1188989886728839172) (lf 7527046286976412385308) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 31339638464533) (lf 954873080621727816) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987481672) (lf 630578721601978376) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293449) (lf 8191210153817619808312) (lf 3293449) (lf 3293449))) (node (node (lf 810733704834072708) (lf 98962489376808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548445) (lf 1035945568885276758) (lf 1548445) (lf 1548445)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (lf 3440973)) (node (node (lf 2885984291) (lf 900814491930394668) (lf 2885984291) (lf 2885984291)) (node (lf 1468229559387750471) (lf 1130504670667014152) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 131407411962059) (lf 7010501419716539875348) (lf 131407411962059) (lf 131407411962059)) (lf 1035922481624170540)) (node (node (lf 89464347826474012186542088) (lf 1053941275965521972) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 184724396539976) (lf 1130496975964553252) (lf 184724396539976) (lf 184724396539976)) (node (lf 1728691) (lf 6789149506826970382372) (lf 1728691) (lf 1728691)) (lf 12483280954))) (node (node (node (lf 1207006483456303108) (lf 7896044218846057807900) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 31339772698647) (lf 8855473093253559795784) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 6051252706886319079432) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 104460584534078) (lf 3211559) (lf 3211559))) (node (node (lf 50031738724379) (lf 1035937872303685672) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685090977) (lf 8855473103149164445786) (lf 12685090977) (lf 12685090977)) (node (lf 1099004218327990436) (lf 7231817308207136849932) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342681)) (node (node (lf 55528894308389) (lf 963864886713696300) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 1130496974353940492) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 7969786154746709934100) (lf 15906480301) (lf 15906480301)) (lf 109961632350236)) (node (node (lf 26941055131661) (lf 7822257256844736544822) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043744303020015894674) (lf 137999850209318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 7969849213937586257956) (lf 16712130743) (lf 16712130743)) (lf 125358553464916))))) (node (node (node (node (node (lf 548883) (lf 14228111444) (lf 548883) (lf 548883)) (node (lf 1351106279510409228) (lf 918834385984782390) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1531272257522515988) (lf 138000118366250) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121032793) (lf 882795693897973796) (lf 8121032793) (lf 8121032793))) (node (node (lf 112711552835717) (lf 918820092333621276) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 1080973870188331080) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 6272631650169745866760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457321) (lf 118754235842630) (lf 3457321) (lf 3457321))) (node (node (lf 120407060603027) (lf 116554675683368) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222547104) (lf 1117012562812010586) (lf 104466222547104) (lf 104466222547104)) (node (lf 61029942616103) (lf 6789122472035066576908) (lf 61029942616103) (lf 61029942616103)) (lf 3162463)) (node (node (lf 125906229436579) (lf 9150566939844758159404) (lf 125906229436579) (lf 125906229436579)) (node (lf 14497161412) (lf 1130534357749841932) (lf 14497161412) (lf 14497161412)) (node (lf 69826572574823) (lf 8781478922788425629716) (lf 69826572574823) (lf 69826572574823)) (lf 125354795368476))) (node (node (node (lf 7158066364012550996100) (lf 15435874400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 1026920779055136822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775721031) (lf 1130534360702631992) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 7453313359374526644262) (lf 2007277) (lf 2007277))) (node (node (lf 10805715081) (lf 1080949679992864796) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 8855473095452583051340) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 8781397851398063046664) (lf 69825498701911) (lf 69825498701911)) (lf 3473717)) (node (node (lf 88521223397525) (lf 126452293746728) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 8855473108646722584676) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498665) (lf 7969786150348663422988) (lf 57731273498665) (lf 57731273498665)) (lf 3539307)) (node (node (lf 1324114369164148775) (lf 6863008549512073887796) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 8043708269824413548682) (lf 1130507970141470742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 925801) (lf 828744801788035094) (lf 925801) (lf 925801)) (lf 125355869110316))) (node (node (node (lf 11074117765) (lf 16644030584) (lf 11074117765) (lf 11074117765)) (node (lf 12282405043) (lf 102263037886522) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 134705073422430) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 1071947978162110502) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 837764092583575592) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 116556689047636) (lf 105015911211163) (lf 105015911211163)) (node (lf 794657) (lf 972852292208869384) (lf 794657) (lf 794657)) (lf 3162439)) (node (node (lf 221207) (lf 8412535047308448284716) (lf 221207) (lf 221207)) (node (lf 125907840311429) (lf 1117024657439916144) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500509225) (lf 693635713455046676) (lf 66527500509225) (lf 66527500509225)) (lf 3416479)) (node (node (lf 31339370061861) (lf 918833288486420532) (lf 31339370061861) (lf 31339370061861)) (node (lf 130305886822541) (lf 1103472079396962336) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007251) (lf 8191093047033168429088) (lf 2007251) (lf 2007251)) (lf 117659958689846))) (node (node (node (lf 900799099506311300) (lf 6715425576528734748700) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387139475112755220) (lf 981894676372734024) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311374647496) (lf 6272559592575707807752) (lf 119311374647496) (lf 119311374647496)) (node (lf 3326221) (lf 882806689014251576) (lf 3326221) (lf 3326221))) (node (node (lf 954862087519248516) (lf 98964502642728) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823216705591) (lf 1035945570495938646) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731139264581) (lf 7010429357724455305228) (lf 57731139264581) (lf 57731139264581)) (lf 3211601)) (node (node (lf 15235063971) (lf 918828890439909420) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1130522262853320712) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224435015574619766954) (lf 738671709728833556) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 116557293273172)) (node (node (lf 1342130966965346338) (lf 8855464075059188760628) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 6107603027) (lf 1103503965503078436) (lf 6107603027) (lf 6107603027)) (node (lf 2007221) (lf 747687705076613156) (lf 2007221) (lf 2007221)) (lf 131954818023496)))) (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 954863183003811894) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530389) (lf 1130504673351368752) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 8191264186018032074788) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7527046280383705464964) (lf 8855392004271011168284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841255) (lf 963882476886474828) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 7969732104954111623176) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375405) (lf 999917871512141912) (lf 3375405) (lf 3375405))) (node (node (lf 981870491076804746) (lf 117656200593448) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033746499) (lf 1117018059967332448) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 6125057699778824273932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845)) (node (node (lf 125906229436549) (lf 1053936877919010860) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1130491477332590612) (lf 1663051) (lf 1663051)) (node (lf 1648386740367253610) (lf 972858890352525332) (lf 1648386740367253610) (lf 1648386740367253610)) (lf 11543085096))) (node (node (node (lf 2483101701) (lf 1032288) (lf 2483101701) (lf 2483101701)) (node (lf 1369155862660481064) (lf 1116992771602710582) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 103367511432038939215151174) (lf 1130522266477199422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126034063100707004) (lf 8781478932684030279718) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1543675923) (lf 8855464061865049227292) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 1053954471447314508) (lf 66524279119913) (lf 66524279119913)) (node (lf 12913288357932669026390) (lf 792708308187611144) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3408183)) (node (node (lf 121506572230805) (lf 131949851967528) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907571876035) (lf 1053967665586847844) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 828739304229896204) (lf 66527500755017) (lf 66527500755017)) (lf 3309935)) (node (node (lf 126456052375686) (lf 8486322028001467220020) (lf 126456052375686) (lf 126456052375686)) (node (lf 8634058124478159274122) (lf 1130491477735243802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124990128) (lf 999881587628425238) (lf 132507124990128) (lf 132507124990128)) (lf 11543756844))) (node (node (node (lf 13221798021) (lf 954848888546983964) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 8855491099955487916090) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 5460866824533992112136) (lf 66526426882121) (lf 66526426882121)) (node (lf 3285391) (lf 8781532978078582079530) (lf 3285391) (lf 3285391))) (node (node (lf 99516339626131) (lf 94564442800168) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224218816401005428890) (lf 1080980467258097748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181492323) (lf 8191327221019652587528) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 778263) (lf 7822257251347178405932) (lf 778263) (lf 778263)) (node (lf 8412634141899923931268) (lf 1130488177992351752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 7231844334202947633172) (lf 1925227) (lf 1925227)) (lf 13422911560)) (node (node (lf 57728185999397) (lf 954862085505450036) (lf 57728185999397) (lf 57728185999397)) (node (lf 14966972619) (lf 1130507970812559392) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 747685506053357600) (lf 2023635) (lf 2023635)) (lf 126456051843126))) (node (node (node (lf 1155211) (lf 8486313007608072929308) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759972) (lf 1117002666804510792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1794139) (lf 8191020976244990836744) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 1071957873766481976) (lf 3277079) (lf 3277079))) (node (node (lf 100065692762246) (lf 100064014286888) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819341497) (lf 1035947767908532314) (lf 12819341497) (lf 12819341497)) (node (lf 13134550210374361710628) (lf 7969660049559096819724) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375445)) (node (node (lf 12013887651) (lf 8855392013067104190508) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1103463281961631756) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726093) (lf 747678906701889556) (lf 15906726093) (lf 15906726093)) (lf 9060728928)) (node (node (lf 837764100167843978) (lf 9150620987438333214772) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 1130500274633703462) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 6789194542823244169252) (lf 8523800663) (lf 8523800663)) (lf 13690994764)))) (node (node (node (node (lf 1335431) (lf 14362329174) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 981884780768084022) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 1130525564072607792) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521802424) (lf 1071946878650482724) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187975) (lf 8855401011470265925660) (lf 1187975) (lf 1187975)) (node (lf 135802505322663) (lf 1035940071327137868) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853149) (lf 6494001586253917896712) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 1286173) (lf 8456503336) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 1117019159478976608) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 738667311682322444) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539301)) (node (node (lf 1026919682161262724) (lf 1026915281496997932) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1486246156249423938) (lf 1130534358286712852) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 132507192058063) (lf 7010501420816051503126) (lf 132507192058063) (lf 132507192058063)) (lf 15301640232))) (node (node (node (lf 4630618117) (lf 128658296356966) (lf 4630618117) (lf 4630618117)) (node (lf 132503030833297) (lf 8633995063081749282874) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 1130525565414785092) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884494345342271550) (lf 7969876236634862157862) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12013707411) (lf 1035913684658733084) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 8855401042256591503444) (lf 16711622839) (lf 16711622839)) (node (lf 14967062734) (lf 828737105206640648) (lf 14967062734) (lf 14967062734)) (lf 3440955)) (node (node (lf 8117414157133615939732) (lf 8043591158634331406380) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111747322053) (lf 8855491124144743727206) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454227529) (lf 972854492306014220) (lf 62129454227529) (lf 62129454227529)) (lf 3473779)) (node (node (lf 22542605918217) (lf 8633977045384704884788) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1130500273828397082) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899)) (lf 125356405981236))) (node (node (node (lf 1122313) (lf 1080949679992406044) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 8486421118188385828936) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769417) (lf 6124949611188743929864) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 8191327243009885143088) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 1116987273641295912) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 8486484176279750525014) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 5534689831825006821388) (lf 15369789603) (lf 15369789603)) (lf 3244363)) (node (node (lf 10805805200) (lf 8633977040986658373676) (lf 10805805200) (lf 10805805200)) (node (lf 56630687899719) (lf 1130494775062216712) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 6272631656766815633428) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1138814)) (node (node (lf 57727649128457) (lf 8634058110177997701172) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583932489) (lf 134700912672800) (lf 7583932489) (lf 7583932489)) (node (lf 2056371) (lf 972865487422292000) (lf 2056371) (lf 2056371)) (lf 119859250413626))) (node (node (node (lf 1155085) (lf 7822239228152575868956) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9150611991234194735176) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 675614717875765256) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211553) (lf 999900279326097464) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1080966172666970152) (lf 1269787) (lf 1269787)) (node (lf 12819308705) (lf 119855223930970) (lf 12819308705) (lf 12819308705)) (node (lf 130307497435301) (lf 6051225687487578062860) (lf 130307497435301) (lf 130307497435301)) (lf 3539285)) (node (node (lf 55528894275619) (lf 8486466138791496826924) (lf 55528894275619) (lf 55528894275619)) (node (lf 4899512329) (lf 1103469879031496716) (lf 4899512329) (lf 4899512329)) (node (lf 16175177901) (lf 6494019607249497178132) (lf 16175177901) (lf 16175177901)) (lf 94568469331996)) (node (node (lf 1053944578863022218) (lf 1080962875072053300) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134419) (lf 137999849930790) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 7010591500505180471332) (lf 7986667575) (lf 7986667575)) (lf 13691240524)))) (node (node (node (node (lf 1597579) (lf 128657491050586) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 1116992771199860790) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 138001057890360) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056379) (lf 792724800862027814) (lf 2056379) (lf 2056379))) (node (node (lf 113259362467974) (lf 981870489130188828) (lf 113259362467974) (lf 113259362467974)) (node (lf 9076653869361651925142) (lf 112158642536524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 995415378645057692) (lf 747672309632122888) (lf 995415378645057692) (lf 995415378645057692)) (lf 3326257)) (node (node (lf 18143888187405) (lf 125352782102568) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128323) (lf 128651317035104) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720846502) (lf 747674510937079820) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 56628540153895) (lf 9150638997438796218412) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 1130494776001740822) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407344877774) (lf 747680008495218710) (lf 131407344877774) (lf 131407344877774)) (lf 98967589650476))) (node (node (node (lf 10000343173) (lf 136355146301546) (lf 10000343173) (lf 10000343173)) (node (lf 3691421747) (lf 8634058113476532584506) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101206) (lf 138004682096710) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 991345) (lf 8191327237512327004198) (lf 991345) (lf 991345))) (node (node (lf 14161207443) (lf 1080949680932519964) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 1035944469373648980) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794719) (lf 882780298453483528) (lf 794719) (lf 794719)) (lf 3178821)) (node (node (lf 270363) (lf 810742499382820908) (lf 270363) (lf 270363)) (node (lf 117111478853765) (lf 1117019159881777254) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 6789095454835348815892) (lf 57731139051561) (lf 57731139051561)) (lf 3449251)) (node (node (lf 57727649128487) (lf 8412634130898297126964) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871749) (lf 1130514567479771162) (lf 130305886871749) (lf 130305886871749)) (node (lf 1666396739890462770) (lf 6789149501329412243482) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12080627764))) (node (node (node (lf 1188989886728839172) (lf 774704904257503260) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1387139475112869924) (lf 8043744296414825070664) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311441764553) (lf 5682263782215928414216) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326217) (lf 855785091249979448) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 1026919677798285352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685058221) (lf 1080981565830070358) (lf 12685058221) (lf 12685058221)) (node (lf 15772442819) (lf 6124985642184786214924) (lf 15772442819) (lf 15772442819)) (lf 3457357)) (node (node (lf 2886000675) (lf 918828888426643500) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 1130507969201946632) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 7231862348601457147924) (lf 131407411962027) (lf 131407411962027)) (lf 1080958477897957420)) (node (node (lf 1400875) (lf 1080962874132398132) (lf 1400875) (lf 1400875)) (node (lf 184725470281800) (lf 1130500274499485732) (lf 184725470281800) (lf 184725470281800)) (node (lf 9224480056518695862450) (lf 7010510435711887654948) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 112163608428616))) (node (node (node (lf 1207006484530044932) (lf 8855274910680699322396) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 34638307581975) (lf 9150620998433449492552) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 6125039683181291503624) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 972885277557702724) (lf 3227943) (lf 3227943))) (node (node (lf 6107127827) (lf 1080973869248479272) (lf 6107127827) (lf 6107127827)) (node (lf 12685025441) (lf 1035947769519194202) (lf 12685025441) (lf 12685025441)) (node (lf 9003074083391570215076) (lf 693631313126834188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359067)) (node (node (lf 55528894341157) (lf 981879283209945132) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286921) (lf 1130504670935449612) (lf 5973286921) (lf 5973286921)) (node (lf 8855504637150434525356) (lf 792714905257377812) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 116558702215196)) (node (node (lf 24741897609229) (lf 837769592691966006) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1130534359494672422) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 855774096133701668) (lf 16577781975) (lf 16577781975)) (lf 126458065109076))))) (node (node (node (node (node (lf 548899) (lf 119861129461846) (lf 548899) (lf 548899)) (node (lf 97318390292645) (lf 8855355989767643299894) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 1130514568553513002) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121032761) (lf 8781532974780047196196) (lf 8121032761) (lf 8121032761))) (node (node (lf 112711552966797) (lf 8486421093999130017820) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091735) (lf 1117002667207360584) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 6493992579054663139336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 122052770775110) (lf 3162411) (lf 3162411))) (node (node (lf 120409073885339) (lf 1026937269984591912) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442483872) (lf 1035953265466703968) (lf 103366442483872) (lf 103366442483872)) (node (lf 57731273252903) (lf 7231844329804901122060) (lf 57731273252903) (lf 57731273252903)) (lf 3318163)) (node (node (lf 99517413499013) (lf 981879285223211052) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490487432) (lf 1130485979774369812) (lf 13490487432) (lf 13490487432)) (node (lf 69826438324327) (lf 8191210134026410508308) (lf 69826438324327) (lf 69826438324327)) (lf 126454307012636))) (node (node (node (lf 1089541) (lf 15704342624) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 8855473083357955145782) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 1130511271360757822) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941725) (lf 7969822193439333613606) (lf 1941725) (lf 1941725))) (node (node (lf 11879456905) (lf 1116978477548699676) (lf 11879456905) (lf 11879456905)) (node (lf 31339772813353) (lf 9150621000632472748108) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523620447) (lf 6494019600652427411464) (lf 8523620447) (lf 8523620447)) (lf 3506485)) (node (node (lf 88521223397517) (lf 1080992560946429992) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 9150621013826612281444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 7231952416195958210572) (lf 66528037642343) (lf 66528037642343)) (lf 3162479)) (node (node (lf 100066766635142) (lf 7527091336166825705524) (lf 100066766635142) (lf 100066766635142)) (node (lf 8634004080183119200394) (lf 1130514567211335702) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161841) (lf 8781478923887937257494) (lf 7584161841) (lf 7584161841)) (lf 126455380754476))) (node (node (node (lf 13221601413) (lf 774704900767809564) (lf 13221601413) (lf 13221601413)) (node (lf 12550840499) (lf 8634112156672061128762) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882133) (lf 138003608305758) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 792726997603581994) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 954857684640038952) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 1026937271729553492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 999873890375745544) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 516123) (lf 8855256905078282829868) (lf 516123) (lf 516123)) (node (lf 125908377182341) (lf 1130480481410842632) (lf 125908377182341) (lf 125908377182341)) (node (lf 108807751488355205487820872) (lf 6051252713483388846100) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3383707)) (node (node (lf 26940786647049) (lf 954862083492184116) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062970472097464460) (lf 1130494776672829472) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007219) (lf 738678306798600224) (lf 2007219) (lf 2007219)) (lf 119858981978166))) (node (node (node (lf 109960357789828) (lf 8043591149838238384156) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 981894678385999944) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117012018962530504) (lf 6493920521460625080328) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195157) (lf 8781532985775163473976) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 100062001020968) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 1080981566769725526) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 7231790286609372577804) (lf 57731139018789) (lf 57731139018789)) (lf 3244369)) (node (node (lf 11476983971) (lf 7896161321232462676012) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 1130525561388253192) (lf 5973286983) (lf 5973286983)) (node (lf 9224444022773874507946) (lf 6494001592850987663380) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 125353386082400)) (node (node (lf 102815948431523) (lf 9150611980239078457396) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 1130525563267301412) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 8781397866791225835556) (lf 2023543) (lf 2023543)) (lf 136352864600136)))) (node (node (node (node (lf 1335429) (lf 128657222615126) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 954863185017077814) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330785989) (lf 1130507971886301232) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905708437720) (lf 8191327236412815376420) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046286980976582794) (lf 9150539909450900865052) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841239) (lf 963882478899740748) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 8191093033839028895752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440941) (lf 1071975465952804952) (lf 3440941) (lf 3440941))) (node (node (lf 981886983818403978) (lf 125351037239336) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 13624713411) (lf 125352782102624) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 738667309400621068) (lf 131407143526567) (lf 131407143526567)) (lf 3424613)) (node (node (lf 810742502000967812) (lf 1116987273641721900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 1130496974890811412) (lf 58829979623499) (lf 58829979623499)) (node (lf 1648386740367253606) (lf 693636812966674454) (lf 1648386740367253606) (lf 1648386740367253606)) (lf 12080021544))) (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (node (lf 167133284016168) (lf 8486403096093294919738) (lf 167133284016168) (lf 167133284016168)) (node (lf 119311441748119) (lf 1130525565012131902) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523735135) (lf 8191210143922015158310) (lf 8523735135) (lf 8523735135))) (node (node (lf 1812111379) (lf 1026906485403975708) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262908968) (lf 1080976069211586636) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 122610245099727) (lf 7010591485112017682440) (lf 122610245099727) (lf 122610245099727)) (lf 3424567)) (node (node (lf 88521223348365) (lf 6715425585324827770924) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 9150666049822886068324) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500754985) (lf 8781478918390379118604) (lf 66527500754985) (lf 66527500754985)) (lf 3482023)) (node (node (lf 1035927981061849222) (lf 819754096684089396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1130493676758532122) (lf 1679437) (lf 1679437)) (node (lf 16175186096) (lf 6051252716781923729434) (lf 16175186096) (lf 16175186096)) (lf 100067638165556))) (node (node (node (lf 1122439) (lf 963856087935942684) (lf 1122439) (lf 1122439)) (node (lf 12282388643) (lf 1053944575842664506) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 5682227753418909384712) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 828759095439196208) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 1035922479140667432) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548475) (lf 1117009264277127252) (lf 1548475) (lf 1548475)) (node (lf 15504023779) (lf 972852293282758664) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 778303) (lf 8412553061706957799468) (lf 778303) (lf 778303)) (node (lf 8412670170696942895236) (lf 1103469878763061256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 720657308937617428) (lf 61030076604459) (lf 61030076604459)) (lf 1106016)) (node (node (lf 57727112224777) (lf 963869282746941492) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714443) (lf 137999447277600) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 792721502327144480) (lf 2023603) (lf 2023603)) (lf 128655075131446))) (node (node (node (lf 1269899) (lf 9150395794262824747036) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759956) (lf 109959619280968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232909840411) (lf 666607518621007880) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 8191264197013148352568) (lf 3277083) (lf 3277083))) (node (node (lf 117657878806662) (lf 900822184887795752) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819341489) (lf 1053962166686449754) (lf 12819341489) (lf 12819341489)) (node (lf 1603336999258325028) (lf 8191020978444014092300) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424597)) (node (node (lf 15235113123) (lf 954857687458938924) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1130484879725854732) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 7969741118750436147220) (lf 15906726061) (lf 15906726061)) (lf 9329164384)) (node (node (lf 1053936882281627786) (lf 1035926878798266420) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14295916691) (lf 1103483074916057126) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 792723699068698660) (lf 8523800631) (lf 8523800631)) (lf 125358016593996)))) (node (node (node (node (lf 1597575) (lf 14630518874) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 1026920777310273590) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 138000521297968) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905573990584) (lf 6789167522324991524902) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1695889) (lf 963856090620674076) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 1053954470105055308) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 6789149491433807593480) (lf 14832804045) (lf 14832804045)) (lf 3211569)) (node (node (lf 18143888236565) (lf 1035953265466703912) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 126452293746784) (lf 15235375299) (lf 15235375299)) (node (lf 130857387704486) (lf 8781388846397831544844) (lf 130857387704486) (lf 130857387704486)) (lf 3424615)) (node (node (lf 8412526040113556504708) (lf 8634112148975479734316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486246157188956235) (lf 1130488178931875862) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 131957436268774) (lf 7969732112650693017622) (lf 131957436268774) (lf 131957436268774)) (lf 15704342568))) (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (node (lf 16174686353) (lf 918836587021303866) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621101266) (lf 138002265882694) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1040505) (lf 972868784883286054) (lf 1040505) (lf 1040505))) (node (node (lf 14161191059) (lf 8855491083462813499420) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 963886876946251860) (lf 16711622837) (lf 16711622837)) (node (lf 14967029966) (lf 8781478916191355863048) (lf 14967029966) (lf 14967029966)) (lf 3522875)) (node (node (lf 8117414157133615939724) (lf 810742497369554988) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840344261) (lf 9150639029324633423974) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454227497) (lf 6051225691885624573972) (lf 62129454227497) (lf 62129454227497)) (lf 3506547)) (node (node (lf 57727112241189) (lf 900818889976905780) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167947789) (lf 1130504671874973722) (lf 5167947789) (lf 5167947789)) (node (lf 811091) (lf 720660607472500762) (lf 811091) (lf 811091)) (lf 126455917625396))) (node (node (node (lf 145138219294724) (lf 85770363011100) (lf 145138219294724) (lf 145138219294724)) (node (lf 6863008549520194945170) (lf 918844283602698312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438565960) (lf 6272523563778688778248) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227913) (lf 972874283515314224) (lf 3227913) (lf 3227913))) (node (node (lf 117110136348821) (lf 94566456066088) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548469) (lf 8855419057754612645974) (lf 1548469) (lf 1548469)) (node (lf 15772475619) (lf 5682263784414951669772) (lf 15772475619) (lf 15772475619)) (lf 3260747)) (node (node (lf 1335331) (lf 8855337969871575646252) (lf 1335331) (lf 1335331)) (node (lf 1468220762355195970) (lf 1130496974085505032) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13355938164155175485482) (lf 6493992585651732906004) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1053928084040663068)) (node (node (lf 57728185999369) (lf 1026919677798645812) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096333) (lf 1130534359092019232) (lf 7584096333) (lf 7584096333)) (node (lf 1859795) (lf 999887085186564128) (lf 1859795) (lf 1859795)) (lf 12483035194))) (node (node (node (lf 42334217805837) (lf 7896026204447548293148) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638441930791) (lf 1026930674659786824) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350219) (lf 5903651732698609958920) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 8781650079365475319864) (lf 3195173) (lf 3195173))) (node (node (lf 3959660571) (lf 109957605818408) (lf 3959660571) (lf 3959660571)) (node (lf 12819243169) (lf 1026940570264436826) (lf 12819243169) (lf 12819243169)) (node (lf 1099008066820260036) (lf 6125012663782550487052) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490135)) (node (node (lf 29140078370853) (lf 8634040091381441675308) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 1130491476795719692) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 765693307493105684) (lf 15906676941) (lf 15906676941)) (lf 100066027552796)) (node (node (lf 1417261) (lf 1116991672091082804) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 1130514568285077542) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 8191183121224739258404) (lf 16712130791) (lf 16712130791)) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 131956025983066) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 100064014630966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 1130514569493037112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056429) (lf 7010591501604692099110) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 1026906483659112476) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 8855464088253328293964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 1279039888305635348) (lf 1053968763756265512) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 1117024657037197408) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243941) (lf 765688907164893196) (lf 62129454243941) (lf 62129454243941)) (lf 3441003)) (node (node (lf 1324087979945549858) (lf 1053936879261270060) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 129207314784459) (lf 1130496975025029142) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 792716002487304214) (lf 1974385) (lf 1974385)) (lf 100067101294636))) (node (node (node (lf 11074084997) (lf 15704506474) (lf 11074084997) (lf 11074084997)) (node (lf 3959857203) (lf 8855419042361449857082) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951382) (lf 1130525565817438282) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991329) (lf 972868785957175334) (lf 991329) (lf 991329))) (node (node (lf 12013756563) (lf 1116978477951549468) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 1053958868151566420) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338081) (lf 7969876220142187741192) (lf 6510338081) (lf 6510338081)) (lf 3195205)) (node (node (lf 270359) (lf 7822239236948668891180) (lf 270359) (lf 270359)) (node (lf 125907571875973) (lf 9150666053121420951658) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 7231817312605183361044) (lf 66528037642313) (lf 66528037642313)) (lf 3539321)) (node (node (lf 31338833174537) (lf 8486421107193269551156) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713566560397) (lf 1130525562596212762) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 6125057710773940551712) (lf 2023669) (lf 2023669)) (lf 109963377180726))) (node (node (node (lf 145140367032329) (lf 8412490002516081475612) (lf 145140367032329) (lf 145140367032329)) (node (lf 1387139475112869908) (lf 963880277863219272) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136903762043093) (lf 5903624711100845686792) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178765) (lf 8781505964177399201848) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248530) (lf 1035926877187244072) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058205) (lf 1117010363385905238) (lf 12685058205) (lf 12685058205)) (node (lf 15772442787) (lf 6272559594774731063308) (lf 15772442787) (lf 15772442787)) (lf 3490125)) (node (node (lf 11208532131) (lf 8486421102795223040044) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1130511267736879112) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 738671707447132180) (lf 131407411765419) (lf 131407411765419)) (lf 1116987274916986924)) (node (node (lf 58827831877675) (lf 1116991671688233012) (lf 58827831877675) (lf 58827831877675)) (node (lf 184725470445640) (lf 1103483074781839396) (lf 184725470445640) (lf 184725470445640)) (node (lf 2040053) (lf 7231871364596804927524) (lf 2040053) (lf 2040053)) (lf 116561655005256))) (node (node (node (lf 95118293082253) (lf 900805693824106524) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855654) (lf 1035937873914544200) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066955) (lf 720650711867850760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309863) (lf 107759119417412) (lf 3309863) (lf 3309863))) (node (node (lf 6107389979) (lf 1117002666804314152) (lf 6107389979) (lf 6107389979)) (node (lf 12416589985) (lf 8855491117547673960538) (lf 12416589985) (lf 12416589985)) (node (lf 1099008066820014244) (lf 7969687071156861091852) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3440987)) (node (node (lf 88255274414891845003001860) (lf 8486484153190006341676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028745) (lf 1130507969470382092) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 7010591491709087449108) (lf 1957999) (lf 1957999)) (lf 117658213859356)) (node (node (lf 26941055082509) (lf 8855274924974350483510) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1130500274902138922) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 882795691616272420) (lf 16577781943) (lf 16577781943)) (lf 128657088397396))))))
set_option maxRecDepth 524288 in
private def p25050 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e8c0e88b4a97d32e1c5df814d172d2e1e0a2814917512e16001835892af057c02985d10b92144c0d4425b80da2074311861f0c3a17542e0821d05d60a14149826d170a0c1c7898be912ae3c645fe88c1170e096c5d18145176d2e1e5c3814517113c665fe8f1503f23c5e5da814517413c565d98145173d2ff65cd8145175d255e036812f12ad2fa630e82eb050a2ff401d8be898972edc0e28bb49887014c0304c258c460c1a605c053050a069a5fec0530c3a0bac1428b8500c22fa65eb8bdd17c207445a94bd797ae2d640e58c0c97af071c0e28b5a970b188c050830692c7186446888d70b0e233a40ec61d0c32258a080c6230c3e187430c8101170a01b46058199103a08744b1c16703e906666058be9170a06645fe8963036a30924b1cc0b17d22ff40ac810103ee18744b18bd705ee306478782ea984b2dac01d8eb49343268433c4c0b970a258c5eb8f1317861d7c13a8101042230646218b6b0416302c0fb82f5184a074462586450cf2257c0a28bfd05262eaa789c1271e15312e0e88c4a9e2300ac02b4c43970a01140278c429e1f09d46204f0d8cf21914625c6950455310e0cc8060988308ac767819e972b1d0433c4b8582021f5440ec2f71e191f56311861f0daf187430c8221044a0e5e038839683330404311861f0c3a1864049823103320884337c225072f05840fa419981423c32080c9351816066478682f7183207ec5c280a1126a302c78682f7183206640fd8b8500da07e45f480450112049c5e18115020205145d54101833224d46058f0d05ee30640fd8b8500da07e45f48045011202341d78101072e31042378c490cde108c2188c43187a0c341b383570d8a191437183dd0b4e312a337c61b096519363a086c4820304046208397872e052462443978c360f3425a4101983207ec5c2812f172a02bc1d7861b0c320e5c36b864d0cde04040ef881c872f187430d839703be1f52786c96317ad3c2e30e861b00de043a783c5d50b920144029829f0ebd3c0604f80609d5702c407649a18e82194a4cdc7430ccd265e14282ea92ff00fc03049598e8e1cc249ac61d0c3201c40f8475b8c9e19fa3acc03b00c1192e30e861b12b1191e30d84b4833318743238bc3028a2eac0cc897f05d61a5413a82930c8a2ff433c819f12be055c605875903d906664b18bd70c8e2f0c0a28bab05ea3094028875b1dd624d40cc80ed05262ff40d981bf17d22dac0248f048333188c2ea85c10c9609bc0c8c191001e0662325c6230c3a186c2ea85c10c9524d60a28bab0c46187430d85d50b82003400f80b10326192e5f4827102f624d407f89308c8f258c5eb875b1dd6187430d806f021e044c0928115024e003400f80ab172a2e1401880790cc2198c323864b0d2e19a44bf819317d205ec06449838706019a4bfc96317ae0bdc1158c1892c7187430d813d027e2f0c5d5806f12b1257e0ae819e92b302e4089495780860222464c8d50c6e235a3adc75b0ebf1874175475d80a6057c0d34067809e019a3adc61f0ba21704464875b16d6013c3ae8067070613da3adc75b0b9217046258611050a2ff40e1878c8ebb187c2e885c1007e010427e475b8c3e17442e084f70ebe25643ad85a90eb91d6e62585c10c3e174427b85c90a4e144c3ad475d8c3618644ab875d1336260c19b832d1e0225823adc61b0c32254c3ad899712fe0cdc1968f0112bd256662585450f191d7e2e885c10c3e13e427b804d0ebe2564625861f0b520dfc4d08b6b0b4e3aac60c475f8ebe186c4c28619133a0cdc1968962919317242e08c4311923c1c3078c4b06f62562784c0110046063a783c61f0c3618642e885c90b8213dc3078337065a26744c2875f12c7258c780c3ab071e3102464cc4311920a1c7804f05814a0182781c61d0c3625d6037811291933c0c62185d30ba217245d58c4b0a2a10ec4648429187923264ba852f11913c0e62182851e0330943048c4a866b178c19a849708313bee77d86b282d705a40b585dc8e8b177c231860e8d431d14350442d8be20d542164eff8bf6177c15a86129dfb059401246ab8e8e1aaa77dc7470d3d3be61f284048e671ccc2de46ef8e7a1bba37ec5df0c21194632886fd08e13bde2ef85f70c220bcc2d74ef58dda3bce3a386fc9de3177c3074eef8b7a1bfc39e87329ddb187416482cb04a607ba775c9890c762652351c73d0d453ba611b809c9dcf0f9c2394ee58ba2170c74f4ee385b618b2770c5e109ee189c20c4edf87c6100a76ec16302c23b3276dcecd1db301c40b081ee9daf013c05380609dab02c406d4ed39d8e0da46624ed181b6007c0ca4ecf8cf21d0434a42cd8c3a0b4c1664ecd8c3a0b32765c2d90c593b2604b81549d8f0dec1b38cc880c7013c05280628cdb1cac3364ec585a2091c1364ec38132026c012416582c605942ee4ec18bf212ca75fc26b01b53af62d48ebb87a2027230ac5f70c293ae605281549d6f029475ac04f00c13ace0528eb1809e3abe1c180628e0b1d043824ead8162037230bc5df0c2d3aae02780a700c93aa61ed843d8d8a1d043714439887a173421c4ea7831a06140124ea58af6174c2e28ea389360b843164ea18ba6171474fc2db1d3b126c316470d8e8a1c3274dc38f08e90306060810c9d33175c2e681a70a313a5e1f683ef004906be0b381ae9d2b1284749c3e708e1) (q (ReplayFast.packedGroup 6 0x24a431187d9176a1d243dc8b4d03a206ec5db8bb1050a0c123dcc7d9176a1ee45c4861f0c323c345e185ad0b4620ea3a4c7b917121d245a68b2b809e00f478247498fb22ed43a489288fb31ee45c487d913ab013c5ce47d992522d343ec82f313a91f6608785d50b9218643ec829d056a1f3a3ecc9290fb2043c494828913a927ae37586b90cc927565db81d71781258e03680a304223c5a41ec63713e11f665d881c317811ee608787b90d670ad435947cf930a20fa3dcc10f018a1f3c49485c10b9218645db87b9055a1846308883c8f7318643dc47cf8c4617042ea82b104dd1ad635286858e5e1a12357c9631685044609d8110821f1abc35a810e8e9307545e046b58c321f3c172883e8d5f187430c87d8821f186430e87d90c321f3c31185c10c36175430e810f0ebe2ee460d806f0d5e044c059826e857b0bdc31185c10baa3cd47818f1304de007c00687d5031d043e30e82eb0d6a0af45dc89d5181e0bfc037861b0c3a044c08786230c42007c00680b30e92063a4eac06f0c46186c30f86190c3a089c18281131e26007c006818f03ea08823a4c21102751ad615b86b397b218644c242bd9252188c2e085d5057a09b413886b31e6a0bcc5d78bb503922f02359c5d50c4617041388f3517710af615e86af9252186415387b88c6b18ec4ed42bd97b217bc12189290b82174430f86190c6e18d415e86b30d6a1d1c39e869f0d5e097413f817b036e06c43a484f916551d262e085c90c2230c41798c168c6b2f642f78243125217442e48619057a1ad435b873d0d761abc3a4827f033606744ea89eb0c6a15fc28a49d58c3618644ea84a313b52f6630c883e925318645ec8928974b2ee43258ba497c30bdc3ea4ba39746192c5db4bd98c7624425ebc23f04bd2e76053899696fb186430e895f033e2df45d94b9b847e09724c2c6371079258e31f8b1c8ccf01bc30d861d005200ac5bf8b91016604ac08844ab8cce1d0c32a41c5844e0714080825b0956258a464cbb30a9e2ef2255c227038a096c25581b903a62fea255c227038a096c5ce8bf1037a308a0e2cb9d044e232425581c517e206c40dd8be1130a2d6a0e2c227037207140e88bd916aa261601f8f3292f330840dc8bf8895717242ea861d05d62e74464829f0c96186c30c88d7118a232c255859d0b3214042cf8bd689570f4407f84ab177d232630e82eb173a0a4c3118227060e17042e485d30c223cdc21f88c91736311c4bc897b085630ec0e98c1c92f3089c79b8c470ba6172421f85c10c22186c31b8985095225e279bc61f0c320f447974c479842074c6234f3187a212d2786c03d1e652e76786878d173a0bd47984b9d844e2e7430e8f0305d6007c006828505623ccc5aa818f038e2f6279ac0b31e052e365c68f3516de045c5b94f35823a04645c44b8d971a2eb408d8b769e67013c30f861900c2025c797c5b10b313c3617a89350c46188430d861d17b60bac13a828705623c9c0378f03021e007c009800d016604ec0c78f011e5e3c344af4bd197a204fc5d34f319e563c9e7938b97027a2e62795c61d1e552f6e5e4813d027e2ecc3258b9e8d0f1d043434b7997b62de45bd467d8e7619f24b1c5d10b9214544b14f2f836206ec5a94bdb83fe07ec5ed4f2d8e76195a788c1bb1e212e7630e8b9d1e570a1c1754b9d84b62e7409f82f5178d3ca63a386b29e4f04fc0a28bac96f307e45bc4f258c3a17542e482f5053e0baa791cbf70a1230da790c7430cc13c7e5d8850917753c6627589598b7a25643854f17808a0222344c7430d113c562c18afc916b160c45a4a4b8c3a18645258583148d312e3118621184b00ec01e81388c8b00a45c2805b0342194c00386450d8a0d62327cc2512fe19fc5c2864f16c61b344ab4c258c3a186c30c8bb117ee153c52380ff15f12e1633c867f0c8a193c32986cd170a016a600c73b0d912f5e325861d05d609d411786950c8a19e40d28bd697fb19fc38386cc966b187430d86190b462cd457d8a4903be08b434a86450cf225fc5ebc0ff17612df60ab81f492ff05740d04957861a0d6247ac01f03e9234630e8619033e257c0ab81f517fd192e037864a8f5720dc421858710751e5e1d987f284b7096c3ea893500a6188c30e85d50b82255c3cb8bff16f6300461282eb05263c547818f0b024a3c5c006801f04de07fc0c78bda8f2f255c31183070f2e040412d89570faa014c30f861d0c320bac14988d116fa1eac0fc8b790b5a168c4698b4703a2249c0ef88f491a702944bf47ab8c3e16b42d187aa91a3187c30c81fb11a623445cdcba300a62ff40e280a512fe2e6a469c1fb028a014c31185d50b82234c5db8f031e160494006801f022a054c1378061031e2f5c5f048d380a63c5c46981d118962d345d780a5007e3c62469c61f0c32234646888d70b0616ac4694f178c4617542e08f031e160494006801f022a054c1378061031e2f5c5a981d10f192f5e0198bd70d2f01e411586610e861a5a3cbc10104b6255c3ea80530c3a309417582930c3e16b43cb8f16981b108c2594797981a188c2ea85c11e063c2c092800d003e054c1378061031e2d645ee81cb0f2d3c765d0814d1829265e01e806080c700f403149578c3a265a3cbc6190f2e1e642c1879a84b7255c12d4f1b8ba21724289469b8c9e1a6a78ccbb7176a07440308b4c97fb) (ReplayFast.packedGroup 6 0x2efa0cccbf301fa186c2e885c90c321474614850915f103de0dd876080ff0e5c07b86c900fe096c327819880ff24941cb8a3318522f0407b861f0d9216b41cb807f0c36187461e8c050b460ae451f4a33924a03dc30f86c90b5a0e5c03f85d10b9230f428e8a36924b03dc1cb8c108d930e5c07b897907a2052461c439781ee01fc30d85d10b92187c30c8a330b5a0e5c12d81990a3a28dc3648bed0a123c5457c4397872e186c4924a378b461b22519c0f7072e25e2492c4b512410e5e07b807f0c36187c30c83971782249412d85ad1466051c49080fd18060f342d18c2b0a9e2bfa519c61b0c3218745ec8c19147a29042c18a3e924b0e5c30e83d1124228cc5c348d18d9e0d5a1cbc36b01ee01fc07a861b0ba2172430f861911a216b428e8147029203f436485a3181e2fb460a83970a120f3457c854f146d1b2630d861916062bfc2c38afa872f2fb41cb86c90a1206d45c248d186d603dc30c861d07a205244908bf9182a0bac0dd82750ec23d1460447618132186430e81f503e2055c0fb8c408d931874175827501322fb41cb81b511a1195e25e83de81ef2494029807f0c36187432b814714920bdc0548921013a01b4039876118522dfc61580f70d911d8e1d987628caf249432b82e305ee292232bc657185224945e08bcb0cae01fc30d861f0c32187461e8c05057228f452085830b5228fa32bcbcb124a2f0403f861b0c3218741b581471492248460180fd079a30ac186854f149a28f436a80f70e761b2444d865716fe04bc5c88bf5805601625e5c3d1124124964928bf50c8e2f1e17b8bf6924b2fd417b8bc71249067e000819e978f2fd45fd81010c3a0bac13a82f305ee0dac09e8bc7179614240df8b8503492fee5fa82f707a22fde0a48c3297eb051c5f989210c3612d403f83d1079a30a407e8c2b0a120c3440e8a4d179f1b1c369c7430da52dde038809c875301cc1d44b35846a0272527c0a902a9293679c839318060ecc60d8b7e949701cc6104921828e0524617464f8c3e16b42e885c90c322fd4608851d0376168c490407f80fe186c32784b4949303d430e813d1e4e2f34519c29305d524b630d8619124f01cc1d6464f828e01fc2e885c90c3e18641e880fd0c9e30a45198c110b5a096c2d18bf50a3a06ec490c921124e161c4964a33828e193c61482f7124b04f45e7491f923e24842c189248c9f051c03f83d101fa0f3430f86190c3a28cc32785ad1492096c6158c0f0a9e168c07f8a4c949301fc1e8861f0c9e16b40a380fd14660f3407a85d10b92186430e851d146e153c07f8a35149e16145264a3798262fdc79181bb1669193e0a3807f079a03d430e864f146e30ac17582f705263c9a51bc0ff028e01fc1e880fd1466187c30c861d0a9e293c78d8a470b0a16a4526464f828e01fc1e880fd14660dac1e680f500aa17442e4851d01fe28dc5fb8f231856193c0df82f3183d28de03f83d10b92174428e814701fa186430e854f148e14245fd4a3380fe0f440a38a33146e2f0412d8c02946f01fc1e8861f146616b40a380fd0ba2172428e80ff146a142461a8bec946b18745258a489467051c5198bc116ed28ce0a3807f07a203f41e680990ba2172428e80ff146a28cc51b8c1b16ef300c17b8bda946f051c5bf82f7027a2dda519c6210c3e01d41d983c7146528d630c861d180e3c8c0f88a4b04662922519c6190c3a28d451b858714651b26014830d076601ec331873b0d9230fa795c05301393b3e1ba83da98930f4461e4c3f8c360dac606835692f3187c30c8f2e91e7186c798407f8ba2172430e807f0292312461c8147185e04f407f8bd305ee0bd460a825b12f22fe428e850911e530d630f86190c3a168c2d68a510b0e2932619c13d17a52fee2818bfa98433d0c1d64be78c32160c2c28a4b01f622c207ec101186503e6014807c80ff186c30c814900fe01cc1e783a9075a30e41d78309061e30d41b286190b3216742cf850107ba10f407c407f8292186430e80fd0b32167c03f8c09028e2e1c09e8c2f17a60bac17b8275052630545fc884b837608bc767895e903b0c3407cc36b06b101fe30c8599029203fc311861f0c3a01c440e81f103ea2fe400a8161013a2f9c11a81b5044a01fc07c884a81fb052461f86190c3a026461c830d06d6051c61782eb04ea03f46048b87027a3cac1498bd318422fe417b81bf182a3d164af8679170a1d0428086951e8a165a07ec61d0c3220740fa8bf902ae05845f381b5005a016c32987410c8603f40044f458b3e08ba7a1c01701393d06050809c9e7f3cb402d4f178572186430e8f168c931cec3244f3d805a016279dc5c111922f0a79cc54f07313cce79686e69e2f153c3188a4e9e1b00b40e380569e07187c2d84ebf8c3216742e885c90a31311e0248ebe8457071c016822b00ae30ee7968698984712fc1ef4bdd8c460c121cbc6190c3a2f741cb8bfe973b05845ce4c1d80a210c407746c18e761b02367c6b90d9d306e03686190c3a08240f84c17808a082c605c161031d12ae25580c897b32ffc15c8c0e978301c440e4bb7865a3a9a5cec6190c3a01c410381f29713057c605492980f2016441dcf2d0cc511ce1f384a108e51f662508b0e8f73165430f85a88d67188c30f86190c3a07d411146118c6e20fa2e0c10f0d6617242e08619107e18dc3084749821e))) (q (ReplayFast.packedGroup 6 0x1f02088c0fd033201fc0888b5c833303f40cc8111814e013c03786230c42186c30e80610eb2003401e8110833301fc0a08b5081fb03f40cc839717ba2ee4311830100fe2d34052805300c20034323814b172d0e5e0cc80fd177201fc5a68053014e05043248bac8333051c07e83970332303c03f8b5d014a2f046018c2b00a6188c310861f095601845f1821d007a00ec625804103f22e445bf83ad184d066603f8b5d014a2f0402986230c3e0662323c053051203b21d6c3c902360ed442d41998c8e06640548053075919263ac80a91782014c311861f0c8e088c1d6c239075a003c00581a90f720272323c05311a50eb60548c42872f188c182864701fa0eb403f839716b9191e323807f16c603f41d683968c8f03f41d68397178201fc5b58f1716ad0eb649080fd00a601fc30c83d10b3216742cf8501028e2d746158bcd185230c4053830d06d20d6436287410dc60f7c1ee84c3076230b461380411d5d0e5e05380530ba21724289825b035106663ac822281fb03f41d6819911e63cec03f86471699066607e8397177103f60cc861f028e30ac60783ad0c9216b407e8bf30ba2172428e8c29146e142407f8a348c93186c7988bf3185e11bc607807f16ba12ac5f181b10c8e303c5f186230c36187c601821d03f2232a323c0a5009e01c430c861d09560184007803b0d6607ca322c997171907c603886230c3e186430e866f03e1170601d804f1e0112ae01f8eb6875b06645ee42bd807e3b5a0ccc2bd00fe06645a642bd828e01fc5ae8199833201c430e861903ea029c15e42e78012192433142bd802a096e0078060833317442e486190c3a096c79d814718562fcc60180fd0a9e147461481990a1203fc523425b84b62ee4333839684b7199c490406b808201aa07bc03b1e0101fe30e82e700fe0bac14980f704b60bdc7938679079a28f212dc0f700fe191c17340f785ce01fc30e82eb050a2f0431180f7075a0c1c78987d504b6071415e8b7884b701fc17383ad04b603dc03780531e16187431182eb050a0c1c0a9809d07a20a4c78e43ad81ee0b9c03f861d05d60a4c5e082f7147a25e433c83d1020103de173807f0c3a0bac1498bc11e4e2fa446482f71e6d01fe173861b0c321874255807300fe192c0898021075a0f34792867880ff12ac039864505ce01fc30d86190c3a2ec45da85c117660bac0fa8275004603dc1d645c18c8a01fc5da8bb1037612ac5dd82e70b82040478f876112fd170617386190c3a0f3c175859904ea167c42544ab8c36186430e866100de044c00f81f50c361874330806f0226003400f864b0c8a0b9c03f85c10cfe04043b189791e261f540e28b79031e0964255854f03f62e02255c61b0c3a01bc08980ab1e16045479a8645171e1b2401584aa92f301fc2e08bdb0a9e2f4233fc2e70c963c9447986798c9619e409f814d17a519e65cc81431751198632282e700fe186430e8bb1176a06ec3308071126a07d40fb82eb02ae3c3a330c1bb00fe2ef417386190c3a23245d982eb04ea212c4af859f0cfe165c38385010d9a20745dd464585ce01fc2ea85c90c3a0bdc33082eb05e60a7c3258bb1175a050c5df8bbb0cce0404464850906d61912333c3d11d7d191e323825a8cc301cc173807f0baa172430e82eb05e609d414f80e70c962e8c5d88bbb037e0dac02f86530e8219e45be43918ebe0bcc14f42e780fe186c30c861d05ce2ee45d2806f0226008451f807f05ce2e941c885c10cc22fcc5e08c030a9e03f40a68f37185d198603f82e7174a2ee430d861d00de044c0598b911e1604541c88667181e3c4432a87430cc204fc5e68f1316fe23d61d9807a8f2f0dac327c5a307b9191e1e7897885cf0b9c03f8397079a191a173c2e70c9e0e44310861f1466192c0a5814117422eac5d38b991e2616b41e38b710b461e5a173c64f00fe17041738bc11192192c47a476398262ffc2a78c1885cf193c1c882e70ec6191a173c5c90ba2147403f861f17862ed45d885090b5a28d42d182e716751d861b58b848d93186c30e806f022602cc5ff8b8f1e222faa327c76112f20e4603f85c10c36186430e83910d922ee45d280fd00de044c010864f0a9e28fe61583ad079a0534617464f8c9e1b263648646947b188c310861b0c3a2902464c07f1e751b2603f88c9072e026403f85c118920f34364854f186d28ce03f8bba91930e4446487638c3a186404c861b0226007c0fa864b00fe17043b183cd11eb052c5d58ba70a9e2e7a464c07f0b822f0c47a8bc111920f341cb48f580fe2f0c1b585c11762142432288c9079a1d8a322c07f173a306c5d78b73036a19123b1c07f072d0e4603f86230c42186c30e8391177201bc7858113002602cc51e807f174a2ee433383cf07a230ac6178c29061a28ca1c8c761072201fc3b188f50c3228fc2cc47638c42186c30f806f00da01cc5b983c70ec62ef251fc0531dd10e4603f86230c42186c30e8a3f177201bc7858113002602cc51e807f174a2ee433385c1079e0f446158c2f072230a2520c06f1e16044c00980b3147b28f404e4a3f8ec2191e03f8647072d28f605180a902750e461c88a3386d610ac02c8357124b1934329464f80fe186c30c861d1772300c037864e91eb3afc3b0c07f07a20e5a364c07f0c36186430e8bbb180a193e47a8112872f052c0a78ba90c96) (q (ReplayFast.packedGroup 6 0x140c1ac4bd3858a07b25e8c215179b028c0464bcb860604c431649f385d2093416349e58936021c09d48e191c22794471853713cd27962a0853311b923864f988e10a7627925e4c4431c792f1e26484ea97870f8c22184049783132478c40e587e2122206fc0e5001a037a5dfc3eb08312ef62b4862c977717247784bb98e121c7a5c7c5710b61060e26a818309f10d4e5c783b886930d240088352976b011c1df8bb3861e0d2a5d8cef1175f172c27c4bad8d5209725d5c5d909f92ea636e83b8974f12441f5841a974b091c7664ba387d6107a5d0c5d709f213dc026831106952e7e1f4841a973b0b5c3164b9985ae09ba346c6fb0d192e5e1a084fc972312545c64b8f8df61b625c6c10709112e1e19d8ee0970313540124b7f87ca1bfc377840496fb1afc3724b7b89aa134c0124b7987d6121a5b9c2d30c592dc6063812096d708cc1824b6989a213e25b3c2330b590afe11f82be8b571bf417985aa96cb1c0c23a4b638996155223ac3e508e92d8616282ea96bf01b47a04b5d801a063a5adc49309192d66023808a96af3c843634b55861a0dbc5a9c35916a3249402d4b4d805e0d941ac8b4b924a01625a4c03b01152d1e05c80ec967712bc1f88486890312040604aff809a064c0c8802301ae0d422c5c5a10a06162a57dc0bf048e042a57cc0b3024a042a526c19105be29260c88193049209ba523c035076e01f244cc56b1131137626f84dc948311b42594a3f893218b251ec2df04d90bf617e862c946f09141364a35803e036a519c2f90c5926860148375076e265e02c883b00f525fe2b6856492f3134427b405180a20272490c4c307b523ce185835691a7164c04e48cb884603ba464c04d069519d67908674913706840038358913313442b248878ad2159215dc23f0575216e1db807a9097008c1a647478bbe18b23a1cedd031d1c1e383858c8e83125c316473d9342257a39dc5a3045d087e18583588437087c314821a8e730cdc2bb8ee509ed1bde37b87348e6f0c4c18885dc8433011410c83c50119085e10c82168e671aac34f472f807a3ad234bc1b1006607fc34b472d854203ba304c03f1d690a86300829a85330a642e782a0834b06945fe8358855f1824157472b80923b42393c37d1d8d04462ef81108e4301444cb47178e7a1cca387c73d0e2d1c2639e870e8df31cec37c46698e7619a2004c74100111b463a087268d771d0436846b78d761ada354c6bb0d511a4e35d86928ce71aec33947038e121c0a37bc7090ded1bce38486f28dbf1c2436f46718e1219c238ec72f0e411c6639787188dbb1cbc36e47118e5e1c42321c7470c851bee3a3871c8d731ae437d46eb8d721baa361c6b90d851c1e383872c8e371c1c38d46b18e561ac235fc7430d7d19de3a186768b7b1ce42de47358e6e16f2398c7350b79190e39885bc8013190c00446158bbe18521d2c073074902460368090811b01b404644f98bc213e2138c5e504e1069e02981a6874f01cc1d343ab80e60eaa2b1c6190ac506ae02981aa8353014c0d441ad80a606b20fac07103e907b603881ec83df01c40f741f380e207ca164c61d0591106e2f1841a8913186c24445658c321592245c61b0915123630d848c890f186c24340f380a203ca034c04f00d1022e036808a811301b4044408f80da023a078c05101e103be02880ee89ef178427b44ff8bc213fa27dc5e109f513f62f084fc8843178c210441d8bc6107220cc5e30831107e2f1841e8acf18642b345618c321582032c04f00c909be2f2826e84e71794139426d8bca09b2309c5df0c250b2e30e82ca858f187416340c180de0302086c06f0219042e037810a891f186c24740f7871a03da0ccc07103311ee62fb8ef08ec71794762476180823aca0d7c053035d01fe03f8b6a8eb301fc5b3475780fe2d923a4c07f16c51b2603f8b608d8b01fc5af46b380fe2d6a348c07f16b119fe03f8b568cf301fc5aa466f80fe2d4a333c07f1691198603f8b468c9701fc5a6464980fe2d72322c07f16d1085e10b862c82030144080460f80a23aaa26ec4dd00490eb62b6862c872f1a941c8c72f0d210a762b485b084b715dc31640ed80a203b2099c2db026504462308110822710043e141118bf2183a080c03b1e0903f625a84b707e2123207bc0610baa172407b864b072103de03080fd1e0e044405380f700e2096c0cc40f78222029c03085c901fa3c1c17b86230c42174430c80f7026e044c14e86670a3a04044cb8b8d0eae1d243118621026e029c30d861f0c32265c5c6889b11722f9c75e88b6853b0bdc5fb874881ef018478380f6822701842e482f70c46188430d85d10c3e04dc08986670a3a040479d854f17d62f245bd8c050232142444c838f078e221a089c6230c42018417b81370222029c07e8f070c3e044c5d68bbf16e60f1c25f83b30c8a2212089cbc700c1044603f8b4d00c20bdc09e8b5081fb0bcc030c0fd00de01fc30d861d00c2044c009800d1e0a2d74325807f02962d2a030c623060a018402980fd0c9601bc30d85d50b9218740888113003e069c17f829c854700841a841998c3218740fa40618c36187407e806f0222044c00680130152192c2ea85c9054601fc0cc806116b9066630d861d00de044c006801301523c4c07a810f0c96018403f86210c36187c5aa8b63169609f43e3838f078e) (ReplayFast.packedGroup 6 0x4240f3862d0e9e027401280270bc2177c1d781f70796012c02680410672089405482350b320824470820f00fa198c7968b7511762d3c426888f0a8222325a7c11d169e2f140e7837f00b922ee2ef82090b8616fc0638b830a2622ea5c1c5e10bbe3e5445648bb94f63e4445d4b75972612fc5c5420f970612fc5ba420997aa12fc622408387360824107808300e63dc27d8cac30c6e2b127b8cfb11ee13ed631b88a89f6718dc4f04fb1981e004c04e4f7182aa0c12609c05518253db60528068806700cc7b84677837e19da1bccf6d06f129ee2908a7a9f4b15cc2d84929805224a27cbc4951f493d2e2488f4a82d305a47cb4f7b80623dea62fc49b18bd3ebe28f8bc6971b12545c64b698ae22da2111c2dd04453eb62ba85690ae63eac7d68097011e02347d1801107553eb62ba85690ae63eac1d483a71f4600440484fab9f3a02347d4c00f03dd3e9e28480009f4b041c2454fa38c52189c7d0c1071f3f12242ed8ecc9f3b025c0f78023074d3e6e10183b90d261b827a5c1071e9530be20c870d8b9a3bc2341c525185d076e0ed8bc70e1a1a0a7ccc01f001a06527cbc283035536e6268856b09f1068612382d10591000600081a099ff0c945fe4c2199fe30846dc4f938a6a3e4a29fc5350a5214fc5934a7f86d63daa53cca7914fe16045404a798b0a160c53c4ed39b6e3b4a393cdb70e4e333a6dbc36b1b6d3e567c98a750a8223e27c9c5430a7e246a7c8c51f0a6a14cc53e452794ea149c5384859805221625a4c09f16913e3e01e8eac9f1b05840c94f4b87d612225f5c2eb059e3b3242fc16703dd21665f5805690a700e41b984e7065121261e684830969152e16e854a908f211c424885902f6217a424c17702f221aa423c84710a605f44244f3b80220c3c79d82451e953e2e0af81aa9f13011c0444f87892e107a7c2c12701153e0e1f284029f0311b42584f7f890604327bec18f09f933fe08e811719fd3dae1ba8f6a9ef7047403d4b9f89322e7a7bccef10b9a106a7bbc4f70bae107a7bac0531ee717f428c4f7183fe01f23a5c1c30e953dbe2b88f1287031bd4354826486f30de473e83811cfd0de61bb83789edb0d941b7836d1d013da67b48cc481ef03dc3a44f6b86fe39fa7b4ccbf06c6333a1bcc3791d093d9e3b486370ed936de1be837f1d091a16132819d0d4a1a140ed4cad899e13e228dccad19450bb6176862c8a2f146c2e585169a1304fc66a4cfd99fa36dc08d8d0899fb047408b8cfc98ef0e7c2b04c5f8af6021c1e540078136005c0034c51861a0e4a627cc4f18be313408c8c5c989f313c628811b18ed313e08e8117189d2d4e0be84f0800f15cc2b483a68003001c0008b529ecb1a8c12e4f638ae213da7b0c4c909d13d7e16c8233060d3d765ab807a9eb70f6c32083dc9eb317ec15a86fc9eaf15e43164b4d86162d3261dcc3b04593d5611e817b09922f1c2f989589d230b6c0aa4e438ea6390471c85031c851d4e3a98e870a0a3a223a9c5070a123a423a7c74f0c761d4a656c1b11959279617089e49ea706f46434f51859e0c126f6cd571aca07546304bab892a18b237bcd7d18ce070c6b34677837606d46f6454b8af206245d5826c885b133c28c41a38be21bdc216417f82b21b1c36686770eb61c6c0bf81a30552152a7a7ceb5170b003c0d341a1970a06827a6c30b06c20d5a7a5c0e101b63d2624c84189e7f0f6c79f86e69e6f00ec79b49838082260a7a3c0970b393d161df8f43861e0e927a0c16b034d3a7616a8e9c9e770fcc18b85dc9e73012c1a68351082a0e2279bc09f00c93cc61e7855b062e0e9a797c71d0aa13c9e38e870093e71bec34f473f859e27ca305c69f0d52190c39f84e50c153c963da8785018e1fea791c61d059e18b278fc6010bb93c7601e80669e37118c19a45b5899613a22d9c5b30b6a30e278cc3f1087d3c5e2db83ff09dd3c563148627026e04d4021808c9e27133c27b4f118dbe1c4a5d9c4f909ee01345d94f0f894611c2783c581099a1542782c2e10af6021c1104f01865a0cfc01242a3801a0a8a772c04701213b7664b8e2106ca388a768ce171c4a153c7164ec789962eb62758bad0e29088e03680710af206241114ddd84f23772762c2d704d9396e2308c269c5f17dc37e4da99cb636a413d8e2e9d7f17e437e4eb38de61cd2757c5710c59352e24d83c69a7b352c69e811919c53aae38886a49a1708f412f4c499a8e046466d4c4385d60c12615c09900e601bc61584b7091531061c785508eab1d4431d8754987f117c61ec5f91de130ce039806f092230ca61cc405186f097c61ac6a90de930ce1f5848c98631c442744c2f82f22f1a5cec5e5173930b63798404985701cc0378c2987e21232613c5f90c25308608d8d0a983f011c046416d82da05bc2ee4c1b8bba05bc7664c1982be06a260ac49301c9304e0ea81b91c55304605182090119303e162810a981302a404e4c07840e30160b081ec837306e465681bf1c39300e69680311b0506e60e981b903a2328a53dc5390a6629ea293c5270a5a14845394bff8c7a18dc5424b8d87e22e325fec4cb09dd2fee1d983b119cd2fe61b58b5106b523d601488f497ef0dac1ad4bf3809203825f6cf3307b92fae41d807897d301340124be789b217fc2ee4be3812e16625eec23105b215ec041822097b7056c0fc81e097b3)))) (q (q (ReplayFast.packedGroup 6 0x18dc45f8edf00ee2c3c5b5c17d064a2daa76fcaa30e7e132c0be8fdb0d4a1c44480c4eb0a76240245fc637018e26544b2873f09960c944a58bc50d4a1a9c38886f3117d16ae5ea85ab1d8724ec1d389e7879e16a249dc02300223b7a471c4cd0b0e15422d5c20317aa0e344c988e30c5611f41658ecd0b9e277c49c89bb09960c9449b807707721b6437d85510afe16aa471c99317aa18741c682cf0e8e279c4e1893b064a01dc1dc86db0e1233fc0bc88e2959715fc28949938c7e3eca3b3cf171f523eac7d842038ece080c4c98891912218ec44542038ece2f5478b8ec31f36080c349cacb0c762afa101c1dd071a3ed45b187250d263f340be820300ee2a2c31d8a889f9b25bc31d89689f6b2b1c31d8aba9f371d9c4ebc9cd0c76271a3b3cbd51e2e3b0c0ee838d0ece264c4eb8ba99172228e31d88a293af264c44f8b630e3e1c2444288af908e33fa442c8890c76221244fc8af0c76227a4cec8710c7621a24c9c4950b8b041c79185c5091120f631f8fb48ecf2f5478b8ec31f523eac7ce81dd071a0454071883d13ae031c4c9899d08fa1d9c7df8a97064a2aac31d898d02fa01dc7cd4aab933e28ac03b8ba90d492a5e54b863b15592676167861d0e8e3c8c4ce8fcd155528ae4cf8fd91455264e06381dd071a264c23e8fbf0ece2d8c38f86a30e121bbc7ee832519fe10240bd817d098223327eecfdb0c7628147ec895c9fb725945058fd982fa3f5e11e826297272a6c31d8ab08ecf01cc5498b930c761d9c4c4807719de18bc67983cf01392e4e587899500ee12f46774b0d966618ec5864a93952618ec551499383ba3c8c4c985c517262d8c244872501ea19cc0a1811e93270b3c30e87471e46264c5508fcd80ee2db24ebc9d70c6b18d44f849d7871a24e45b187230dbe26ec19283b900ee24de49e863b126d26ee4e2863b137524e64f4863b13ad20f60ee838d107a24e43084fbf859e093417482c89273077431f8637161e2d8c38f870913222a74460c17d19fd20f641e88c10c6e27144f4893380ee0c941a98b62918324e4499832516c61c7c38485b50a7623027d8c2d5020e3df607081389e2f007c0f74f078dbe0ee2761cfa91d86008c76fc317061e3df2761c3a702de3b0a744c04501151cce13f87331a15317e38987150d521bcc5eec2630b76101a5b9c57f0b512dae67f8f1107712d967d88ad38c7618fc5674acd898210224fbcb430c762c6a45fc4e90c0a1022453c8bf0c76229a4efc9f70c76277a084c3f902121222528c17b178d290e78b84028aaf0c9476f43c18c3a09345f342d396c6155c4f44085870a01041c440158106021404184931486178400a408585a61874119821d04422e2c1e08217124e171c010810d059900561cd82d300e608cc5ee821d0442021404e80150329291616c8b6a948718745b949178a8a14b448b49dd80e63a5c20c841b061e033c01248bd8b0e3a22452c4a908e1223e2528ad2857f004418782be8d6f1c7c38485b4857f107c0f3c0b301b5020e04181e709360b8404382bf1f9a25d44478138857f0b8424d861d0c5a177c62f8fd483cf2b3456081e7159a07741c689dd04123f0c45e8b0b16c61c9435b88a50c72291457a82bf1151229652188a515e20afe07d82be917b18ec32088bd1606294459880fb16ca2d8a566cfbf03cf079c5ea8ac1959a18e431d8ac0959b2b343208ac483cf079c169861d03ba2f544ee8f071fab3ef47e8c63d0c7218dc58f463d9f7a2c8431e8b229f7b18ec320863f16893c1e104838d0e8e0eec7e98f070c722bc445283e5018e3f44202844107ea2b74222838514d53c1e1c6859904123f4c57a88a907ca031c783871f0d461bbc20284411dfe287c68582a712293c1e5908f071f7a2c5a1fac5f91dfe10dc21c83f501d93f4e31d8b418c82210a104c20913eb18ec3208b4093bb27d44ee863913c127d631d864113e93f4637886ed0e3a3bcc2a98fcf8c5e11c2447c88f01c13f3600f81f49f971c745b14fc98022065204dc3e30e2d005e00b809a98bf317c5b3447581ea11d262fc3cf124e0c3c62f409b8136249a7e3c5f9086d3efe7df85a89f8b1bcc3894fbf879e3efa7e1c16f03e93f0618b830f09ed2d965b2872282df05bc0b084f89f7f07d401189269deb3a5477a8bc28b330f3c2cc4b7f889e2dfc7874f279e4e3c3a744c4a91d113ef67ac8fbb834e145a7dcc5f908c210da7dbc5f70a253a261aa8e889ee3031c3c54f0f87ca3c3a769c3f50bb91c9e76987269df70f9423a8ef50805311662284e89d4b12a456d4d859d6a0e1a6c0c5bf0c592f5611985b097170f3c2d6408381062f541cd80731b02021c5c54d81802a07d25c5c2e103ea02740b08b8a9aff0afc77d8b9a988b2ee42aa4bd58926041c75284888aaf13342c385568107020c24984890b8a124c30d8eca978b0aa46854b759afe36143198d80963308f4426c7170e3d020e041884c96172c3c31c8b0a873b177c7654209963a18e458c40838926186c169862d03ce042416982090106124c1cd839d00e60f2c5ba809d004a01345c5c23104492e0e063878296eb177c7b34b4f87021022104c209109929862fc846491c3059c0fa48bb802a2dda447c00f03e921360fa801f0215150605980e28673113c228844314c1083e22784430fc10826041849307360e7430d807305a6) (q (ReplayFast.packedGroup 6 0x2c3a312c11f0aea15cc2a9888505a60f0408f85750ae6154c2b8838d018e189454984cb02fa1b6c42f85f716e6064435280df0e3a263c6b1485f8c6e2e4a36dc5730aea1b6c14d885e88fb08f423e88e290bf18ec54a8fdd13e6238a36dc6370ae62e4a312c0c70ae615c42ba8aa302fa189455886310646295c0888a9d151e2f0c37a829b0d523f6a318c0c718be2ff2312c4cb071a2404242c70b0e2a1bec3548b6316d63f6a1e0c11f0aea15cc2a988d50782121419284cb023e15d42b9855305a61b6c1c680c70c4a18dc430885f0e3e037c2a8857f0c5e18c477b8d8690c315d42d54625890a0e3408f862707820c9416980c70aea15cc2a986db021215c4003862506a6252c43089a30f72110414082e9169d218606388bf178a07747e586a4890b121408f43c18782047a36dc5710aea0e341e084850db6218445788628db715d41c680c70db618dc31d85ab10d61c2c37d88e3131521ae192857519fe05ec42f871f11c6233a42fc6a30dde102420384410b76185c152825e8db7031c2b985710aea0e344cc86db13460a6c4a5885f0e2a1aa41408d0a90bf33fc174c17b11ad0a6e126873f05d217ec15a885f05351b6e19284cb117e14840ee8c44890b15cc2ba895c878315c42ba8eea85a7047c2ba85730aa626741c6811f0aea3eb42b885730aa621bc169848510d60f0419284cb04ea01dc1dc86db0db21c2437d8cff0aa205e42bf851711ca18bc698830f170a0d42435c275137a21ac03b819111ba037c7928cdb19e2073c0e481b7189a338466e82371e9d12162b8857512660f04242887110da22be471871f0e1222ba242c32500ee0ee436d86d90e121bec67f817911ca238c46f43c18ae626ea169c86f023e15d42b985530ae20e3416983c1134e26ac432832500ee0ee436d870919fe05e446c43c1823e15d43138109000e18941a9c5ff0c3a01cc7df873f090a3ea40b683c100490b4e437811f0aea15cc2a98571071a0b4c4d389ab135a26bc432832506a6238a437c11f0aea24da2a9c6270ece3e8a169c11f0aea0e3412682d31f7e1cfc174810703ba217c2a9871f0e461c2436f8933137e21bc4f7863713d926fe2fd82b5053521be26689bf064a13a41dc852100ee21ba4dfc573138a18dc4e149338ae224e2169c5730ae23efc39f810703ba0b4c4df89e3126621b21a9c07706a50b4e2c382d3138a27a44388723064a01dc7834b818aea145c42f873e959b132c0be855117721a322e2c4ff09f20d145c0411f8b8a047c249861d1f362d924fbc23d04b922ee755826481030b5424981090736041c2e184890bae176c76d84fd068a07bc04088ba8c23176476d45c5823e124c2e285e11e45171608f84930c2217145b888a7907a229a346c4cb17fa0c6c1e585a90b6201d42bf82270aa21a34102408181023df2308c11f09262b343088b7113ed2b365ea811f159a181c249839b00e62dc476f863b0ed23b0a76fc7711d873ba47d24b7395560992303c0c7071a18dc31f8b0f099626440be85a90afe154438f86a30e12099430384ea96d7077439f4acd9326124c5b889de959727842c389d894130ee478884ee93af0c9403b86e09123098c2bf8f2f0d4911f638f86a304c5080e0bb890e823f080c2e1811f1122047c23e86928d1f11041c2447d97aa3b0c08f820317aa18741c689d7141218ec39f82cf1576132c7e6817d151201dc5b2874708fa2834766823d0b9e2b2c347871f040a1544113857f0b592b2e351825d15570a9437e4a09900a047e10185c3023e28245d44aa788821ee2504cbd51d862f5410185c3023e26741c688d5110a227c265817d19fe1c2c37d899f96e615424c7c62f0aa12356431863b10b9170e24a82d51f41047e5ea8ec317aa080c08f8635018e0e3454b85bf00ee170c31d873f161205f419283b90db6286c3518fd68b87031c59683250e7e2aaa2dfc99f0c76263208fcbd51d86047a2d5c9a30c76263a23dc1731959047e2d580c704062f541c68edf023e235431d85bf0c5611ec23e82cb1d9a0b8c11d85cf0bb209342e1807716d6285c2f78a0904be1a9434f871d0d56238c13f8b071543066c28c4a09854e243a2e1c63b15362a4c5028fdd099605f42f786a50d3e190c38883e317fa2a341918fb914a516fe5ea82030b56235408f838d1dbe031c30e85bf00ee2dac1678747161916fe101861d071a2a84265817d0e7e0b3c79187470b7e170c504823d04c61a9438e88e30aa22b2c5534aa18c3a3e6c55048d5823e0e345ea82030b563b7c06388d50c5611ec23e8ecd04760934566807716d62c3c5128f1704be1a9c3388123898a048a78bc2a712392b365588aa3153a3f6c0be86a50d4e1c443798bfd17860c8c5478fb914ad235608f838d17aa080c2d58edf11aa01dc5b58b71166523565b88ab0823f2f5410185ab018e257408f862b08fa3b3411d824d11aa18ec4c489431292097c352871119fe23360bd88cc92930a9c46648d5932a26444a583250502097c35386f315990a0615388d6823f2f5410185ab071a3b7c063861d1e2e1cfc1678f230e8e25247cf85c7047a17bc07a82c705c6235412f869f0d4e1aac3388281027e047a46ac2a711a93e6e16787469e2f2f544d18b718bbe3c8a370c0c707721b6c37086ef0ce6101c5b883e101ea12224aec9650c76257276fc0c70c7e) (ReplayFast.packedGroup 6 0x1214275400787d6124424485e31e4615cc2b880070aea03d4084838d0106132c09083530c7e2a744c88a1f00ee05f411e82a905a60972090c4cb0bc63c8c2b985750c7e2a744c88b1700ee05f42908a09178e0c6c389841f0ce2031409046af80960d32349c8bb17f91a3603b83b9024218d618d80c5083d17ae59188e31629154e24883eb01370134024841e802b005404d86928a8f15c449d409b8a8e15cc04d801700e616a41e785528a8f151c00a809b071a0ea41d58097079e008c0088315062e0c3c7db824d035618c46c2831d032e17ac346863b157a238c38f87090c691a365638a8b12de283c52d8ac912120c840be819d1bbd18d655d89690d0624122f5c9c9139617ac29189b08c6315c42d4424d8bbe187412685fb0bb917ae4e689c91372272c4d888e306421ada2dfc57107520eac1e78b671275154e77485b08a8f00545b244bd82ee241a23ac7110d050c762ba85a881c7173c37e4015802a15d404d857307520eac01180110ae2065c1878317079e025c0718fb708ea12f42a3831d152e18ec14d8325131a2c440d5817d1bbe381c2848dfe8a8f36142df44bd9b0a151a23ac09b002a15cc1d5831707520f3c0718fb70aea008c0f780110ae2065c18780971f5a0e3425e84750c76154c14d8d850d1e05f42f583251c0e18bc70145eb952a294c2c383231c0d154e31d8aeb160e0a6c1f284cd0bd6238c58c8a1688eb11d4385863b127224dc4dd8acb064a33fc72681fd1a6512f62b983ab062e0ea41e78fb70aea008c0088571032e0c3c04b855310660a6c6c281ab08fa05f43fa83251bfe380c7038ddf097a142458b45539b0a0ab2071c7cf002a15d404d85730756008c0f785710aa60fd431b863b0e7e2c345c985ab15e62874265832502fa0f9411e85ef01c5181e0d3851c8aa70eac01181ef0022065c18783f501061cfc2a98b231562268c192817d097a380a2a9c4cb0c7e264457a8a9d143e05f41f28325047a17a4071c95917f9020e36d8b32802b026c00a80830bbe038c30385531145181e2ef88b90aa712ec2a945bf93b627041e989b48a8f2c7455683d31501020e3e780158106177c071809b071a16fc25d80150dc2227c26585470b5215fc2a8871f0e461a8c37787030c0e18ec42e817d053621e4428823d0c4b0a9c12e4607915222743038e950222225a303c8a9113a220c1f2844f0646100a2a3c86910e2219c793899e8977187474e447d9322256c1e9896488eb3bcc37d8546855b27844e283d3136d020e071809b055a1784041893b07563c8c24d88a6855b038c04d8083114e0b542a9849b0c3a18b42a983f5071a11f42bf85ad03220ab42d58b0d02fa11845f242ad8c3a18b4039838d0c6e18fc5878af5122a26440be82ad0d1a2f7c38582f31de611d4776447d88fa16ac5668b0c88fb18dc31f8b0f159a2642230c4bd0c5e2c8a1fac99313bd020e119809b1716020c1d44281809a0d3a041c01501063c12071c09b0c6a1b8431a80e301360fd414d84610c760c744ed80c705022bbc50d817d07ca08f448882630d4a1a9c38886f30d0610145538b1088c30e345808b2d13e20f940638a2b0d3e1a9c77986f308e2101425d8b1c87eb038c4c280e30d5d0a061c68981131a3bd45bf897712aa11841fa40e3813618d4370809b0c6a181c31282810c76031c08a838d0c620a6c347819108fa132c0be873107ca16a42bf83cf0aa2249c38f87230042004435186ef0e06038c1318b73080a11c46af823d0bf210945084731942a16a411e889088fb2bac48783e502ee285c11e847d04c61ee4353844118591a3e31d897d128626241f2823d0bde132c39887170e3a1bfc7e785508c6318ec06385ab161a2bcc265817d07ca18c418d832314da16a42bf85510e3e1bbc34784048503026c08a86350c0e1894063838d10c60a6c140886b099605f42d4857f079e1544493871f0046008400886a3032e038c1318d63047a12f450f486b871a2c3c57b8a251dea0f9411e8ae307ea110478b8c3885030e344c38991132a252c1f28ef5099608f44bd83f508820a0420285b31d65218e2d58b0d02fa18c418d8323150e16a42d88387079e08dc49380111d69181e312809b0c6a181c370c93b13ce249a31ac115013600541d483cf16cd189608a809b132616fc00a85a90c3a0e342bf83cf124e0c5418b893b1272132c2a8871f0e461c0c4ef85df05361ef431d89a913a217bc1f284710e2e12a411d89cf0bf217722dfc09b0aa7279c1d4454791c6274c78789d885a70b4c352409b81360f06402863b0ff10b4e1c8871d040a1544113857f0b5d07760538f4e823f07745b1409b823e15cc2ba838d0aa6026c5d485730c4e18d416983c113ae2a5a1e0c571165a0c7631d8b0885a715d42df409b823e15d42b9855305a60f04312809b02fa0c9467f87130e2a1bcc3548bdd1ee218ec5c1409b823e15d42b985530ae2026c44f4123986e102204dc62505a60f0408f85750ae6154c7d686270b3e0e3406380770dc20c7418f81230c6e18ec42f829b0136140406f8ce919e20d642a3871b8e361b3204dc571142e2c1c534823d0bde133447181110e3e026c56c447d942e11f4583485f8ae22c32091c11f0c4e0b4c1e08625071a01dc370831f018e15c453b885f166604445878ae317861bd4339812290bf047c2b886db8c7e))) (q (ReplayFast.packedGroup 6 0x5be1fa816f0bda18dc31f8af482df022423d825f02dd094e2b888030212094c12a8f0082df0ed416a8b650f9e2e4c1f2838f055218ec7de87710ee615c439f8a2d047a111c18d833f065a05bc31a8ecd01ea130477d44478ae23dbc3f085f316790aa63e78b93071e0ed45b283e505aa1dac3b48b230c722c7c2b8873f143a08f42f785ab0fc232b419f832d02e605bc31a8ecd01ea244c43082a71eca1bfa12fc63f0c6e0ed4044847b05aa2d943e7863d0eda1dbc4c88a9d07ca15c42df838f0e7e287c11e85e905521f8418d833f065a097c1dc863502de111c30284c7099a0b1c5708e7109f22c5c5c48f728fc3042427b80f5098e3bbc74d473f82de1cfa398c4cf09f51b662b88cac88f70fd4044847b062f18ec31f83168aab18fc5c9447b907a02243f083b508f628743988af3163608f43f543b98c861c5c34f86d90e3e09741dc81fd0aa91fae54d838f14da0c7c16a8b230bde18e458f85710fd60ce42d58f6f195a17f442ec04d174211f40c745ab962a16ac2f547eb8ae20e3c2018efb0de203d438e85eb1ede32b436ec04d0e8511ee31b847b15e9097e16a8f831df61bc437a80f50dba1aa43e383b904be097403a80c502e604e431384f888f70f9431b87cf143e29bc3f5863d047a17a415484531f0615c437686f50c861aa4266825d08f62c5a3f0c0890fc20ed442e87cf0bda2e4c7df838f01ea1c9477d831f0fcd218654d873115e63a6c58d485f826a04e4050808c90bb2b4c56147e181123efc07a883d0c6e1f3c31f8af50fd62a743f0838f1df521361f28e9a907b0ed45b248038f8e3b6c27c47eb953a0c7c537468d89aa134c34647e188a61f8a22acac508aa296a3e3c5d909aa08ea3b3c90502ee25a2398caf307ca2b0a392c82b0fce113c4014723879a12da389c06d00e60f1a0b7c16f03dd1b866ea84bf1d19113631a82c68673113419c844b1005113622687130dc111365598ac3089a2962389c44708a6297a387c7e90c6e1f9a37dc06f003608ea370ca6d088a2b7a36fc24701ae0adc13746db85920b2c03886348d6f01bc03882ca8897112c22a87e08d1b0b5431a8025020608ea339c7e3089a2022338c097096118d6129825500491846037806d0271182e04b82388c0f203c1c787ea8b8711cc3e345ab899a21322a3c5e11d5d142e1a0830f074d11f62f0861d04a613542ee43b589320b542f0861d011218b42b883b50a160cec2a3833b08f9142e31e84990a1611f42a3c641155e0f4c542450b88c630ba23ecb21153a0f5453743b58bc20b5430e84990c5a15c431c83538c7620a218bcab107a62a1a169ce6f1cc60ed469542ad82a60c12126c5710e8d068e2e6840b1de104860bb825c821313dc30884fe811317842bb84ba810312542e187670aee0202041c30f0755005e0218088800f001c00ac8270c7620fa003c0150242142c1d483cf000e189c2d4400782420054003850b07560ea418a8083062e09341e78fb70c620c3c2f1838d1e4610642ba844108c6068c15684cb083e0314084863b002e0b4c37f871f0aa2238c3178aed1d262b6a169c23d0d46098c12f817d1291042623e817d105a1fa408483d31551042626583d30a4604220d1c939034618ec16943218942284a169ca6915b22c1c45e8aea83472bdc5718b2914ee289458784a107ce133411e81a2857f128c4474121802a12447a5800707d6122415f85e306420e9c1e78f2302423edc28b8b8109b6069a090c01507d6124424480070642020c7a582bf074e0f3c31885ab0bc63c8c2ba80f5071a151c09082ad855a18ec31a412189220fac090863b0c0e182c41288e306a6254416989708243132c23e8671024222241e988828243132c09087f48ce32a7409088a88a8f2a4c44f88330c7626241a985468c6b26cc4ec82d3139d182e44988a105a621fa303ca8d152a0b4c52945ab88c62e9c1c489d50b5d151e58788e3160d11860be88cc8107117c7e34017943228441698a00800f0fd4003832107520f3c18e800706420eac18a801100460ea41e78083002e00541c6854703de118424c89dd161a2e4c2d5873f02fa17b47dd84cb0c0e18ec51683d3047a2a1c131845d0dfe3a545744607899628742f5823d04c61c7a2f6caf30c762c12230c00706420eac00885470046065c1d48097011a0f3c0418b0d1726229c2d5807702fa344c2308d168aa7008400880da89d717fc26d85dc8107020c1fa43218a16005211dc1ef1d99020e00380150a160eac01183a9079e0c740f7873f061e0c5400885bf002e08ec24c89dd083e110406286370c7e020c54e8af51322287c0be823d055217a412e86930642182c53783e708ba2b8211dc50b0b7e0ea41e7831d0756008c0f7831700420b3c0868fbf1d9a08ec2e786070c6e18fc0418b171322287c265852102fa13aa285c5e30ae6125c79144eb85522eb2242c4a915b1001e1fa80151e96229c0038015090a178c24888611e45121600a80070922178c79185751f5a15c42b983eb0912211424284cb01ea0e340be8b9300ee0d4c47185510c7615fc3178b151a26154c0cb815f0a2d098e351870904c618d427744858922178c42f8f2286a71c9439186730dbe1a32169c5ed0996161c47183550a461c7c387850a800f0fd400a80071e9620f2003c0150c6e001a090c07702fa282419087e88213) (q (ReplayFast.packedGroup 6 0x1f9431c87e8877303b421d43b583fe21621c7c3cf14950c5e2918b38859714e429d853311f90aa60bd88c685372a1c31c8a8284c725647d7411f8932106a003c0070c6e047a12ac4eb0049047e08f882c847701341a680230325047e31f8007800e20ac00381078c762112040c0fd1045001e00380811046001c04080fd8c7620ca003c0fd187e08ec41380fd055212cc16a829b04aa126411d80810c3a132c1268573000e205c3d9810707c216ec1f3897115c22a340be838f04c61c7c2a8862f095d041e0838a051286287c508838f02fa12a42574107899608f408387350e0620243f6882d071e2292083c5ef0bea2b8207ec23b104e020408385ed077203f411d829b049a04441a488170f661fe43f6838f0afa05f43478990820f08ec413829b04760ee408380fd023e0b2c18b8a05128626a45088a0d071e0c940be84a907ce0ed45fe4317853608ec1dc810701fa0b2c08f85ef09961ecc11e87f907ca190c38b870b0dfe0c5c4b888c115190c5e1f284a908e20e3c3f642cb899625f45688ab9142a274416585f507c6143208fcae1163a2bd44f08ac507ce132c5708991143e2a742fa817d047a256467f4107877208ec16a8247056e0c5c08386170882209c40b87f9023e1fb21dcc61d05aa126c1fa824d047708ec61f823b04aa126431d829b05aa18741548fd30ae61ef44108473107e18ec1dc8a0b07a6280a1dcc4cb0c7608f41dc83d30fe90ee631d8a570772298a239c74508c6173430b841908360a9418d80c505d21a4c41f42e982fa0ba2154c25501fa0fac154423b85aa187411d8fd30ae6044431d847a84770a6c16a861d08e63f4c2b9823b0c7620fc3e9863b1042132c3de823d0fea20541dcc38f077111ce04082d50c3a091c15b831704da09bc07a8107018a0494069830708e615cc11b8aff1b0a1b72239c6410c7611cc581457d87ca0c941c78bfd0e163bcc238849f000e0c941c781911c0112be0c88e0c877317d41f385aa876b1944385425585aa1b7a07ec29b0bbe020416a861d020e1254791857d047617e45c683f1095e03f41dc825501da17a2165c9d111822a4211dc2d5020e0ed42ed823b07d6125430e8573059517a62fc83a70876004422f85e88bdb17e42f5c2b70df916ae7778e9485d30ba449e4473902a11cc37f86ef178620122b9c49b07e90ace2fd82b30df9143611e895889e3128c2528ad6888f128c252880687eb15cc3a343b98c3a306c11d43b5892a041c5c8839b8e461232154c10716b62e441cd84b684a705e43c741a1814a04ea0b7c19d0a1904d601183fa824305f44fb411f871e0c947c18efb0de203d438e811f1d9904262d882bd070d02261928f831f8a13c2040c2d50c3a0ed40448081021205bc3e7824703421bec39f812101ea040c7e88f6704a604d45b282a90c6e2a6c2f58a6c85532a742f58a6e826b2bd431b85ec82431c047ea4109810202241da829b02120484083813505522b0455f8a89141a2ae456289c70b560e3c11e8abd11c624143b3871f054e3d92154c1350242041c084829b010202241da824d0b561ecc40b83e5104e1fb441687c90f461e4c3f18825071e17bc11e82a7063e13341dc4135824202041da813482430b540408317088e0932084c29b010202241da810901ea041c09a824d0ff2205c41387ed071e048415286170dfa11042e58efb06363d8a090c3e51d361bfc35187b30f921e8c0908792849b20a4104c639105904d608380f501120b5430e8247056e09bc30b86fd018a04b422085f7049a0824560876d07ca101437886ed0e3a3bcc154863907e9042616a87c7062e04d4313810909f20cfc3a1413585aa0c5c165823b026a038a165c00f003e17a209ac2d50476095409a82f503de0b2a3b6caf50c722bc218bc247056e1db212ec23d07ca30e209ac135026e010c0704081862e0224040816f0c760ed412e847b8fea0f4c3f4425d853618ec04482d502223f4c22380f50ee2097437f847b107d097631d86a30f7a1f4c11e825d054e1e6a12ec25d0f5a05dc3cd47718c7620823b5c63b10851d9627b804d031d0c5e31d83b5062e2b045b2876504a61b7218bc6410c7e18ec044876b168a1dc412983168ed71dac12386410c7602241da82d50c3a0adc36e826d04de044476d80c5025a09345578ae7160627d41c78ef48ed702240d047698ed61f7a222c4450fc5068616a8247020e3b6c3b18ecd034217843b44625812e12da040c3b5010205bc16a81070f8e12542f0861d0ee617e41f884af0bba123412a86248ee7125430e82d50e8e041c25b8099012e0f347768f15091a0bd43b7c5cd0df91da624a81070c3a0bd47918f15012e3e7407e8f968e0315c440143f387e63a9a346c3d10961094e16a82470df61cfc346857104a63d8c27c8103176d17ae1c7831f109a3bec380845306721c743b485ea8edb3b6c1364769899e17842fe8f750bba0fcc3b44445888a20223b5c4490fed1da61a58ea709f51cfe069818d04e11b7615b863d8dfa298430b4625874e00442f4c0e110bd048611e81208b5715c42fb8f6f10ba32b22a3c23d02ee1892263c85f008e04e2260cf0109ed11ee2398a8f109a2ada223c7c70ae2042436e84f887eb2bc454c8b13071e238a154ca9d109a2bd20b7c16f1faa125416a861d0a8d097e1e683a68103041c24a80810915) (ReplayFast.packedGroup 6 0xd9c740434f878e1d3c2b485a90b2616c44e1872719923dac774801d8016007444c84b1069d270e2b484b50b610f1e2b485b1096a0f1a4c3c0a700d512d60538068878f15a42d485930eaa1c9c1bf8373197a12d430c85690b6216a42c9874f181231fc4e185df138a120c59a8ebd096e028c2fc845f078e1bf41a484d1130e19424e2c9c5073e3cc44e3845f096d271e5d98348938b123461481a308c9270e25a8479027a31e223bc3bb08ee244a4e0c00f00460d3a4dfc4cd188126f606b82df093218421e4c5770791251661089448793125c1a083c89377070c0ea8d66937307f40fd8d56936f15ec75149b58b9e176428949b386de3daa4d8cc491a6d26be6808daf0236351a258c0991866117c2584397838607540e78dd884031bb41cb8200935b141c66549ab8236340a49dccfd127526664cc89ab18a607e462c49ab83f607f464344e799b6139c67349a79ea6320a4d1cc0106b1267e038806f05a22e924cccc57190a07fc65345c58aee17124c9c57709ed26462ba8746913301c40398898931f028c04541eb8ec618fc02481ea931717842f2898a931b0af418347af8f5e1f0c0638776931304542864461890612c2101c461040626224c5c2110321221649288888d7b193435e450d91120ecc7ae4107820e20aa228c451105100de01b8884888f111c286882c83d707a40f5819282df17cc0b7498789ee13e4133804d030a177439b83f900491ad67158da504fa39720ecc6b503b126162f182e1147d26060bd82a7047a3b1a425c00f109525f6124826c92f715e427c4977892e0d0420c497187a230221f8c3f10d25146e4b4851b192125a64b481bb036a37ca4b4cde5038e38724acc6270c5204da4a7c5e30c36124431649318c4e18ac11048c5929e24c40bd88c48ddf1bbc18780608ed3012c20c44d789ae1da249bc959126e046c6d949658aee13fa4aec0b3016e12224adc499083d256608e893692ab047408b8cf692a339642838e1e834b0c2c28381a4899706e4265494b892e10824a4c9490236045c683494999f604746da493b927633a249cc93919b925166768d43023235424a1cd3f0232353249dcd4f0232350249ccd390232352249bcd05022e33e2497c92f135605dc4a2492f82f605e449746758a7a2cba0a8c11d1ef619d40a8426b84d61caa49ac01d069924ce0148078925b05b40f64921879a120c7a14913879a3d0a488c46d0219192e785864a920f0adc30b490580520162471c00d11c5065e02680250666065a480c7ad00ee1fd2471c0210699237e011802104ae1cda459cd9304ee3642361c6c30cc922064408535116523760b381a691af02e407748d5807a03820bfc50702fe0d62466c1cf18c5231e1b3892091830c3c12f48838ad6220a45fc0b101e122f60638d0a915f30ec02d4197809a065a451c0e304da18a445148a985a209c21d2c3cd074919862f28660914f18642b68746914b135c28a48a3975e1bf2158c2d705610e8e1d1848685630ac451b48a1809a1c7a44fc5090a0a39aa44ec16b0355214e1d88852912309ec0df895e911f10a47a64889861a0d5a178c2f10c592216185836108020c9a441c4d10ac521fe4378bd690e3342c437cc35178521b62af83a690d71264771486984f209dc6cd47698ad21da2433c577172d041624a8104830715e40c1463f85a218fa431c491177d218605880ee90bb0c5479d417f839a05fa42dc2db179521361ba802f00b1211601f8efc907f00f4032483d818e2f5a419c59d0b510f26036807307910de61bc8f68818717342e780c29007134c19984f68f9f12543e746fb8df613fa3f5c2f700c11f8628885dc8f9f2cec04e47c7875601823c7c13b026e02cc5f94773809603823b8c4d50ec9040e01281030db51db63cd863b0f2519ce0c686728cc309145f3420183be08020e2c691038a19823b4c5910ac518ce3198df48e3f01cc38f44738c3611ca3b3c7671c9234940fe8df08ecf1d9c0fc81ff1a411d9e68881fb1bd511ce1278766820b0414239476787e23c7a396c04100cd194626884f90e5a19423b2c57109f1071649a81c503f619fa3a1c03510b51cfe3a7809c82c717640b187648c7f091c13746378c6e20b431f88448c6f18dc31d882a8e6b007c5ae472d809a13da392c1371e6a04ea38fc30f00491c5e11982248e17028c60f84fe8e0718dc31f882c8e03178431685d109f11bee1a584d309f1113e22786370e49153e2a781e08ddf24b40304693862a0e9214fc0ef053d0fce2f086770bc21a4c1f9467385be19ca33bc2451e3d0a6639682988ce73a9c2d680cd04dd132e2658c890cee376a225c44b0ce507660bb81d88ddb05dc5cd46df853e02f42ee46dd86d20dfc65946938c023b4a347c0cd004919462688565181613e22d6c24904960092127c24f0ca115f67a385ac899715f4265465184a20092317c59d0b5d17a67288cbb037638c22d5c4031f060f8c568457d838e06c464b455181ae09ca22accb51c9e06ec715445389323a5c01280cf0835113e227845308a914ce0438d4a889f2a1c567844f1645114e229845114dd111e223881709522022107c20f0ed1143641084eb89422052265ce190cee32a20dcc1b903ae074c0e08c94895f15bc30c862c88e311c470c81c3195111ee11f823d13f911ce1fc848888e306f40ea8c9687cb))))) (q (q (q (ReplayFast.packedGroup 6 0x282c21e40eb99d233c43aa803919b219b466e80eb012e029c5058ce1087b19641438d0881d733a4678866d19ba141c2738cf30eaa00e466c804f0d1203ac6708657013a33ac1b483d1061a33bc1ac843d184503ae66e8cf10eaa013c0de80eb01391a266748cf10cda3374283867d0b4e338233ecce909ce33cc6788755007233640278657013a33ac1b483d1061a33bc1ac84bf18021b9c1ed8bfb0cf7010475a466d807233644f181ac89cf33c4273850319d108b60fc822c89cf33a4678858b19c212d42738ced19d233c42c58ce106d2168401c8cd90706339c0e6869d180233bc37389fd0cd9139e6748cf106d2168401c8cd913a61b9c600835906b60c3421184e719d519b64e78cea8cb30da4283873b0dce300433e889a8caf0f3c429464f802603ba273ccd9028604f467782c119ad0a1e01c8cd9002612fc26184e719dd087e01f8066839b0d7c10f415d807233641e88cef039a12fc4fa40eb99d233743278cf3079e0f446758cef1406004c0a1814d19b2335401c80eb189a222436686cf0eb61974143815c8c8f33cc1e88cef124a16960a6814f13c1157679584d1835a02a42d242af99c20abc671801309a2191c66a44d189a213f60a58ce489a3306466d8285035e08ac66f42af99c2075426886590d6206b413a82ae89a33cf41cccc1919b50a1e13a80ec83cb134427e419f99be303c66b40eb8026232a05ec1a719d206a418585010d3233c2055c56f0449004e00980bd19b1004e67480ab19ba1c6c0098039189a00660bf8000802703ac67980ab19ba07946778013003202f466c803912e231340dd8ce0817b02f468440eb817a335423080eb19c202f466a814b050d03ae67480ab19ba02f466a813f19b200e434a8c4c8157067c67480bd19aa02ac00f8399189a0dac504850106b61b2c33681a704ea03aa0cfc0bd19aa067c626855b8072118609f8cd88733007c32b81a6833f02f466a842303ca33bc0cf8cd7029633941608ceb003e06a4674830d003e14046788699034d0b061e68460852714040d4428785ee33920f2c0bd0fc1067e05e814519a905760cf805a81ff06ec0cf8a00817b33a405e8cf3052633742848a14817b284c5068ce50526337405c8cd7017a02ec5b78b6d142e15341608ceb050e17742ae87e919be09d40ae895f0cf61a2436981e501fe0e62143c2870172335c0a48cef086a12da160c55b0abe0b042ee4a17850e16742808ce9142b284c1498cdd0172335c09e8cd900721c6c0008c4c94270064143829319ba282c67842c1852e2faa143ca0d19ca0a4c66e80b919ae052409e8cef19b20f4401c8cf319d23134284871b000206fc67182870581283e0e1805e941b02e40a38cd6941706f40e18ce110a631321ccc54d0731281649383a709261222149c0b919ae2814149814719c9282600f81a8940b007c0d34a0386d6073462647e1829a3352287c50f0fc10e661cc830d19d128060dd805a8d3b33a434e850319e11a76674830b06ba0d6460086e70d3a308a4fec073079a214c1c349f58e7633c24f9c161040e07ba4f8c1c319e127be1af88f293db336c0e78cf093bf081c11c4699850a1a646714657807216964f18cd88b1f00b41bf805d0cba1bac32986d10c9a169467985a10a060f7c5fc881d19d60f3467784a50b1d1696016837f00ba197437583d119de169432b469d8b4233c201cccf10956336c674803913be1a724f1c13f0282278666a829319c908ae0fc822a924b05340a48cd5168e335a429c04f014e027234cc36f03ae0d64492805e80af1cdc5f4402780a62dbc5b68f0d00ae336c013815f005e009439b8ce68a930d7c37389cf0b4e33c2273cc1d19d907361af8ce700821a620bfc50719e100e6185871b0eaa152401c8ce10b4e05fc1e78ceb139e2df4429417f814a013c04e403993be33b43b08ce70616029438d82bd19b6139c01c82ff19c607340bf8cdd1d6a003c0d487310f2915264ef8ced0ec2339c1858cf30b16168467082bd19b615240e682ff19c5277e052844113be0e1403449df80823ada39dc5a707bd1c6e1b5836706be313434ecced0ec2339a2a4c50319ce139c1b18bd90e36152234cc35d00cd1a560dd836b1f4d193e678858b8b161cec0ea81d3037a07246268ce319ba336c2558b8919b20504672458b8a060da42d186990d2a1a7460086d10dd62f641ad858b0b1e193c1ef8309061a12942a683af19d6097c67742c1968e335c09e814719b20bd467241ed85820b840f649dd86be0dac65f49db898612e46e249d98092037249bc9371a7927164e2880493af1e843ba80c70f39274e261836707bd27460268350939f0ec41ee49cd86fa0f7c7998058939727ac1ee48a58bee164445249c7938e37e471581b51969271e4e381c3036e32224e3cddb039e325a434c1ad11ba135a238c4711bca075c6414471839607346514455854a21a46d441b9837211c422a49c59ee21ef24e1c1b70386324a4ddcdbf038631ea4d3c1cf036e31f23f4c5d90aba2faa37bc6f70fd231bc0dd8d72913302fc08547e9937606f4631451b8a361fa41cb89a68fd3146c0e481cf036e32522c9c74f1dd10f1e5ce82db01bd007600e834f8fd218ec3f1401d8e9e15a42d485b1069e0f1c2c9801d046e3aea2c9c34f138612c61b4836b06be330a1e3c727014e0194020836906be) (q (ReplayFast.packedGroup 6 0x138e085848c8977138c25d42ad85b60ab21cbc39712d106ee0dd8612862f186418b4343809e0d0a32bc0730cad07163ea81c480b700a402d467d884a3d322fec5750bf919de2488b78855f04bc157466d824a0c52330c56b12f1196e30c85c90ba214642cb46598c022172327c04f1089040e16a810284a3094436f46478c461c92174c25905d1184e1138c128c07179433b45fd85b21c5a29cc539122d16f652e8a67094a29922d2c2cf0db5163e0c8819502c224c22c5c0a11f09160e0248efc8adb036c06f804b10c502ae10880aa8abf07ec499415d808e0c3c1df834c825b02cc096815c8abb0bbc316428d8abe3b620b5c16b06ce27720b5c16b06e20df465e416b82d639f2117c4c9051a147c7e2822e8ab715d44c244bb800e15ec25d45578bee10b43ae8cac8a930b844c8453f8aea3b2a299c3250aae30c4378401d803a20ca296c52d1672161c59f452d8b06161459b4527967a2d142c08b428a231f3c1d0809c888b0cdc7b1420f841e11143fc450f892e106227ec8bb1f5d13a615b80e31d89139e16b82b704da173c309408982f602221f9c24507e5138e2b684ba83cb15ac0f244df806a0c9c361807a851b110c2ab40399dd200e20d9c28d036513466ed8df504fa364a23cc43111ad11c63018fd488c313242f885bc887b0cdc4b2442f801e007c06e439f8f0e1ff406387b6811f02840474399818e2d3a1a1c0a516ed0c5e2b7839c84ab09143308254862b02cc08642af81420a56021808a85270f3c7a2428d938e07042384027804e14fc14685390a5a2c92146c53f051a2cba0d9c9c708e206fc0d98c90852315b463b428d89c614fc18b40eb89be03aa145c01f001a064a143c2871c8a38540da8cd2850f270c65281cf1bcd0a161428287137612fc144cde30386323a143c9a7039e06dc25f8ca0850b0a146e384bf1c250a1614281b51b9a12fc7204285990212fc66842838c322ef213ac57517a908be19284e8845b0d0c7c3422b80e60f3404e41ed8c520c020f4c4a115cd074e56a84a515d9074657884f11605072e393870e833f3b2425b417f8bc23d5a0b5c9dd06ea33120b3c669019504a609480f3018503fe2b781e90ac903ae1cf897e817b15ec29940ab814601140468e9f12c502561df808280730b6c18240278a4e29ec7c88a828033011c38f40138b2e166c1e785648003000404a8093007231340098b6f16da05fc0758cdd003205ac142828d052a338c0e58cdb02be009c05e8ce680a7091c45440198032335423080530cb61a6c329864d0d0e006466a814519ae05fc0758cdd03a2338400980ff051a0a54674819f19b6074c66f8167058a303c5e988e103da02aa0e9c00117b608b42a6859f0b462f8c679419f80020254049801316de2db40af802719ce0a4c0e640ff8002006466a814519ae05fc0758cdd03a2338401c8c4d0026067c66f822b01fd067e0a98c0e81d705fc00c8cd501d6194c2308b95003233540008039189a004c17a815319c622440a2819e83a3006466a8001015211820bfc01909fa33520b5c039189a1d744f640ff8eba336a013c15f00ad006600c802719b90066674801901fd009e07f864d0002009c327842300723134268850117ee33a207fc001004e193c5b78b6d01fe337426885fd02fe33b4217816b034e000401380a919b203fc4f18cdc82ff193c0008039189a009c07f8cdd09a217f432980950126004c5b78b6d06fa3cf44268cdb19ce1d740af829100ad03fe32980eb807231344f8805380723134674836b00bd009e67480530ca6009c66e80198c9e108c0bf801880a7004c0768039189a33840138cdd0376193c211827500a633bc2188ced06da017a029c039189a06ec0a18cd90e36017407f800311a21a02013cce10c9e00040498039189a004c076860105120a4467181d100a6194c013405399d200e4626801301da33c41b78053055e33b460e80ea80a7193c21185010033193401c8bf718990006674800100a6337401c8c4d03760dac00c415d88f20432029c053000233c43aa809d19d2162c32340eb8b4a33ba000cce1000233c202ec36b00b900063aa80010a02074c11780010a0e33a2000c039189a0004029874b19b900063aa8039189a004c5b78b6d0002070c0e781d719ba336c671875d02be0a2c141805719ce2d34674400181d6000466e40eb850e03ac3aa8f2b19d226d401c8c4d06de1d540098b6f16da057466d875d02be17fc02b8ce7039a00bc5a842878eaa0004117ccdd0aba306466d8ce902bb00e42c78c4c800300e46268ce906de0002075c7550072313404e837f079e33a4675881d0d9e19740ae81d316aa00b466d8c1901d633720e9c039189a070c0e7839919b905763aa8039189a0f3c6758ce9103a1b3c32e83d119de0dfc0758cdd0a22016401c8c4d00262dbc5b6802f005a339c66d875d02be015c14887e081d700e45078c4c807303ac280803902ba19f4670415d807203ac2808ce909ce33cc6788755009e0da404e83cf02ba33ac373830d134500e6075850119d2139c6798cf10eaa013c0098b6f16da029c670836900723374288822f0392074c66d8ce3007e1d740af8283004a143c02b8309062a339c1ac8ceb18021522117ccf1014e33842d38ce906d2156c66a82870e761ba434d822e807333a467880a719c2025c3aa803919b2) (ReplayFast.packedGroup 6 0x115622a8da91b4609f471448678722081234ec3cb075113c666783751d0111c623884f086cb38d41b28e368b7b219c2de869d14dd248e0158029000112c649184b0916b18ec594482b90560dfc1b98cb0905732d41ba8e64845b1054197822c902720ac22488128dbb3c7410f82728b6f3c7410f872d04e2176c20e458794f21f92206c42b1cd908361068a6a83d317940f442478dba32d41b58e6a83d3267c123863f09b210320e8c1e903a1136e1a9884289b3176426c84db0a970a7c13744f189e20adc42082b70c8220aa278cfd508ca185a266c5811169074656e8b21095207420f4c4f103d20742106c63b1509043631f8763048e0c54106810c859b39b471685071cf1083610682cc881b10342ee433f856e38ba16ec5b7080d05be266858702dd09b630d8baa8447062411182dd0a9609b4196833f0b5908b6116826e92bf05ec4fb495d904a0f5c3f847bb8fd226f41998672834301a479b8f1d0341191e0d5800f00cd033e06a80cf11f50a461488800845b176c116448d891a1eea1e3c623078d0a6e5ff829a8b8b0cc42e244d38c42191a198c4d306611ade35b8c4a92ab04c420980de8d6f003478586230c42187430d803b007a04e2094c13102511966010865884ab179412a46518ad61942226c6b7089919ce33980d281e322fc078824b173124f67418e8706ca33422a8c2af060d0b7e16f8550845b092414f822d0b5924e6255898c926b08445e64933847a24aa498c23d13fd0b5630e82d48f6f0afc24245c78b8e1eda496c93912aa26ac6d841d383a6128c75248e591f23d8a086c763048e04322b0c5710bc23b8a069c2df147a09cc06985ac8a5f0b7c2b085ad04dd00e604b815305d600e2145c26d04de0a2c4ec442f849210ba151c3870546239210ec52f043924ae0638122924b0284110469b8af61a6a491c9b306d20dcc65e491b95ee128457148e58096037246dc8e50c76236a48cc2e102fd0cc6198899291670d044c943ed89a60fb4770445188a220023cdc79b0f3318e43cc464f89f613fc2eb8918898315e426045398c9e23e41c3452f9d1208820b1c5d902c513e610f872d09fd0fce45984d307e5058e0b184f88a43128458b44e3801a0232242c48515d5123629c85210a7214ba1f5c3eb0922138c059848c838b03dc0e240858712021475a429f81b20a7a3b4c76908350a7e068802484a3094414f49198c4e1062436c0b301b921ae1eb8a5490cf16f425184a914bd1efe043849b026d05b60b681f28f230f9c43345e38bc621aa297c52f14e10b562ad85e309320b52086c10d1db50b5616a886c8adb1efc155879084cf25742b6405784ce015a429c2dd083e214c1f783ed030e06040124917808e2f4247fc499174e106c1f7813891ef23f432088f68f631ec41d983b11a4d1ec673083b71a5104e64ba8138804f009c739477b833a35ca3a7c7b10ef510be2178270821b043418a828b00a5160e3a785828b4b1d3c2d244c18e9e1302288c74f0a2108ae3a7822a84ab1d3c12a40398e9e00e2469c74f11a500663a7801880af1d3c02b48a18e9e228247dc74f16f5065e3a78196889b1d3c22641038e9e040a38fc74f0e3d11ce3a784728ce71d3c33943f38e9e0fca229c74f08a516b63a785ac849f1d3c12746358e9e18d22e2c74f0b8923e63a78f0091c31d3c5bb48d18e9e3022465c74f16bd22ee3a78eba91671d3c75340258e9e0092454c74f1d2d229e3a78e988f63031c3d84263899217c4131489b8af60e722b9c2db0ae514ee16d849b114d148629d852111f514be29788f8826b007c09a43f787ce1182048c0911dca010c20f43a38e9e0fdc1d180249133177426ec74f09b91a3e5a38f18878f18a41e345618e9e034c34744d189a215844598d94864f0c2c1934893847a0982429c85304e122467078ccd036a38f2436c283000d081603b820490cf14947aa485d89222e8a429c5db083d21162bc8984903b0b84043857b04491fa606b82df12b61f862ed826e8fab09e413b8d9c85d30ba471847cf87d603023ddc7bb0f9e2c9c29e8a7c8f9f14c42928a748f7723fc48d8523124503ee25484a301f6224a3dbc5d90b9e17542ed8f410a3115964968564896329fc2588cc88eb7090c11f89a88e9715dc1a084971eed0e0677c817307011d0619b89928e4b3bc42e584fa8e37126421047178b9617342318b868ceb06ac26ac4d502be13e22a2c3b301f1045e4d889af023a045c67a42cb8cea0b2c7ca8a730a8a246233ac717150619d449547179f263e5429b88fe8dbf130c6eb46939d020d7c742447f88fe0f3434946db87660f6c4f5807c87f310a42138e5287ef0fe41fb80248d9b363c0a48dac8d97168c1ef46c3879e21b2358c9ef16ae291a161c2c3113113b6264817b09d912162428b0e8d3b128c2508a628d37178c3a04567859e0b1a2b0c27b1bb90e8625c86e085d309ec6d5417985d223940bc817b12790d0e0208350809f0294027815485231e2406387ba813b26e4000404f81ea0a4402780a5092a0d0c615809c868702641d0848b091a3aec2eb856685231254052804f00e20d0c1d0848b091a3aec2eb82910ac218a42b78c251656217a296c44b0fcd149e29685268d3331445e788888d2b0f3c7a144ed8a4a13b2344c9770bae219a340c00b126913060c184c08c27269443980c713f5))) (q (ReplayFast.packedGroup 6 0x147631c8828813b000404e81ff1ae9143e251890c84a7094c3c6817b0f39140e31d89c489e307d441244e78c762142128c5d70bb60942129c17d04a5137635e832689b3271431c829089af234c2d443a3892a04141d144c78b3202f2246c5c91b01122e0118fc8890b08fc4984407864a101a197c341065d11a6153895e878f18ac1e3442f8e2e1d121d1c42f07450e8624f83a08157262c05542678922099c5d341ef83de1132233ceab16a510be03780730915033e2eb80cf12b5104e2c288b8881f16fc3f543ed9aca35f40e38c6e87d70b6c13643e7814e08921f2c62b04490f5631d890e85130a240e781b719410eb630c8898863b260c18e43a996560e2218ec62b0c5217041e542218b820af411040d981b232ea022c045126906ae0d58f8b12f906160c2831c873715ac33a431d91f6239218cc14b1cb90b7e4ba84c681ef25244a1800081a3034407b405d805a0172165c09d1aa90afe2da8f61106908be3e287c30fa21f343e087cb045e1f22158ca950c762aa214fc0970b350a6e14d837b06e20d9c73f429b8d260dcc1b48e7c84e732ec1b58e7a84d32d0441642638912123c31389e71409095630c83ac84971e0c31d878a849311243e4423b87ce098a0e8c7d915ed061e0c381d0845b0e6c24441f58c7620e20c3c18703ea147c15f891a83eb074c57e84a115c9061e0c3851f0909061e0e98b1683031e8c31d87ac81a7034c0c081870a5d009e4c2802703db3afc31b41e98c42186c30f861900c21bbc34e41e58aaa1fb20e5c6c506c619120c9c5870b2e0a1a0c4c77905ca1e2a075c0eb189d03fe0ce878681af146c3cd405385621d8c1754027804e014c15b80d708ca0a7c3f440d7920e014e7ea802700a611a415b80d70f7618f206bc0ff004e014c2348465021a0adc16b89bd01ae0b7c116826f047617542a4410d8932126c1a440ff80a6009c23482b70fd21192029c9070c6d009e16b8053004e0adc07f84690b6d03fe01382b7039503de3f287dd07ae1f8a075c117036a24b206ccc7504fa328a013c2d70dba009a068c31910520f543f64027804e186402982d70bca03441588ec504e6176c2e785d901b20a0c1f68413082e079412a85910a39036602982d701a209cc274870f01b2105439340d981a2009c2748db90e1e0b2c278810d01a3009c30c805305ae179406885690506036420784170c7e09bc2e785d90496092445082750ac903660688053004e0b5c2f282830cc203ac234829b085e164426b80d9063a3e32075c2d70dfa07d430b40d1804e014c16b80ff009a03443aa81ed053e013416b81e904760b2c0c98f8d01d609a2068c05301fe0a7c02680270ade062406880f705962e9c134c3a904d236dc667429f85ae1bf430b85cf082a09ba07fc4b107c90346029841501a215bc0c4818105960a7c45083a90d02333c26e8db701fe0fac134429b88d20a6a1f6c5e51e810de63ba8c96833f15b43f3402780a60b5c013827306f210540cf4379804e043427383a906f1009e01381cb88d2072a14dc2d7085e095406c818507da0a6a013c61700a60b5c0138185031a112c199829b8eaa0a6a013c2d700a6009c0f4844b89620d3a1d4c44b0a590cbe28783c9115107b60c28333053507a602684151491009e013810d033f139c0e5410d89d211a2013c1e9030e06040c4805305ae0434013807305360c3c12a846901ee3d641098f8b037212c447b410d846615d47af857d02a9009e0f48189004e0434483848d0e4e14b42cb85871d1d043602982d708d203dc2388f5903da067c175867702190956483848d065d03de23482550b921bf2013c053031207a41098c1901ee0954483848d0e4e14b42cb8027199e38fc7428e8f037e3e9a197c86309e209a629685bd09663a3212ac2d708d21bf41ce81f58b9e104c13741e983ea014c0f4823304a907a616b80530302061c039829b061e22a4197846903d211c430f862704d10cbe431850f07523b24183429b8b5a152a12ac07305ae13642cc85130a2e17fc3ae41f584ea119c0fa829b00a6187c0c381890af6238c0c08681115209543ae832f03721c9c47b432f867e11a218cc3d307b21fca14dc18103d2185414d429f882e0cbc389829e83eb119c02982d703ea187c313830704d3061c0c085e502aa024c26c8853115209a420c85dd0bee11a20fac467030e060402982d703d210bc0fa806d1152143c2a841f585ae10bc0c38181044201c414f84d911520c620f4c05305ae11a423885f706023b24465822117c207a40fa4467846638bc23344f189e2112e225881288cf11a414d442f8fc210721b0c63915690ce664e8361193509c613885050a0e39b2138ce230a0638b20f9c979193a140c652405385ae26340f9821f1e3a01a41588053046e029462141f3931a3cdc0f982d7043e1b7478e872d00d20ac421782b704e2079405280a708ce0ce438782cb034e2bec70889931a6a395c4a28696932738dc1af8e3486f30de4387477586d6388a14dc7270535158e009856288e30b5c15b830683e711c44c9898d1e6e17f416b842f0dba3c7403482b704e2014c11b80a508ce0ce457d81f3128a1d9c3ba49a385e607bc2b3499f991a0dac7044993843e263623289070395261615b863692ff04fc6cc49798a0a26b24b8c37d06ce32721b2c365193d25a664f836b1c6d) (q (ReplayFast.packedGroup 6 0x223c193803700f636641fe8d69022a3e3a0b0c0771c46058468c81bb014e029470c8dcb074638841db80351c56169c2ff86e70dca30043698f2113de0784211846d0ce10e8e4c181bb82c2346403b80970126325c0dd8dcb11a238641d1807c80bb108c4f740339c32376c02e883b00650e8e1d7807702c234641d98e25076e388418783a51b7a025c25b8431072705146cc41bb9a32325c12a83f10dce06ec71084c507b60dee09e83af07660a366de8207924238920f0cf7b00f6314410641bb876e3d6a0b0c0770142372c3128157886225fa07cc62500ed01f612a8e2b098e169c5f6407780fa388c04b8e29097e372c4658d19014a325c01480a91c3209540f08e2501f20ebc1eb83b702ae38841878f43074e01dc0dd88ae80ef0edc7108e1903fe07ec03b8ddb1c2e01340b083a3037216bc42a40f983c2389404b84bf1b96232c68c80a5192e02a470c80f903ee07fc0fd8ddb1c2e0a3476c8e2d0a9a168c3cb84a70e0e1ba207cc097097e372c4658d19014a325c0548e1904aa03e42c8866283c312fc6e580a91c32025c4658d19014a325c12a830d076607842a286630cbe300435d888909420e4a0f0c3b304aa07dc0ff81fb1bb6385c76c854d072a1b5435d8f2d0dc6016c11483dc80fb38a471184f71a32050c6e580a5015201f41bd8e2480fb029464b80290152386403e825502ae0f6c79f86e509963c8407c81f703f6081a0abc0a91c32029404b809317de0ebc1db85871e62388470b830f1e860e9c2a681570d163cb40a6805d029236640268dbd017211ca0abc1fb03c22f6c0ab8ddb114205240a68dbd017236622c8cf2d098d161e1d783b70d860c3c710407d9c5a01f470c80a909b10fc612a8f2d12090a5e2d08e2a80fb095404b8bef17e2089c36581430dce1b946e58f2d1e42053c0a480a500ba053470f8dbd192e0dec6cc80291c4a02e403e83af076e03b446b8e21052e0fc40b288a089ef13dc71445138b4e38aa02ecc97099601746ed44f7814213660a18dca89ab04646de44c78376016a23cc2550e7638aa1bdcc970052386412a83b30db63cfc0fb81fb0996385c0a4814f180a36f41628e1e85430dec715420d9ad20834712425586ba0de4711835f0e5a3882106c115023236f40598f7e840f0a3470b41f190c2366203ec07d00f607ec08a8c0f1c2d072e6de84791b3106a626a81a683270adc24686fc804b09d401280c50e9613620c5c57909f2060c03f80250bc236e465689650b5a064c16c818b035208cc2cb89c50b220a1c3cc419384ea00942d680df0af232b427c818303521e6c0c981c50a8614c441b41c59aca31bc0da8d72831718b41e182248207093c150407f8ba200942bc833112f613dc19b807f12c63cdc5c786910c8a169c10683690d9101fe311807f130e1b5a03fc61b0ba2172430c8645017a249c36483cf06d216a4289858700fd02f603081c50eba2e2429786b2804b02f424d82e10af2009438040bd80e602f2012c33105c2009408189e501661efa081c255093617842bc84ab02063c1411982fd05fe131c2e485d100fe1bf428981ca8207021c198818b0306095424d8579040e17840f88fc305e2040a12ac49b0bc20b8412a42dd89de1bcc16e440d9cee10346d3465b8e9e1f7a324c7c90f820f5c3e844838fea210c1eb882c874b120c1d24527882a1dca165c68f1829027604e82ca8a33003c51a42e98d6a1f54174451592e225a20e5c7030a4d067e0a9873e83333d6431b410f802218743a2810f03320bac030419980220084011871f03961b22087c0110e8a008c087820d0ba2172430c81a70cb601fc28a8a78821f00443a285c9021e1acc37e819e821f00443a2861d0046069c33c810f0f1a1de2087c0110e8a008c3c581a70cf217442e48f0305e60664324867f0d920ae428c85070466043c0ef89528f1b17442e48aa08f1700443a286448ef327e4477819d145d1d1630e8f3700ca025c17581e88e6f133c2fb875d0a31064e6dc819283b314ac114819d03b2151a38bca630c76297a100c17704011c4e1b586c48ddf267c1be836719151b7604b84d68d7b1af45c746c59246016235ec0730c620f3c2c9469d8d260ba434bc1c103ae3262349ccaf1c3e070c72e46778fa618ec3e4447381de11cc07646758bba059405f88a0831306243bb45e98bd219d40ea81c31c3519d665581bd1931087652282d9043900762b8801c8c5f02c425ec7370b0504de09d81370166235214ec29d0c5d0fbe4b584bd13910b7e24c8ba7023e1c6c1f782de83a307443db8ae28cc30edc75481cc8c2b0ec476745ff86be0f7209ac13502c907463db81d087f339541fc8da1084a367a2fdce0f1caa06c471e45e5902a18e440845c586fe0da465c40ff81fe1dda11ac5750b8201a411a82248b7f1c3420e43e78b820f9c03445b78aee2ec22dacc4f06d624ea02bc5e500ad16b61a089648b33125411642518b9a09422c8c291138a16141cf457d8966165c2c385bd1ced096e2f0825a81ef03dc1af893a89cf139c42b45558aaa0c0a012c183004a062c2e2421d924a08722b6c61b0926226a207c5710bc20bf430c861b081d07f60fe8e4684b7126c12d43d587aa24722b2cb0b0c76190459844d78ad2135a2aaca4f060114be29786368aa3324425a8df28a9718ec484452f8bf62aaa296c2451479) (ReplayFast.packedGroup 6 0xb45ac8c1f061e108c0018d6906ba0e0c22e8c971c560d44015818300b20064329864d01ca0a4c6cc8431020901462118073005a01f41ae83831c46325c71589050ca619341ad827101ca0f3c0288d9880fb01f406e8c9681cf000c6b4811d005101f603e8073005a039c1e7873e81cf388c21180031ad200c402c86530c9a0d6c1388e2a81cb00b40a680e1845638a206ec02d00d501f6711836700fa0de200bc6551e42000c6b4811b005a052471483cd11c2234400b40d5876e38841d780031ad236f408d802d07a619ec64b892903ee02c6001802d01de3a440aa800d10be125418940ab909a3ccc30a406381be0374024876280870a5c7164033844608e2017c3af07b500a601480a0802f385c2af8e188007010c71380330006130c1d48dca8007039471480631c4200bc5f78bf1002e000c6cc4017809602c4756860f10c203843a88601048a14b421984bc8007010c71380030852388a001c00301ca38a40318e21009600cc1ae802f005a2fbc5f88e230296051470f8dbd016604943368af9025a3dfc2a0846d0ec60bc471282190d320ecc68c4003805a372c001872112fd000e6e580e51c52018c710804b00660d7464b80ab0006035468c4003805a01b400b8295075e0efc71283db0dce1b9479686d300b23cf40018ddb072a082c45d8ed08157325c6e580e51c52018c710803306ba045405580298052241432a8f2100f623d409e83af0519039626c802d005e039c6cc8721016204640218e270972127c0318e2100962fbc5f8812f024a04c430788611a3236f4072875101c20914296828f07e60a6440b835105e211bc1de8e2481cf010c713842701ce12e424f81028233010c71384b9093e018c710804b005e3ab46cc8427020710e440440d5805e21b426a878280c7018c64b803d0231018e021831b006601541c5405f992e00b45f88f2d00bd010e0218062815704ac68c40639b9604fc6cc80b1183a028202fc90500be34640dc81b3043202aa021c03306ba00b40218e21070605543aa8c97022a04bc0928d191b7a00a448286551e4201ec47a83af1c4a0c3c79c867303c60e4a021c0431656325a021c02d02aa04540978042806700bc31e80328087268468c4033806600bc23540339c4e00bc2278c271c4e083c017ce23008600bc71383fd005a0d9c0dd842307d20b0c05882af098612e46e58e2900c60c243078435192e34643a6815503ca00a4188811501aa38841068e25049e040c01942c383760fa40178e2706ce010c21d85f90e1d0abe0178e2706ce010c3f141bb805e389c1b3804303761c5a0f2c9ef006a0edc26e4043805e0e2401782c3070900be1fe802d082a388402181e5075e00bc3978c96805f07c40174043855e0ebc02180d0855f105471081f107fa00b441f8c97005f00bc42686550d7e0c9c71141f186be388a021c4151c4200b41db8d19055e010c7af808c83cb118c0f284151c4200b41db8d19055e0a546e5812b825607c218ac607100d0c4e25984471c510c461b68885120902de06f80db016e106201dc03b02310a4e711888906b6389414982708613010c09780271da90b0e016867a851f325c014804b08462fc41888313061e180c7128e2306f2262476a410380960bdc081420d88462fbc5f886591c4a081e2868e22806701cc711804b17de2fc421b8583075a00cc1d788c083c702c429341e183ee1b6a0b0c4510c2e21020a9c9cb00f5053e08a8eb8823300b475a40f9876e137a05dc1491b7901de0a78e1e805b00b403b40a1828638a201bc3b3061e3892016c625084600b47108037192e2134329809f8c9a27bc71140379c4600b4710809f1a3200d41db842313de1b1c3698f21023100b601680370176389c2188d9902ae02846e540bb806e110401685cf0bb610ec01685cf0bb60a3c05d83b8814305146de8153058500de211802d0bb2173c2ed8255012e024c5f78bf11c3e00dc68c80a11b9602944688c97028e36f471189050ca619341ab8889061238941d28675075e00ca050c1411c3d01f64c18e26806f02840a08dca805b01f468c81611c4e00dc64b80a11b96130c0518e19005a144c4e6402d81f20784710807d1a3202846e58037192e01dc0498bef17e200ac0168d691bb604fc6cc8435086618ba0f0c1611c4e00dc64b807d1a3202846e584c301463864426865d0dd611e203ec1e30126025c0f08dcb11a2386401b807d192d078e049809700ee07846e588d11c3200dc64b802902c2389c12a83af07660edc7128e21118215340f18e2d0b46241432986d10b1a18ec4e641e3875e01dc1d98e25076e388418783a51b7a23042a684770126025c0f08dcb11a2386401b8c9704aa161c2ac8e1703f6081c0f185910d15081e5f78bf105720bc470f41e1806e325c01481611c4e01dc12a84c300b21974375813d1b7a0784710820d075e0ecc103420d84aa0f6a0f0c037192e0584713802904aa016432e86eb0caa3c842618077076e1d0c30a8f7b041900de711809f1a3202946e581611c4e01dc01b8e2106f607820f8c13d1b7907860528dcb013e34640b08e2700ee095446386e70dca30043698f211ef635a408c800306ae108c0ddc42903e1046604f8d19014a372c7bd8d6900f6078408a811908da0c546de4037814a372c04f8d1904aa0edc01a88c70dce1b9460086c11e42)))) (q (q (ReplayFast.packedGroup 6 0x552014c0171b9600b40aa842300322fbc5f880f311ae09442cc83128033005c6e5802d0032055408a85c1000a346200cce23001238940018d69192e00ac00c83791696222200ccc97003236647118423085638a41b580031ad200ac0048e251c460c3402c86530cba193435d86eb12ae31441ca83dd0b0211b43468e2c803336641d780091c4a005c6e583b30762346471080470b1605146de4017828600647138e29001238940018d69005a005c2618d1900da22ec7168029192e00ac055837d00b2273471086530cba168c02386870dd63864017808d182201140fb8e171bb6056c2a740298032389c0168e29002e346403688bb1c5a00a471180091c4a0c3471585a117b2300437389d280530d7479b40199c5204f409f81ca801300646e580090062055c0144031803202846e54019803200a60728d9911ae36f40a480dc8033006471080310ca621340148c968063108c00c809f1c4100a6014803b1a3100a6014803100ea325c21180191c42000c7118edd0d8a194c32688f28063000c0188d68803300240018d69003234640288031800a046c6de88d71b3205341608e2880330c3c0018d69005a01f41df80470116045401b8c970056013c1ae80590caa266c00c835107fa032c05680af1b32235c6de4019808e00b41df808b183e060c00c805d1e8a1254018405d809e0d7401b807d00be1ca47158047005a0efc04583cd079e38a40828e2d04e2145c04185a103a615342c44031805a0efc60f804701160c3c01883a6809f011c01683bf0116307c1878bf1069621140ae4037808e00b47588009806e38a400480ba808705f41544037805a08aa018c2e117de12ba004c073005a01ec0188d190012049c26c4009806e00c468c838d0012389c25c80031ad22d241df8e21129610044454037806234641c680091c4e12e40018d69022a2d241d783bf1c4210041b883db0dce1be4381845a806300c400b8dca8063000c6b480311b7a046c0024031871a00a400488491c5100a60a78004802f000c6b4811d000900267138e25000635a464b802b06fa12e402c89cd0ca6193400b80091c4219f471140179c4a0f3c02140099c4e12e464b837d000635a401580590cba1bac1ed83af1e8611b464b8e2706fa000c6b4802b00b2194c38284b9139a388c2128639095900160018d690172002400b80af1b7a01bc002804d0052325c0188e191c5606e41bf85a710b2215447e81f703f6293470b832d0ce6302a018c02906f200a464b8009000635a400b80af1b7a00c44cb83af0766389418783a51c52039c6e582f700ed00a60048005009a000c6b480b9006200b471580651d6e0d741c18dcb1c4e130c01485a10b4e38b470c86571c4a078411c4029801200b4002804d000635a40328e230706389c75b8dcb06ba00c406a803702a5001605c802d1bb600140fb81ff04723862002c0031ad200c403c8663180238ac00480290082005c0578dbd00de001401680651d6e0d746e58e2306b2050c13888bb1c5100a605c804f192e0de44944017800635a40188009002e389c1508029192e241432a899b0192096449481f70172013c026805d1c3207ec6058e1680bb00b411c404f83ee00b411c80948053002400b8e2700520a840018d690062388c02e83af00d6032c33586b9009e38a421284b908ad013e18783a51226097c6de813d009e372a035ce23002e389c0148073005a01ac212807b9c520f3439f406b8172005c0148009061e01741d783fd00d638ac1a1807b0b42169c7168e19079e0e9c15e8db880f7005c71382a107be1b9c37c860508b101ae1fe8e2707ae058202ec0171c4e00a415080031ad200c4016807b0cca1bac1ed84b901c100a600b8e270012000c6b48031005a38941d9807b0cc619a40658029192e01741ae806a80bb000c6b480311c4e38941d9807b0cca1bac1ed8443040d00a61be8996802f000c6b4803100ba325c00b8e2507661dd44cb401780ba325c00480031ad200c40288379132e24a41d781f70052372c00b8e29029a366446b80b0802f000c03a80511c461c4c03982c1002d03763918e28805300a4004405d9306002671081f11c421d0c33186691802000c6b4803101ba0ffc02e80c91c461d0c33186c11802197c1db80d3061627bc0e68329001217c40ba851f04822f0202ec0031ad202b40578d991b7a235c02e8e2281bb1d0c3318669006203e400280ca8173000c6b480310172389c06e8e2106e210043a180f90cc600140b34017802e36f206ec0b91c4e167c0018d69006201d4711836702a60ebc1d98e2500e60c3c06a8dcb01ba11dc1d2847f1b7a106c0778c97002e1c4a077c30f0d7a0d0a06ece270b3e00b471484b9139a19ec64b40d5800635a4018836702a60ecc71283af027a050c6de83a51c5102e6711859f000635a401880b91c42034e1db835f02a502e605c802d070601aa05cc59f000635a40188c97134238841bc8905132e19741d986eb1c4a01cc02880b91c520b046de813d002e372a05cc3df184605346e58d9901de02e406a4095992e376c70c84cb076901f603e83bf005a2d640018b9f005a011c1df830f06a201cc5ac8c1f01a6037408180950d2a220c60b8db8820738a45f78105029a23ec2398d9881bb00b41df830f16b201cc489851104bd01f603e8bb508be18da03ec047077e) (q (ReplayFast.packedGroup 6 0xbc11280a7010900c62bd856d00e60124016801b084612cc5d8803080771db400d8423088e2242018c76d0c2e0adc77f803100763bc2018cf2502f63bc43d785f7073e06742928030807717dc3b6801b08463bfc063817b035a074401d40c78036108c2238d62810f15ec16c807f891a3bc2039c049005a185c15b85df05b6126c25d807f00e627942b6808705fe04e47cc881c80e700b403f8eff0c2e006c2ef84bb0a760adc1528029021208fc5cd869f0d4e1bcc06383e301921e8c3cf87a50f52110c2fa80731d8d0326084808117361aa411f846101921ee441a40c78ff61e8406487fe809300b430b82b701be01fc2ef804902420f1c24d80f7054a006c3b680c50976031c337857301d209342218ac08243177c4db8087103a0bfc26940e98c2e0adc01680df093601fc2ef84bb018a1db400d82a5177603a444d80c681ef037c2e08b2b026d03a62ef8617056e01240a380de818f05dc0bd8203118a21fc4b5407f8036108c07b8739041d012606f8bf30e6a3e6403f89b6805b185c15b80c701d21464016832f00921a22016c617018e03a41358167092e1db400d82b71dfe177c1a7816f02f600a43e582d9015600b4090416f869e125c0bc86ee81d3125c7bc40c78bbe0b6c25d80c7023e1c6c47f83c51d41031e00d82db018e14ec0b3876d02de03a41a7802d8892208c016882681d305bc77f86170036108c16d80f3018e0adc0908191005203a46cb416f85b6031c30b81670eda006c15b8eff02d204840c8892f028d05a6124834e82cf1c3419a41478c2e006c2118eff117e365c09f8dc305ea04946fd81471b75056e3e887cb09fa1f32073c8251052039c3d141218d36174c3ab8f1b1e3904063868f4881ef0b6c12d873902cd031e12d85d312ed030e23381208037006c61e890d0c76242a00dc7b90035027e29281da8037006c07040718af20b642e580f304420af4038830509822d84061404b82023bc200dc111187a3bfc30b82a50f8a20342f982b7012a0674063801b013e1c5c025815b1e3a05f204fc2e30f8a06bc0b488150ace060a025c617054a0adc04a809f1dfe1f140638d0b0d4a1c64388880d0be6067400d87170a620c6c276880b00960e6c40a816f101d012e30b872d1dfe1f1438b82b71c7e012c631836d1ad9012e17185530096036c40a80b305ca169408440c7901a3bfc30b87c5033a027c3bf82b7012a1c5c06280c70fee03dc77f8717035a14520c1c2e5021103de3968f3700d2107405287cf01ed05f66b783711ad505e63968f1d0841027e3dc809f187a20320bac4f5032105160bd832504c21a94353871105b904ce1ec886a821f05ec0a2409f813e30f438b87270e5a0a6a04fc111013e1792086c5c10c120892076c097046e0a7204fc09f0222038640a863b1011027e61e809e819f2d1c30780ed09c604ca04fc09f0022019c3938716813f043430b850102ea1c5c087809f0932083c16d8eff096a1cb479b80cf01c23c74033821f05ea06b40078993026606745e98767128104360ba8717021e027c24c8627021a2ec4464816a821b05d438b810f013e04340b5409f85b6177c1418561034215240b583490d5e027a087c2db1dfe186430d8621021e0eac0d083150e9105d65dd857282cf18840d0875682c3089401f858e82bb0674153800282b70d9419c837706da38ca0abc63b1431054e31d8ae4829f2c5c31c8b12829b0b944a64149818e1dfa0a2c17712e5050e5eb87d6827b146c3b6412f980e07ac4f9406381662be40928062825b06743e1412b825604b46e481c91b9904b60db81b11b9d04ae6e08dbf037a371a093cf590f81046e198848a803708f4399400b8036002c0c74119863e0d3a084c7db0c761f5a082c1ab000502de05b84208207183412341018b961d0207cc54b0ff103be02c85ad0e9609d439a8c4681cf0a9c0ec40e58466268a069c18d030900e60498038806b00d406940e1896a0ab403440dd8c32186c08787c681ab1a4c34b8cbb037e38c2067c21f0469032e39b86d8817302e421e40c982fa077c5cd8d7f0d3e3ca40a382ba817721a445240b9866e013a058c6a50e220afc04040af815e220445540af8a4614a445640ab85b212ba050c0950142202440b87d7104a1d6c11d8828814319041328811103e20dc24286a907ed027e16d800705bd025602887bc8117184c132408390ce1bc203ec1b718a901ee68a8d1d036a316a03cc6331bed01de49788d9118605f4474407582f224744ca817713d100a6129802880e7190c272840280df0a94297882d0f2638bc37e8617004e0b5c27485ed035620942e785cb0882118c49c880904de1fe40dc80c507c6089c20286f10e220e4428e804902e6009c3c9875104ea1e8c34188230e8206143f680cd040a1e0a036c8b306820f24067406b8a5e19da032c63b0fa5017e3b1863f05a23b6c059806280bb1714139405b835a06e202cc6fd0c2e172c2fc844511661192028c63b0f65013e2b88108808f01341a6846313a100ee6b18d71036a31b201bc63b11cd00c60d68de4805f087c1f3402d8a7a2602015c6bd0ca100a63d287b502ee1e5200cc73d00b5005e1d086df0dc10026001889f059900164a88e5c800709540048e250052388c44486cf0cba00ac00b8dcb022a001468c8019000635a45fa8101192d00ae00b8dcb005a) (ReplayFast.packedGroup 6 0x392c72f8d2f038609f400c404785b209d471780170dfa17e42e4807900f6084c2e5823113be158c2ef82fd00fa011c41c407d8c7a253c208882b0af9011e16c86fd0462017c03c807b042617242ef82fd00fa3d642fc80f30b9638bc13a89df0026158c17b81ad00e21d542e78047098204a452740478bbe011c5cc885b02a9011e00b84630bbe0b64245895516ea0e7c13689b7030e0eac023845505a6049a03ec5df1d8209b40aa407b9c5e3d640d6827503661e6a03cc07100be1bf42e585c90bf23d6400b8e2f0bbe09d40fb80a50ec203cc0d684ab00d225ec1ae807d05ee3ae44db807f0ade165c004807904561ec415840798b2e000c03d8079036e247a03cc4d100f228a203fc2f700060fac259818708aa37dc7318e69036e069203ec0a51d6a12ac16c8301021a086c75c862716c2309203dc40d1cce34bc3588e6c80e317047ac8e2f035a01c40d98211037101c613a879a80bf38bc7ac8071035a017c37e85f901e6369413a807305ee0c62039c1b90f3501c600b805f0ec239947ac86fd0bf203cc6d28e2f03ee06b42558b2b0b82000c6fc8d83180634b40ac80ad1cd6291c18582e680bf3d6437e85f901e6369409f8dd08093328c664850919a500fe4378264807b39d42838e68807718a41e28959027602cc293402d82861eca012c5750466087200dc00700bd005e3dc8617007a170402a802d0eda0adc1528eff002e03b4397867b0c1201242fe8029010213c4292809f1c2238146b2819d0225005e01e802d004a1db400d84231dfe192424180170082012431281ad0076129401f8837100206745e4403f8a56257201dc8290a56209200bc617004a120c77f8649056e025401e802d0eda006c2118017009200ec01f4017814a189414f81ad002e20a4412819d0b0a3912024c67b0091010602085250a5620c2020c82f0a6e20da01dc041007620c41eb87ee8083257441b403f8f662094411803b8846294438a86a908d208ba016c02d020200ec016849905b63bfc77881a30b9e172c2fb848d023e1da401e85c10e5a19ec4ea8b2b0656024c1568959035a114c17582c502e100f61c4802e807700b424c82db00761c3420c84f500fd00ee01681010c2e0adc2458025005a068c08f8f39005a12642ef8617056e0644055848b004a01343dc8ef10b92156c2cb81a3023e031416d848d0426085c0ca815f02e63bfc00d842301e61db402a84ab0c12025c31283a7090e00ec0c383f91c8606f468d8e3b07661fc201dc76d0c2e0adc1528eff002e1ecc3e48685029d00b630b82b7005a00ec2e0821f007e0af4217858f0e5602dc0d1841a807700b401d803d0c2e0adc026848b004a0e241a6403d885e00ba01dc02d0c2e3bc42df85cd0b963b84135402d8c2e0adc01682670eda006c2118eff0076111c2df803d00e2193c02040719c1e380c647837707160d3a01ec519012a170439789d5007a3c745958097016e1ee421781a7053a189c31581610bf600a44ed80c6808302540bd80808077185c15b802d04ce1db400d8423054a3bfc18d804100e20be417980730f7200ec217833d00f6031420b80db016a02cc16485df012a111c084828917ae02c418b8283005202842b2407b80823bfc30b802500e201cc17f876d00760cf44c7801b056e00b413387b9085e025403d80eb01ea108c223831b010a1bfc043807d0d4a1c44773881909da206a043c01b1dfe170c3e44085812a1a8c384807d0f9613b43e6407d812a151c23487a50466159203dc7850f021e1c3c8877680771ee477f861700e6010415b802d04ce1db400d84231dfe00ec223834f02d211244128355033a38e2038c0711dfe01ce3dc81ac80e304f4020c617056e00b4133876d0036108c77f85c101e61cb4020867b0f7210bc07681a31d6e029c14f81ad00f60b3c7a882e300e60894313841b018a01c403e8017030e07241fc407d8eda185c15b87b302f62c2a038c76d1de2179c30b82b7005a099c00d8423054a3bfc03889db0f661f24449823d0d3e1aac13f84470ea62092039c02d0eda006c30b82b71dfe01ca03dc6171dfe06b4016876d00360adc175830505b201ce014807113b6031c3d940718bf6365c2158e08805b01c4248802c80e31c3430b82b700e2006c211822d005901c6240876903ce106a025c07b0096314c0e18d0c8097073c03e40498c121c92018c1b71199009630b82b7004a0252016cc0d0035009630b82b7004a00c4016804b032100b601887b9004a01cc024802d0b6e01c404382370109021e77f8617035a0bcc15b801b0eda00a421182a501e6021c6b08dfb1bc2365c13e87ae818f039c3e440718b6e1ee40128073009200b47d28eff0c2e0adc00d876d00520a940388087810e1ebc0ad408781ce27dc22186a50ff61e8423a87fc80e31db430b82b7010e05dc4eb8d7b03923632018c02500e60124016876d0036108c30b82b71dfe083c01880710f72031c6b0839f0cb60d5470440c782ee275c6bd81c7036231ac3238d6e810f35846f889d704520a42038c4b5005d00c610f802f8e4e0d3a012c049005a021c01780710ada3bc47608617056e046c00d8423041e15ec01880c70502009439385bd1b15031e0b5834e80e301242bd8087005e0e24018c2d90036108c30b82b71dfe1704255821f057a05840388ef0805f15ec16c80310b82))) (q (q (ReplayFast.packedGroup 6 0x3d40788cb48143036c06a83d4811b30fc31b407d819a01f2010c021116101ee18282d913ae08a40c18e5080db15440788e0a805f00bc07880f5190100be63f80ed1ba5006619d8333068e1d54396802f0816015c03d86350031015e07a86c880330cec396802f0baa03ac3aa806d0816021c20a849906820d1c16d85e31232217c27a80a1017e033c00c850b096e015a00cc0f9012e182c046851b0032233a075c56b0bc5032e2fb842d099e171c0d4861f034601ea00cc99901d6006202bc0cb00ad03a607480e7001622d458340fd81ce2c92058c0fd016203a447440fd91d6039c51040f981d21e6a07bc35f069d03d61b4834e81e30dac1a740ef86ea0d3a076c37f069d03ae1b7834e81d314c41a740e78a7a0d3a072c373069d03761aa834e81b7150c1a740d58a6a0d3a069c46d0755033e236897480bb122402e40cd892a0172065c49100b9032630d805c818f026436e40c585ae064a060c35f0cc102ce02c86ec803302cc00c8d1f03f2348a00cc01903f902f6354883c8173095c270807a816f06440e28029016b31840e18d52813701fc04d40b39bd2343c0fd8dee8163148c1a7408b93ee2e6c045409b81360652057c85d00b9015e243805c809b1a04026884b11c6015c0ca40ad8dee07540e48b8918c102ae057834e814f189c1f2401d803a14fa052c01d05d9028600e816c813f00741414093803a237a043c01d1139021600e8a32810700747a0407f803a059203ec01d0c5901ee00e85dc8087010c1f7407989260172022c059008901c62928e7480db0ccc1a3824e80cb0c8c1a7405d904218ec40b404f8516173c2f5401180223b5a022c19d008d00ae3fc8b830f650076381801c8043104c45b401d8bbe041a005c0210566032c005863107a2007408884b680433d6413a800b019618c41e8802b0b39007600e800a802b01643b6400b8ae20174217800b056e13a416b85eb0eaa063406981930b9a173c0108b990ce621b403d86bd091d002e02e81111eb203cc7ac857100ba032c0d68b8f04ea02e4022842f0bc2002c5b8840f0eda016400a80df009e0af439a80650d66000c2ae80ff01aa042c04240658ae2178451986bd0179013e5b48064802b0b6c3c78700801700545c782751eb2032c043800b0b2500562b88f5900ba044406581ad085e02e400b8441171e08dc2f0809909ae18c42bf804f0eca13fc2e5831b07061bf417f806507d61db414287f90b561bc438e80150fda205c4df882480cb09d42b88163171e017421787710eca172c37e80e505fe0a9400b84ff07060c6c7ac80cb035a110403282850ed9019604a87f908f62e0c091404f80ba02645c7823709ae3d6406581ad085e005c220827502e6013c18d806505e60bac003876d012a092c02c8399000604b4278406580ba04447ac80cb085e09d439a857101322e3c11b84d71db23c24315862102c606b400b82270bc2159c03283eb00e218343b680590222025400a8109088e080422a879e80cb15c404c805d171e08dc26b82751db2058c2b3804f063610bc0b980170882089c2aa82a500f2025400a824b021208041cc87a080bb0d3c2b884f91eb2005c5c7876d00ba0bbc17986fd1c5e06b42fc8065091901763b680590ae213e400b805d02061bf202ecf590eaa09d42b88027010613e400b8b8f046e178430682ff00fa01b423282cb09ae18c402e84b1071e0d140308a330ae60f0c06f807f168e030421f407f8b4a16d40c4407d84ea009c35e8651171e17842b88f5909f21db402c807d14660be413a82ff002e183411b8557035a019422f8ba1087e2d1c03f80cf09390196232894f0822111c032893c80fb1acc17980dc809307cc024406580ca01f2043c57116d220ca042c92d126e09dc035406d80da03ba041c0111e12200c19886fa80ff098c7e0848e80fb38e40e18cc680f710bc05c849c80f3110407c88db0732139a037c15315b50116022870a80cb0dbc1b18cc080bf0c940bd8059028a16e42dd84ef1f8a101a02cc059049a01647e9405b85ae24e4274405980d614bc152805900f20b5c0328e2f035601bc07684e90c1207d40ce805b1946149407e405b80f601ac0328079054a38bc037805b03ea067429782d7035613a4076860903720bdc0eb805e80f701ac03280790bda0a94717806f03ea067427480ed0c1214bc07882d7035631c40eb8d9c80b701e403284e9054a38bc07686090a5e17b407882d7035601ac174869d0382075c02d406580d60aac083405b84f231c202cc06b0556019429782a5020e025402c8e2f114617ac01382d704461d5403780d31272173c137805b018a0334113824b002e009c2f585cb1ec60c6c231844102e6060431d88050fea020c2044079812a019603c82a70a5e019203cc2a70a5e1f22039c4a309522842038c3fb0bc204d429c405f827e3732023c2d7056e0cfc082401983f607fc6f4401384ea0b6437e8e2f0b96017c00c830700260af44bd80410f35004e13a879b04ea38bc7ac86fd0b96017c00c82d9060e08c402381ad000606cc0e189df0426004c65b85a1106d011e0d680030a0a1e6c0d981c313be084c0098cb680333d64717827500f206b403980170dfa17242ef805f00f201ec10982fd0b9638bc13a823113be004c2b182f705b23d640d6800300e217e4079807d06ba011c2828cb71b4e) (ReplayFast.packedGroup 6 0x16cc20283e3109e21ec37b819b04fe0b9444b401190ea2194439887910fe21da006c6370012187430f86210192031400681111482006406f80110eb2192c333810901f62712008c6370032172437e86210c3e005c0068f59070617041e5801b0ebe0324311861900c20c1400880d280370bd476481e8803318dc310861f018a188c00480190b821adc75b8136803318dc00681110192290401b8758801b18dc311861d1eb2006425a8f6d1885002631b801708c6003439680190c6e005c231800905b21a6c13a80d0801318dc004800d002e118c01982b5004e1db431b84630c6e1cb40658191005202040738e0b01e23242004c63700360b6400b8463001a00cc396860d056a1044205801904ea1a6c043817f009a035c31b801700660ad4046801b05b2118c006872d00321a6c208817f0c1a013418b82750b2e102c043839d082a002417f8215005e1db402281c500960a1c01c811d099a008200dc01b0c6e005c2318027001a00cc2088b7102ea0b3c306840b0076089c179876d007a00a403680e9008100f619983471b7211f40f7403b8c6e005c2318027001a00cc2088b7102ea0ad40d68637002e118c006872d0279006e31b8033056a005c231800d0e5a183420580270eaa0064043801b027a1cd403f8196803718dc019801708c6006c11382ff05f21db401d800b01a100ee31b800d002e118c019872d005e0ad430680270032024c20580870012104404884150322238c4258029016e012c05c806d023a027c055401b8c6e005c2318009001a102c20a8033056a183401383410322006c39684110032021c01d8155005e1db4014851b016e012c11382f9023a01b41fa80aa807718dc01982b5002e1834006840b08c61cb40468019010e002420a80270682064400d83af0c4a00ec17f802f0eda0a1405b8151009500ee31b8033056a005c306800d0816118c3968019010e146c7d2879a80371cb47c480190146006c3b640338c6e005c0068463002a1cb431b801708c602fc01940398f56204441b80dd1d15003631b8f590012005c231808d00723c74033806901e612d47b6821f015e003c00680971f0224440d3803b083e175c45384fb053a1e6c095803d008b03e405080fc807b04fc366403b8c6e005c231803900ce002478e80af001a244410f8f6d096a3cdc0138627014e13fc2d8879b0052045c01d80db01ce22b201dce0501ee382a01cc637002e118c22540098c6e005c231849905b606840048039007603dc0778cc88077330c0788e7e807318dc00b846309320b6c0d08009007203b407a8cbc807318dc00b846301c9006e043851a801318dc24c82db00121d1c00b84630342006602b8644801318dc7ac8019019618dc00b84630072009c24c840b0c3e006c306809b00120b6c0d08f590106035a01cc637003200247ac861f09320b6c00b84150c2226441fa82d50072307c09d85af0b2a067a00cc637002e006c306840b0c3e3d6404380090076006401e800b09ea0e5c3cd403d8c6e00ec00c801700361834205861f1eb2021c004849905b6118c013809b072e1e6c1fa803c801318dc00d8017082a126416d8463004e0bfc004403d8c6e005c231884b11c6006c3068f590c3e102c24c82db004e027c16a8093017100ee31b801700361834205861f1eb2021c231849905b6068401382f305ea00ec3b6851b09ea013200cc637002e006c306840b0c3e3d64043808d08c6126416d81a101e60064043803c803318dc0468499034203cc30f800b04b615ac27985970032012406c8a190266289a01ec03d01ea31d40a58cba807b33246398c9d197209f40584033806632ca00dc637011a005c2318e2f09320b6c7ac80f3002a06840d6801b006702fc0768e6a803702fc0354009827600ec48b40058c6e0acc00a8637067e13c401386371cb618dc28081ad0012033c23180050036166c14f809905d6014c31f8609117618dc00186fd002600f42e68239037211c407581550262018c02e401b819e18dc231801b0b3a1bf42e585cf006618dc37e85cf0016118c16b805b09d2004c5cc809f070e0a2c1dd8afe803718dc37e85cf018e0bac009801a806718dc005859d053a221c0978ec4800b00cc00240098a0206b40044037806e13ac416403789520352019c045033200cc038804700b200da023c6370bda0cfc17182d7060606640818301015208ac0278045006601c40ab806f007a011a038c6370bda066417182d706060c0405481030456013c022806f067e23b45148a2500b201c2037c0730642287a022c6370bda0b8c16b8303060202a4081822b009e0664079833f035a1154075804500dd013e31b80e30c6e013c06682d705c60c0c5cc81250ede0172027c63705ae009c00b84630066013c31b84e90c6e0b8c16b83010192084c3a38079020a18dc17182d70602009c00b82bd0066118c151410385c60b5c18083030206293a082c0e31731040e31b803305c60b5c1818061060202a40138103047215cc2f585cf09d2016c1c38aff1731040e31b82e300c2038c31b82e305ae0c041818ec51732084c0988746806718dc17182d706020c0c0548027001600ca080ce2f0c6d03ae075850f121503ae25084a9122901ae6598c9d18e609ec03540d589462022067c6170c6d00b62028c35005901f616d807c80df01bc2548520817f)) (q (ReplayFast.packedGroup 6 0x1d40c88d5f120200d2007c63b00122012006c31b000e000c00a800f003618dc001800d009a3e940058019056a2374003801f000a002406f876d00460c140128027007a023c6ad809d0065003631b80190006001c00683e100120a9400b8441000a0044015802c803318dc0018007001a176c15a88dd0ace006c0114011800e00e400c801100060a9401c887f0211004631b8003000e004c00f800d0bb60f8415a88dd022200dc1528039002e110401084050dea1aa40118bd7058e28ec00580108047000c0028009000e037c3b68b8900460fb40568c66804318dc0098111000e052401c40118c6e004c08880070006005c15280390882004401084051f4a1bd405e8046801b18dc00b8003001a0ad43068082804318dc00981110bc9003e31b8003056a2374003801f00121db401b8017001a1834152800505e61d7404181ad07c2176c39882c7008a0084148824d001e013c02540218c6e00240038003056a0a9401c801708820014119803101161a9c3798021080900c63b6803902f605dc3d24029800e000c1528039000a00244e28075007d005631b80090006001400380df0eda0054014804d001608cc00d80b68053010c31b8009000a001c06f876d0072002c11980b7004300ac00cc63b1ee100560048003000a001c06f876d00361bda009c019002609d40264013803209d431b801905b2001c01b8017000600341528039088200140048291005205fc0098015070201e2009c637000600a400b80190af213e401080050012001c01b829101be1db415a82a50072110400981ad006205cc1cc8119140e2a9407c877a805318dc010803700060a9401c8017088200a401d823d125604640328a9e807718dc0028009000e00dc00182910eda0ad40248038805318dc01c80050012001c01b80030522006400b800d056a0a94220889b00f209743e84021800e00dc3c440198c6e001c01b80210016006402687890c6e1db401b8003056a0a9401c8017088224ac1cc823d02ee251a00cc637006e00840058009100218dc00b8441000a0024003803700060084005829100720a9401482650d4e1bcc77c81190c6e00dc00587f3000e15dc00c40298c6e0c6c010800b0eda00dc01c800902e605dc4b2896d02322582010c00500520084072802f800a0644004800701be01446b240218c6e001400181910012001c06f82b5002e0a9401c801d0076260c4e080211aca1ebc79280c313ad008631b8003000a002400380df0eda0ad401081a7005d00ee0028009000e037c3b68d5d0042381200ec637000e000c15a82a50072005c220800500ee00f44998846800f18dc003800d0ae600dc3b58637000e00342b9824c800f00241e086370086002c01d8017001a110400386a50d4e1c443798041003a03347c183250101010631b876d0072005c22080050052020402f83251485001e31b8043001600ec3b68003001a0ad41528039000a014c01480811736042400380bb0ad201f402085250f4e151c3e6405384ea010e01b84da803301e400c403d807200140048042803318dc00b8003001a006201bc641041100663a3831d00310056002843d0315004e31b8003056a155a001c6371eb2040401b8009000a000c1cf876d00721ebc009815c8007000c3b64013820206b2001c637002601141f18015020200dc01c80170882101437a86a91eb206b400180ff117a19da009c637002a004c31b803d001207b455b890300a6001400a803701be00e44b381771ab20644005836080a70014004803700a100f631b8037007200f408881490c6e00f408885e50c6e00f4088876d000a005401b800901be00e400580130322043c6ac40518a0600aa027c6370f36016401c8871007e05ec7ac8a22809b0024560404b8c6e00e400b8441000a002443e88ad111a225411f811100ca0a440914049940e017c5114047946228e402f88f0806f011c31c803706a6011e01b8268808318dc01c80170882022201ec637001218f201bc637001218f431b8e2f022200dc01d80e10082011401e84f0808b00241e040418c6e002c040403d8c6e005c22084c90a6614943b6403b8fea18ec3f64037806e18da01cc005012900de0068572800b18dc15b8004806724fc0a6896e804701541f680ad039e355a00fc6290c560062007c637056a045400480df0062237417982f9034e003c00f8023089a00cc01b81cf1b1235dc08482b90216351201bc1150012037c6ad8d5502120ae40858d368067045400480df18d2319408482b902163172018c1c5005f00c405a40278c6e0ad417f875d0ded006e31b8009056e00ac31b82b70012140a00cc637056e00347ac8009014a02145b8839d0e8e0bec00c876d00361ebc0848021004e0a4403d89c4804f18dc00589c5032200a41728dfc804318dc06d80e70522002c792401b8c6e00340428f59056e002406f839d00361db200cc1090c6e00647ac8755056e002406f876d0dee008401383ed03aa072463040279f16064439a815f11f23c4a010c6f711ba35f46338d791aea073c15c8d571a761cd4085401b8dee06a40c880291bd9006631b82b700120a947ac87af02121db44eb8243138a17bc17285e9033609fc35686a101660142008c63700120adc1528f5900222674004877d0c6e0a9468586a70de61a7c355823d056e002406f80170882) (ReplayFast.packedGroup 3 0xc6e005c00484410072000c15280010086001400383990781001e003824a800b18dc000800b04ea0072000c005001e0002002c6370002004402182330016000c00682bd05e60bfc0098111000a002400380df0eda00e400a8021021e356c0a08d46800318dc00880430466002c001800d056a077415e85c1000a002400380df007200ac10180011aa6357c01785070181005631b8011008608cc005863b0051004600a863b0021005600685c1000a002400380df005609340008fa5076e1fb2008c637001a17040028009000e037c01b89c504d200040058fa504ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25050 : (runProg 6 (evenMask 217) (s25050,get4 s25050 0) p25050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h15 h40 h64 h76 h84 h87 h96 h99 h104 h112 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s25050 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4865 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5447 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2151,Z6456,Z2151,Z2151⟩,⟨(R u121 Z3060 121),Z7540,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z288,Z4997,Z288,Z288⟩,⟨Z1364,(R Z5704 u127 127),Z1364,Z1364⟩,⟨Z2334,(R Z6791 u116 116),Z2334,Z2334⟩,⟨Z3506,(R Z7813 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z624 u5 5),(R (R Z5147 u84 84) u127 127),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5834 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2613,Z6932,Z2613,Z2613⟩,Z3738⟩,⟨⟨Z895,Z5288,Z895,Z895⟩,⟨Z1838,Z6080,Z1838,Z1838⟩,⟨Z2826,Z7134,Z2826,Z2826⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,Z5494,Z1126,Z1126⟩,⟨Z2188,Z6560,Z2188,Z2188⟩,⟨(R u126 Z3198 126),Z7589,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5037 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,Z5741,Z1392,Z1392⟩,⟨Z2402,Z6815,Z2402,Z2402⟩,Z3564⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5184 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1724,(R (R Z5851 u112 112) u127 127),Z1724,Z1724⟩,⟨Z2668,Z6978,Z2668,Z2668⟩,Z3806⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5310,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1911,Z6192,Z1911,Z1911⟩,⟨(R u40 Z2884 40),Z7245,(R u40 Z2884 40),(R u40 Z2884 40)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4901 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1244 57),(R Z5565 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7630 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5057 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R Z5771 u112 112),Z1475,Z1475⟩,⟨(R u64 (R u40 Z2471 40) 64),Z6860,(R u64 (R u40 Z2471 40) 64),(R u64 (R u40 Z2471 40) 64)⟩,Z3635⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5213,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1755,(R Z5870 u127 127),Z1755,Z1755⟩,⟨Z2684,(R Z7061 u99 99),Z2684,Z2684⟩,Z3866⟩,⟨⟨Z979,Z5369,Z979,Z979⟩,⟨Z1959,(R Z6288 u116 116),Z1959,Z1959⟩,⟨(R u121 Z2950 121),Z7400,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4802 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4932,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1312 u58 58),Z5678,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2276,Z6734,Z2276,Z2276⟩,⟨Z3373,Z7742,Z3373,Z3373⟩⟩,⟨⟨(R Z490 u76 76),(R Z5085 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1546 126),(R (R Z5801 u112 112) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2556,Z6890,Z2556,Z2556⟩,Z3679⟩,⟨⟨(R u65 Z843 65),Z5265,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z6004 u99 99),Z1820,Z1820⟩,⟨Z2766,Z7091,Z2766,Z2766⟩,Z4392⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5402 u112 112) u127 127),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2083,Z6364,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7497,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4840 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4869 u12 12) u76 76) u112 112),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1105,Z5462,Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z6484,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3091,(R Z7548 u99 99),Z3091,Z3091⟩⟩,⟨⟨Z294,(R Z5011 u127 127),Z294,Z294⟩,⟨Z1375,(R Z5710 u112 112),Z1375,Z1375⟩,⟨Z2344,Z6796,Z2344,Z2344⟩,⟨Z3519,(R Z7831 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z644,(R (R Z5156 u84 84) u127 127),Z644,Z644⟩,⟨Z1659,(R Z5839 u112 112),Z1659,Z1659⟩,⟨Z2632,(R Z6939 u99 99),Z2632,Z2632⟩,Z3763⟩,⟨⟨Z908,(R Z5292 u112 112),Z908,Z908⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6108,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R Z2846 u39 39),(R Z7143 u116 116),(R Z2846 u39 39),(R Z2846 u39 39)⟩,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1195,(R Z5502 u127 127),Z1195,Z1195⟩,⟨Z2198,(R Z6576 u99 99),Z2198,Z2198⟩,⟨(R u126 Z3208 126),Z7594,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5041 u112 112) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1398,(R Z5746 u127 127),Z1398,Z1398⟩,⟨Z2413,Z6829,Z2413,Z2413⟩,Z3570⟩,⟨⟨Z682,(R (R Z5189 u84 84) u127 127),Z682,Z682⟩,⟨Z1735,(R Z5856 u127 127),Z1735,Z1735⟩,⟨Z2672,Z6995,Z2672,Z2672⟩,Z3821⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5320 u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1921,Z6224,Z1921,Z1921⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7262,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4905 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1270 121),Z5578,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,Z6708,Z2247,Z2247⟩,⟨Z3321,Z7639,Z3321,Z3321⟩⟩,⟨⟨(R Z461 u12 12),(R Z5064 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1496,(R Z5782 u127 127),Z1496,Z1496⟩,⟨(R u57 Z2509 57),(R (R Z6867 u99 99) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5220,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1759,Z5960,Z1759,Z1759⟩,⟨Z2689,Z7069,Z2689,Z2689⟩,Z3886⟩,⟨⟨Z983,Z5376,Z983,Z983⟩,⟨Z1975,Z6304,Z1975,Z1975⟩,⟨(R u121 Z2954 121),Z7412,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4806 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4945 u112 112),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1322,(R Z5687 u112 112),Z1322,Z1322⟩,⟨(R (R Z2293 u76 76) u112 112),Z6739,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3415,(R Z7751 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z512 15),(R Z5096 u84 84),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1580 96),(R Z5816 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6894 u99 99),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3694⟩,⟨⟨(R u65 Z851 65),(R Z5270 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1824 40),(R Z6024 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u126 Z2800 126),Z7097,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4666 u112 112)⟩,⟨⟨Z1058,(R Z5407 u127 127),Z1058,Z1058⟩,⟨(R u121 Z2112 121),Z6400,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),(R Z7505 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4848 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4873 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5474 u112 112),Z1114,Z1114⟩,⟨Z2173,(R Z6508 u99 99),Z2173,Z2173⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7562 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z298,(R Z5020 u127 127),Z298,Z298⟩,⟨Z1381,(R Z5725 u112 112),Z1381,Z1381⟩,⟨(R u126 Z2380 126),(R Z6804 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,(R Z7852 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z650,(R (R Z5174 u84 84) u112 112),Z650,Z650⟩,⟨(R u65 Z1694 65),(R Z5843 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z6955,Z2657,Z2657⟩,Z3780⟩,⟨⟨(R Z912 u84 84),(R (R Z5297 u112 112) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1888,Z6136,Z1888,Z1888⟩,⟨Z2852,Z7202,Z2852,Z2852⟩,(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4891 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1222 96),Z5533,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2222,(R Z6596 u116 116),Z2222,Z2222⟩,⟨(R u64 Z3220 64),(R Z7603 u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z415 65),Z5047,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1421 96),(R Z5752 u127 127),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6840,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3585⟩,⟨⟨Z691,Z5194,Z691,Z691⟩,⟨Z1744,(R Z5861 u127 127),Z1744,Z1744⟩,⟨Z2676,Z7013,Z2676,Z2676⟩,Z3833⟩,⟨⟨Z971,Z5353,Z971,Z971⟩,⟨(R u40 Z1925 40),Z6244,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7294,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4914 u84 84) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5585 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6716,Z2254,Z2254⟩,⟨Z3341,(R Z7703 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z476,(R Z5069 u84 84),Z476,Z476⟩,⟨(R u126 Z1533 126),(R Z5789 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2538 121),(R Z6881 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3661⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),(R Z5251 u112 112),(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1763,Z5972,Z1763,Z1763⟩,⟨(R (R Z2740 u54 54) u61 61),Z7078,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z4024 u12 12) u76 76) u112 112)⟩,⟨⟨Z987,(R Z5390 u112 112),Z987,Z987⟩,⟨(R u71 Z2023 71),Z6328,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z7451 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4810 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4951 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1339,Z5693,Z1339,Z1339⟩,⟨(R (R Z2316 u46 46) u61 61),Z6751,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,(R Z7757 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z543 u76 76),(R Z5106 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u96 Z1635 96),(R Z5820 u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6899 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3712⟩,⟨⟨Z859,(R Z5278 u112 112),Z859,Z859⟩,⟨(R u40 Z1829 40),Z6036,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u126 Z2809 126),Z7104,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4730 u127 127)⟩,⟨⟨(R Z1073 u87 87),(R Z5414 u127 127),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 Z2121 121),Z6412,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z7518,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4877 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R Z5489 u112 112),Z1121,Z1121⟩,⟨Z2183,Z6532,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7578,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z5031,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,(R Z5735 u112 112),Z1388,Z1388⟩,⟨(R u126 Z2393 126),Z6809,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3547⟩,⟨⟨Z654,(R Z5180 u84 84),Z654,Z654⟩,⟨(R Z1706 u99 99),(R Z5847 u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6961,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3789⟩,⟨⟨(R Z916 u84 84),(R Z5306 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6176,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R (R Z2875 u87 87) u127 127),Z7217,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R (R (R Z4765 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5553,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2237 u99 99),(R Z6644 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7615 u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5053 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z5761 u112 112),Z1461,Z1461⟩,⟨(R u40 Z2459 40),(R Z6849 u99 99),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3613⟩,⟨⟨Z703,Z5202,Z703,Z703⟩,⟨Z1751,Z5866,Z1751,Z1751⟩,⟨Z2680,Z7055,Z2680,Z2680⟩,Z3841⟩,⟨⟨Z975,Z5363,Z975,Z975⟩,⟨(R (R Z1949 u46 46) u54 54),Z6260,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),Z7303,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4795 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4921,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1288,(R Z5665 u112 112),Z1288,Z1288⟩,⟨(R Z2267 u12 12),Z6720,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,(R Z7734 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z486,(R Z5073 u84 84),Z486,Z486⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5796 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩,⟨⟨(R u1 Z814 1),Z5256,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5988,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2748,Z7085,Z2748,Z2748⟩,(R Z4124 u84 84)⟩,⟨⟨Z992,(R Z5398 u112 112),Z992,Z992⟩,⟨(R u40 Z2047 40),Z6352,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u121 Z2962 121),Z7490,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4822 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4959 u112 112),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1347,Z5698,Z1347,Z1347⟩,⟨Z2325,(R Z6772 u99 99),Z2325,Z2325⟩,⟨Z3498,(R Z7768 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z603 15),(R Z5132 u84 84),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u96 Z1643 96),Z5828,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2608 u116 116),Z6922,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3727⟩,⟨⟨Z877,Z5283,Z877,Z877⟩,⟨Z1834,Z6048,Z1834,Z1834⟩,⟨(R u126 Z2816 126),Z7119,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z1077,Z5419,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),(R Z7529 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4861 u12 12) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4866 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5453 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6460,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3071,Z7543,Z3071,Z3071⟩⟩,⟨⟨Z289,(R Z5001 u127 127),Z289,Z289⟩,⟨Z1369,Z5705,Z1369,Z1369⟩,⟨Z2336,Z6793,Z2336,Z2336⟩,⟨Z3509,(R Z7815 u116 116),Z3509,Z3509⟩⟩,⟨⟨Z631,(R Z5148 u84 84),Z631,Z631⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5836 u127 127),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2619,Z6933,Z2619,Z2619⟩,Z3739⟩,⟨⟨Z897,Z5289,Z897,Z897⟩,⟨Z1859,Z6090,Z1859,Z1859⟩,⟨Z2827,(R Z7135 u116 116),Z2827,Z2827⟩,(R (R (R Z4744 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,Z5496,Z1127,Z1127⟩,⟨Z2189,(R Z6564 u116 116),Z2189,Z2189⟩,⟨(R u126 Z3199 126),(R Z7590 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5038 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z5742 u127 127),Z1393,Z1393⟩,⟨Z2404,(R Z6816 u116 116),Z2404,Z2404⟩,Z3566⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5185 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5852 u112 112) u127 127),Z1726,Z1726⟩,⟨Z2669,(R Z6985 u99 99),Z2669,Z2669⟩,Z3808⟩,⟨⟨(R Z941 u3 3),(R Z5312 u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1914,Z6196,Z1914,Z1914⟩,⟨(R u40 Z2888 40),Z7254,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R (R (R Z4777 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1248 57),(R Z5569 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z6700,Z2243,Z2243⟩,⟨Z3317,Z7631,Z3317,Z3317⟩⟩,⟨⟨Z436,(R Z5058 u84 84),Z436,Z436⟩,⟨Z1485,(R Z5772 u112 112),Z1485,Z1485⟩,⟨(R u40 Z2472 40),(R Z6861 u116 116),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3641⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5215 u112 112),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨Z1756,(R Z5871 u127 127),Z1756,Z1756⟩,⟨Z2685,Z7064,Z2685,Z2685⟩,Z3868⟩,⟨⟨Z980,Z5371,Z980,Z980⟩,⟨Z1968,Z6292,Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z7407,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4936 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5679 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2282,Z6735,Z2282,Z2282⟩,⟨Z3375,Z7745,Z3375,Z3375⟩⟩,⟨⟨Z491,(R Z5086 u84 84),Z491,Z491⟩,⟨Z1553,(R Z5806 u127 127),Z1553,Z1553⟩,⟨Z2560,Z6891,Z2560,Z2560⟩,Z3689⟩,⟨⟨(R u65 Z845 65),Z5266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨Z2767,Z7092,Z2767,Z2767⟩,Z4524⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5403,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u57 Z2086 57),Z6368,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7498,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4842 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4870 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,(R Z5463 u127 127),Z1108,Z1108⟩,⟨Z2164,Z6492,Z2164,Z2164⟩,⟨(R Z3095 u58 58),(R (R Z7550 u99 99) u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z295,(R Z5014 u112 112),Z295,Z295⟩,⟨Z1376,(R Z5716 u127 127),Z1376,Z1376⟩,⟨Z2345,(R Z6799 u99 99),Z2345,Z2345⟩,⟨Z3521,(R (R Z7832 u99 99) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z5158 u84 84) u112 112),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1663 1),(R Z5840 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6942,Z2634,Z2634⟩,Z3775⟩,⟨⟨Z909,(R Z5293 u112 112),Z909,Z909⟩,⟨(R (R Z1870 u104 104) u116 116),Z6110,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2848 u23 23) u39 39),Z7167,(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1203 u8 8) u23 23) u32 32),(R Z5505 u127 127),(R (R (R Z1203 u8 8) u23 23) u32 32),(R (R (R Z1203 u8 8) u23 23) u32 32)⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,⟨(R u126 Z3209 126),(R Z7595 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨Z1403,Z5748,Z1403,Z1403⟩,⟨(R u15 Z2417 15),Z6830,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3572⟩,⟨⟨Z683,(R Z5190 u84 84),Z683,Z683⟩,⟨Z1740,Z5858,Z1740,Z1740⟩,⟨Z2673,Z6998,Z2673,Z2673⟩,Z3823⟩,⟨⟨(R Z967 u84 84),Z5321,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,Z6232,Z1922,Z1922⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7263 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4907 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1271 121),(R Z5580 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z6712 u116 116),Z2248,Z2248⟩,⟨Z3322,Z7651,Z3322,Z3322⟩⟩,⟨⟨(R Z462 u12 12),(R Z5065 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1497,(R Z5785 u127 127),Z1497,Z1497⟩,⟨(R u57 Z2512 57),(R Z6868 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5221 u127 127),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨Z1760,Z5964,Z1760,Z1760⟩,⟨Z2690,Z7072,Z2690,Z2690⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨Z984,Z5377,Z984,Z984⟩,⟨(R Z1976 u104 104),Z6312,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2955 121),Z7413,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4807 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4946,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1328,(R Z5690 u112 112),Z1328,Z1328⟩,⟨(R (R Z2294 u76 76) u112 112),Z6744,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3420,(R (R Z7752 u99 99) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5097 u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5817 u112 112),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6895,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1825 40),Z6028,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u126 Z2803 126),Z7099,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4668 u112 112)⟩,⟨⟨Z1067,Z5408,Z1067,Z1067⟩,⟨(R u121 Z2115 121),Z6404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3029 57),Z7508,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4850 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4874 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1115,(R Z5480 u127 127),Z1115,Z1115⟩,⟨Z2175,Z6512,Z2175,Z2175⟩,⟨(R Z3120 u128 128),(R Z7564 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5022 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,(R Z5732 u112 112),Z1384,Z1384⟩,⟨(R u126 Z2382 126),Z6805,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3534⟩,⟨⟨(R Z651 u79 79),(R (R Z5176 u84 84) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1695 65),(R Z5844 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6956,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3782⟩,⟨⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6158,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z2854,Z7205,Z2854,Z2854⟩,(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1223 96),Z5537,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2228,Z6600,Z2228,Z2228⟩,⟨Z3231,(R Z7605 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),Z5048,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1424,(R Z5754 u112 112),Z1424,Z1424⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R Z6841 u99 99),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3589⟩,⟨⟨Z699,Z5197,Z699,Z699⟩,⟨Z1746,(R Z5862 u127 127),Z1746,Z1746⟩,⟨Z2677,Z7015,Z2677,Z2677⟩,Z3837⟩,⟨⟨Z972,(R Z5356 u112 112),Z972,Z972⟩,⟨(R u40 Z1928 40),Z6248,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2940 57),Z7297,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4792 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5656 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6717,Z2256,Z2256⟩,⟨Z3351,(R Z7715 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z483,(R Z5070 u84 84),Z483,Z483⟩,⟨(R u126 Z1535 126),Z5790,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2541 121),(R Z6883 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3663⟩,⟨⟨(R u96 Z798 96),Z5253,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1764,Z5976,Z1764,Z1764⟩,⟨(R (R Z2743 u54 54) u61 61),Z7082,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩,⟨⟨Z988,Z5392,Z988,Z988⟩,⟨(R u40 Z2041 40),Z6340,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2959 121),(R (R Z7472 u99 99) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4952,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1340,Z5695,Z1340,Z1340⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6757 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,(R Z7764 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5110 u84 84),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u96 Z1637 96),(R Z5821 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2592,Z6900,Z2592,Z2592⟩,Z3713⟩,⟨⟨Z864,Z5279,Z864,Z864⟩,⟨(R u40 Z1830 40),Z6040,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u126 Z2812 126),(R Z7105 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4732 u127 127)⟩,⟨⟨Z1074,Z5415,Z1074,Z1074⟩,⟨(R u121 Z2123 121),Z6416,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),(R Z7520 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4878 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,(R Z5490 u112 112),Z1123,Z1123⟩,⟨Z2185,Z6536,Z2185,Z2185⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7579,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z5032,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R Z5736 u112 112),Z1389,Z1389⟩,⟨(R u126 Z2394 126),Z6810,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3550⟩,⟨⟨Z657,(R Z5181 u84 84),Z657,Z657⟩,⟨Z1712,(R Z5848 u112 112),Z1712,Z1712⟩,⟨(R (R Z2664 u99 99) u116 116),Z6968,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3799⟩,⟨⟨Z917,Z5307,Z917,Z917⟩,⟨Z1899,Z6180,Z1899,Z1899⟩,⟨(R (R Z2876 u87 87) u127 127),Z7224,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4898 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1235,Z5556,Z1235,Z1235⟩,⟨(R Z2239 u99 99),(R (R Z6648 u99 99) u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7620,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5768 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u64 Z2460 64),(R Z6854 u116 116),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3620⟩,⟨⟨Z704,Z5206,Z704,Z704⟩,⟨Z1752,(R Z5867 u127 127),Z1752,Z1752⟩,⟨Z2681,Z7057,Z2681,Z2681⟩,Z3854⟩,⟨⟨Z976,(R Z5366 u112 112),Z976,Z976⟩,⟨Z1955,(R Z6268 u99 99),Z1955,Z1955⟩,⟨(R u57 Z2947 57),Z7316,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4926,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1302,(R Z5671 u127 127),Z1302,Z1302⟩,⟨(R Z2268 u12 12),(R Z6729 u116 116),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3357,Z7738,Z3357,Z3357⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5081 u84 84) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),(R Z5797 u112 112),(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3674⟩,⟨⟨(R u1 Z817 1),(R Z5257 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1790 u3 3) u39 39),Z5992,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2757,Z7086,Z2757,Z2757⟩,Z4236⟩,⟨⟨Z994,(R Z5399 u112 112),Z994,Z994⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6356,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u121 Z2963 121),Z7491,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4825 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4970,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1349,Z5699,Z1349,Z1349⟩,⟨Z2326,Z6779,Z2326,Z2326⟩,⟨Z3500,(R (R Z7780 u99 99) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z609,(R Z5133 u84 84),Z609,Z609⟩,⟨(R u96 Z1644 96),Z5829,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2610 u116 116),Z6924,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3732⟩,⟨⟨Z879,(R Z5284 u127 127),Z879,Z879⟩,⟨(R u40 Z1835 40),Z6056,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u126 Z2818 126),Z7124,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1079,Z5421,Z1079,Z1079⟩,⟨Z2131,(R Z6444 u116 116),Z2131,Z2131⟩,⟨(R u121 Z3048 121),Z7535,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4862 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5457 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6468 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3088 64),(R Z7544 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z292,(R Z5005 u112 112),Z292,Z292⟩,⟨Z1372,(R Z5706 u127 127),Z1372,Z1372⟩,⟨Z2339,Z6794,Z2339,Z2339⟩,⟨Z3512,(R (R Z7828 u99 99) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z632,(R (R Z5150 u84 84) u112 112),Z632,Z632⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5837 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2620,Z6936,Z2620,Z2620⟩,Z3750⟩,⟨⟨Z899,Z5290,Z899,Z899⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6100,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2830,Z7136,Z2830,Z2830⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z5498 u127 127),Z1128,Z1128⟩,⟨Z2194,Z6568,Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z7591,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5039 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1394,Z5744,Z1394,Z1394⟩,⟨Z2407,Z6817,Z2407,Z2407⟩,Z3568⟩,⟨⟨Z679,(R (R Z5186 u84 84) u127 127),Z679,Z679⟩,⟨Z1729,Z5854,Z1729,Z1729⟩,⟨Z2670,Z6988,Z2670,Z2670⟩,Z3809⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z5313,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1919,Z6200,Z1919,Z1919⟩,⟨(R u64 (R u40 Z2895 40) 64),(R Z7255 u116 116),(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 Z1265 121),(R (R Z5571 u112 112) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2244,(R Z6702 u116 116),Z2244,Z2244⟩,⟨Z3318,(R Z7632 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z5059 u84 84),Z440,Z440⟩,⟨Z1487,(R (R Z5773 u112 112) u127 127),Z1487,Z1487⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z6865 u99 99),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3642⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5216,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1757,(R Z5872 u127 127),Z1757,Z1757⟩,⟨Z2686,(R Z7066 u116 116),Z2686,Z2686⟩,Z3875⟩,⟨⟨Z981,(R Z5372 u127 127),Z981,Z981⟩,⟨Z1969,Z6294,Z1969,Z1969⟩,⟨(R u121 Z2952 121),Z7408,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4804 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4937,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5680 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6736,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3380,(R Z7746 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5087 u84 84) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1566,(R Z5810 u127 127),Z1566,Z1566⟩,⟨Z2563,Z6892,Z2563,Z2563⟩,Z3690⟩,⟨⟨(R u65 Z847 65),(R Z5267 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,Z6016,Z1822,Z1822⟩,⟨Z2770,(R Z7093 u116 116),Z2770,Z2770⟩,(R Z4586 u127 127)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5405,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u57 Z2089 57),Z6390,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7499 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4846 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4871 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1109,(R Z5466 u112 112),Z1109,Z1109⟩,⟨Z2166,Z6496,Z2166,Z2166⟩,⟨Z3107,Z7554,Z3107,Z3107⟩⟩,⟨⟨Z296,Z5018,Z296,Z296⟩,⟨Z1378,(R Z5718 u112 112),Z1378,Z1378⟩,⟨Z2346,Z6802,Z2346,Z2346⟩,⟨Z3527,(R Z7849 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z5164 u84 84) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1672 1),(R Z5841 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6946,Z2635,Z2635⟩,Z3776⟩,⟨⟨Z910,(R Z5294 u112 112),Z910,Z910⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨(R (R Z2849 u23 23) u39 39),(R Z7168 u116 116),(R (R Z2849 u23 23) u39 39),(R (R Z2849 u23 23) u39 39)⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4888 u12 12) u76 76) u112 112) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z5508 u127 127),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z2210,Z6588,Z2210,Z2210⟩,⟨(R (R u126 Z3210 126) u128 128),Z7596,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z5044,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1409,(R Z5749 u127 127),Z1409,Z1409⟩,⟨(R Z2422 u39 39),(R Z6837 u116 116),(R Z2422 u39 39),(R Z2422 u39 39)⟩,Z3574⟩,⟨⟨Z685,(R (R Z5191 u84 84) u127 127),Z685,Z685⟩,⟨Z1741,(R Z5859 u127 127),Z1741,Z1741⟩,⟨Z2674,(R Z6999 u116 116),Z2674,Z2674⟩,Z3824⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5322,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1923,Z6236,Z1923,Z1923⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7290 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4911 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),Z5581,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6713,Z2250,Z2250⟩,⟨Z3324,Z7666,Z3324,Z3324⟩⟩,⟨⟨Z472,(R (R Z5066 u84 84) u112 112),Z472,Z472⟩,⟨Z1498,(R Z5787 u127 127),Z1498,Z1498⟩,⟨(R u57 Z2518 57),Z6878,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5225,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨Z2719,Z7074,Z2719,Z2719⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z985,(R Z5381 u127 127),Z985,Z985⟩,⟨(R u71 Z2018 71),Z6316,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7421 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4947,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1336,(R Z5691 u112 112),Z1336,Z1336⟩,⟨Z2295,Z6745,Z2295,Z2295⟩,⟨Z3427,(R Z7753 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5101 u84 84) u127 127),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u96 Z1633 96),(R Z5818 u112 112),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2584 u58 58),Z6897,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3707⟩,⟨⟨(R u65 Z854 65),Z5274,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z6030,Z1827,Z1827⟩,⟨(R u126 Z2806 126),(R Z7100 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R Z1070 u87 87),Z5410,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2117 121),Z6408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3030 57),Z7512,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4852 u12 12) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5481 u112 112),Z1118,Z1118⟩,⟨Z2177,Z6524,Z2177,Z2177⟩,⟨(R Z3121 u116 116),(R Z7566 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z5026,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1385,(R Z5733 u112 112),Z1385,Z1385⟩,⟨(R u126 Z2384 126),Z6807,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨Z652,(R (R (R Z5177 u84 84) u112 112) u127 127),Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z5845 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2661 u116 116),(R Z6957 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3783⟩,⟨⟨(R Z914 u84 84),(R Z5302 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6168,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z2857,Z7206,Z2857,Z2857⟩,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4894 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1224,Z5538,Z1224,Z1224⟩,⟨Z2234,Z6620,Z2234,Z2234⟩,⟨(R Z3237 u61 61),Z7608,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5050 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1427 96),Z5758,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z6846 u116 116),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3593⟩,⟨⟨Z701,Z5200,Z701,Z701⟩,⟨Z1749,Z5863,Z1749,Z1749⟩,⟨Z2678,(R Z7032 u116 116),Z2678,Z2678⟩,Z3839⟩,⟨⟨Z973,Z5359,Z973,Z973⟩,⟨Z1931,Z6252,Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z7299,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4918 u84 84),Z141,Z141⟩,⟨(R u121 Z1280 121),Z5658,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2259,Z6718,Z2259,Z2259⟩,⟨Z3352,Z7727,Z3352,Z3352⟩⟩,⟨⟨Z484,(R Z5071 u84 84),Z484,Z484⟩,⟨(R u126 Z1536 126),Z5791,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2542 121),Z6884,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3665⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5254,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1773,Z5980,Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z7083,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨Z989,Z5393,Z989,Z989⟩,⟨(R u40 Z2042 40),(R Z6342 u116 116),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u121 Z2960 121),(R Z7484 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4818 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z4956,Z247,Z247⟩,⟨Z1341,Z5696,Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6762 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3470,(R Z7766 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z5112 u84 84),Z599,Z599⟩,⟨(R u96 Z1638 96),(R (R Z5822 u112 112) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2605,Z6918,Z2605,Z2605⟩,Z3715⟩,⟨⟨Z873,Z5280,Z873,Z873⟩,⟨(R u40 Z1831 40),Z6042,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2813 126),Z7107,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z1075 u87 87),(R Z5416 u127 127),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2125 121),(R Z6424 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z7522,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R (R Z4858 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4879 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,(R Z5492 u112 112),Z1124,Z1124⟩,⟨Z2186,(R Z6544 u99 99),Z2186,Z2186⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7586 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5035 u127 127),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1390,(R (R Z5737 u112 112) u127 127),Z1390,Z1390⟩,⟨(R Z2396 u112 112),(R Z6811 u99 99),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3551⟩,⟨⟨Z663,(R (R Z5182 u84 84) u127 127),Z663,Z663⟩,⟨Z1717,(R (R Z5849 u112 112) u127 127),Z1717,Z1717⟩,⟨(R Z2665 u99 99),(R Z6969 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3801⟩,⟨⟨Z926,Z5308,Z926,Z926⟩,⟨Z1902,Z6184,Z1902,Z1902⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z7225 u116 116),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4899 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1239 57),Z5562,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u99 99),(R Z6652 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7627,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5055 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5769 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u64 (R u40 Z2462 40) 64),(R Z6856 u99 99),(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3632⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5207 u127 127),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1753,(R Z5868 u127 127),Z1753,Z1753⟩,⟨Z2682,Z7058,Z2682,Z2682⟩,Z3861⟩,⟨⟨Z977,Z5367,Z977,Z977⟩,⟨Z1956,Z6272,Z1956,Z1956⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7322,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4930 u112 112),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5672,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2270,Z6732,Z2270,Z2270⟩,⟨Z3359,(R Z7739 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R Z5082 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1544 126),(R Z5799 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2550 121),Z6888,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3675⟩,⟨⟨(R u1 Z823 1),(R Z5261 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨Z2758,Z7087,Z2758,Z2758⟩,Z4244⟩,⟨⟨Z1023,(R Z5400 u112 112),Z1023,Z1023⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z6360,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u121 Z2964 121),Z7492,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4838 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4976,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1358,Z5700,Z1358,Z1358⟩,⟨Z2330,Z6780,Z2330,Z2330⟩,⟨Z3501,(R Z7799 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z612 15),(R Z5135 u84 84),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u96 Z1646 96),(R Z5831 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2611,(R Z6925 u99 99),Z2611,Z2611⟩,Z3733⟩,⟨⟨Z882,(R Z5285 u112 112),Z882,Z882⟩,⟨(R u40 Z1836 40),Z6064,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2821,(R Z7126 u116 116),Z2821,Z2821⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z5424 u112 112),Z1082,Z1082⟩,⟨Z2136,Z6448,Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R Z7537 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4863 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4868 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1103,Z5461,Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z6472,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3089 64),Z7545,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z293,Z5007,Z293,Z293⟩,⟨Z1373,(R Z5707 u127 127),Z1373,Z1373⟩,⟨Z2342,Z6795,Z2342,Z2342⟩,⟨Z3517,(R (R Z7830 u99 99) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z635,(R Z5151 u84 84),Z635,Z635⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5838 u112 112),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2623,Z6938,Z2623,Z2623⟩,Z3756⟩,⟨⟨Z907,(R Z5291 u127 127),Z907,Z907⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6104,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨Z2836,Z7142,Z2836,Z2836⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4885 u12 12) u76 76) u112 112),Z35,Z35⟩,⟨Z1182,Z5500,Z1182,Z1182⟩,⟨Z2196,Z6572,Z2196,Z2196⟩,⟨(R u126 Z3207 126),Z7593,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5040 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1396,Z5745,Z1396,Z1396⟩,⟨(R u15 Z2411 15),Z6818,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3569⟩,⟨⟨Z680,(R Z5187 u84 84),Z680,Z680⟩,⟨Z1734,Z5855,Z1734,Z1734⟩,⟨Z2671,Z6993,Z2671,Z2671⟩,Z3818⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5316,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1920,Z6212,Z1920,Z1920⟩,⟨(R u40 Z2897 40),Z7256,(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4904 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1268 121),Z5577,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2245,(R Z6704 u116 116),Z2245,Z2245⟩,⟨Z3320,(R Z7636 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z5063 u84 84),Z459,Z459⟩,⟨Z1495,(R Z5778 u127 127),Z1495,Z1495⟩,⟨Z2507,(R Z6866 u99 99),Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5219,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1758,Z5956,Z1758,Z1758⟩,⟨Z2687,Z7068,Z2687,Z2687⟩,Z3881⟩,⟨⟨Z982,(R Z5375 u112 112),Z982,Z982⟩,⟨(R Z1974 u104 104),Z6300,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2953 121),(R Z7409 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4805 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4944,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1316,(R Z5686 u127 127),Z1316,Z1316⟩,⟨(R Z2292 u76 76),Z6737,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3413,Z7747,Z3413,Z3413⟩⟩,⟨⟨Z493,(R (R Z5095 u84 84) u112 112),Z493,Z493⟩,⟨(R u15 Z1569 15),(R Z5815 u127 127),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2576,Z6893,Z2576,Z2576⟩,Z3691⟩,⟨⟨(R u65 Z849 65),Z5268,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1823 40),Z6020,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2771,Z7096,Z2771,Z2771⟩,(R Z4650 u112 112)⟩,⟨⟨Z1054,Z5406,Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6392,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,Z7500,Z3018,Z3018⟩,(R (R Z4847 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4872 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1110,(R Z5472 u127 127),Z1110,Z1110⟩,⟨Z2167,Z6500,Z2167,Z2167⟩,⟨(R (R Z3118 u116 116) u128 128),Z7561,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z297,Z5019,Z297,Z297⟩,⟨Z1379,(R Z5724 u127 127),Z1379,Z1379⟩,⟨Z2347,Z6803,Z2347,Z2347⟩,⟨Z3530,(R Z7851 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z5172 u84 84) u112 112),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5842 u112 112) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R Z6952 u99 99),Z2652,Z2652⟩,Z3778⟩,⟨⟨(R Z911 u84 84),(R Z5296 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1879,Z6124,Z1879,Z1879⟩,⟨(R (R Z2850 u23 23) u39 39),(R Z7186 u116 116),(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩,(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4889 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1207 u8 8) u23 23) u32 32),Z5527,(R (R (R Z1207 u8 8) u23 23) u32 32),(R (R (R Z1207 u8 8) u23 23) u32 32)⟩,⟨Z2219,Z6592,Z2219,Z2219⟩,⟨(R u64 Z3219 64),Z7602,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5046 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1419 u12 12) u32 32),(R Z5751 u127 127),(R (R Z1419 u12 12) u32 32),(R (R Z1419 u12 12) u32 32)⟩,⟨Z2438,Z6839,Z2438,Z2438⟩,Z3575⟩,⟨⟨Z689,Z5193,Z689,Z689⟩,⟨Z1743,Z5860,Z1743,Z1743⟩,⟨Z2675,Z7000,Z2675,Z2675⟩,Z3830⟩,⟨⟨(R Z969 u87 87),(R Z5326 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1924,Z6240,Z1924,Z1924⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7293,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4912 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5583 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6715,Z2253,Z2253⟩,⟨Z3326,(R Z7695 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z473,(R Z5068 u84 84),Z473,Z473⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5788 u127 127),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u121 Z2535 121),(R Z6879 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5229,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1762,Z5970,Z1762,Z1762⟩,⟨Z2735,(R Z7075 u99 99),Z2735,Z2735⟩,(R (R (R Z4022 u12 12) u76 76) u112 112)⟩,⟨⟨Z986,(R Z5383 u112 112),Z986,Z986⟩,⟨(R u71 Z2019 71),(R Z6324 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z7442 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4809 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4950,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1337,(R (R Z5692 u112 112) u127 127),Z1337,Z1337⟩,⟨Z2310,(R Z6746 u116 116),Z2310,Z2310⟩,⟨Z3446,Z7756,Z3446,Z3446⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5103 u84 84),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u96 Z1634 96),(R Z5819 u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6898,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3710⟩,⟨⟨(R u65 Z856 65),(R Z5276 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6032,Z1828,Z1828⟩,⟨(R u126 Z2807 126),Z7103,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R Z1072 u87 87),(R Z5411 u127 127),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u121 Z2119 121),Z6410,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),(R Z7515 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4853 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4876 u12 12) u76 76) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R Z5488 u112 112),Z1119,Z1119⟩,⟨Z2180,(R Z6528 u116 116),Z2180,Z2180⟩,⟨(R (R Z3123 u116 116) u128 128),Z7568,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5028 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,(R Z5734 u112 112),Z1386,Z1386⟩,⟨(R u126 Z2391 126),Z6808,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3546⟩,⟨⟨Z653,(R Z5178 u84 84),Z653,Z653⟩,⟨(R u65 Z1704 65),(R (R Z5846 u112 112) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6958,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3787⟩,⟨⟨Z915,Z5303,Z915,Z915⟩,⟨(R (R Z1895 u5 5) u39 39),Z6172,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R (R Z2873 u87 87) u127 127),Z7211,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4895 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1228 96),(R Z5541 u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2236 u99 99),(R Z6632 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7614 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z5051,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1433 96),(R Z5760 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6847,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3596⟩,⟨⟨Z702,(R Z5201 u112 112),Z702,Z702⟩,⟨Z1750,Z5864,Z1750,Z1750⟩,⟨Z2679,Z7054,Z2679,Z2679⟩,Z3840⟩,⟨⟨Z974,(R Z5362 u127 127),Z974,Z974⟩,⟨(R u40 Z1937 40),Z6256,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2945 57),(R Z7300 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R (R Z4920 u84 84) u127 127),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1282,(R Z5662 u127 127),Z1282,Z1282⟩,⟨(R Z2264 u12 12),Z6719,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3353,(R Z7728 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z485,(R (R Z5072 u84 84) u127 127),Z485,Z485⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5793,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u121 Z2544 121),Z6885,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3666⟩,⟨⟨Z811,Z5255,Z811,Z811⟩,⟨(R (R Z1787 u3 3) u39 39),Z5984,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R Z2745 u61 61),Z7084,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4108⟩,⟨⟨Z990,(R Z5397 u112 112),Z990,Z990⟩,⟨(R u40 Z2044 40),Z6348,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 Z2961 121),(R Z7486 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4819 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z267,Z4957,Z267,Z267⟩,⟨Z1346,(R Z5697 u127 127),Z1346,Z1346⟩,⟨Z2323,Z6764,Z2323,Z2323⟩,⟨Z3489,Z7767,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z5131 u84 84) u112 112),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u96 Z1640 96),(R Z5827 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2607 u116 116),Z6919,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3722⟩,⟨⟨Z875,Z5281,Z875,Z875⟩,⟨Z1833,Z6044,Z1833,Z1833⟩,⟨(R u126 Z2815 126),(R Z7116 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z5417 u127 127),Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6428,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z7528,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4859 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4880 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R (R Z5493 u112 112) u127 127),Z1125,Z1125⟩,⟨Z2187,Z6548,Z2187,Z2187⟩,⟨(R u126 Z3197 126),Z7588,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5036 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,Z5740,Z1391,Z1391⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,Z3563⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5183 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,(R Z5850 u112 112),Z1723,Z1723⟩,⟨Z2667,(R Z6975 u99 99),Z2667,Z2667⟩,Z3805⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5309 u127 127),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1905,Z6188,Z1905,Z1905⟩,⟨Z2878,(R Z7241 u99 99),Z2878,Z2878⟩,(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1242 57),Z5563,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u99 99),Z6664,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7628 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5056 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5770 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u40 Z2463 40),Z6859,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3633⟩,⟨⟨(R u15 (R u7 Z710 7) 15),Z5212,(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1754,Z5869,Z1754,Z1754⟩,⟨Z2683,Z7060,Z2683,Z2683⟩,Z3864⟩,⟨⟨Z978,Z5368,Z978,Z978⟩,⟨Z1957,Z6284,Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z7398,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4801 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z4931,(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5673 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2271,Z6733,Z2271,Z2271⟩,⟨Z3372,Z7740,Z3372,Z3372⟩⟩,⟨⟨(R Z489 u76 76),(R Z5083 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1545 126),(R Z5800 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2551 121),Z6889,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3677⟩,⟨⟨(R u65 Z840 65),Z5263,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 Z1819 40),Z6000,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2761,(R Z7088 u99 99),Z2761,Z2761⟩,Z4248⟩,⟨⟨Z1032,(R Z5401 u112 112),Z1032,Z1032⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z6362,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7493,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4995 u112 112),Z287,Z287⟩,⟨Z1363,(R Z5701 u127 127),Z1363,Z1363⟩,⟨Z2332,(R Z6786 u99 99),Z2332,Z2332⟩,⟨Z3505,(R (R Z7801 u99 99) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z615 15),(R Z5136 u84 84),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1649 96),Z5832,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2612 u116 116),Z6928,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3737⟩,⟨⟨Z888,Z5287,Z888,Z888⟩,⟨(R u40 Z1837 40),Z6068,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2825,Z7128,Z2825,Z2825⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z1088,Z5428,Z1088,Z1088⟩,⟨Z2145,Z6452,Z2145,Z2145⟩,⟨(R u121 Z3059 121),(R Z7539 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4864 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25050 ok25050)
