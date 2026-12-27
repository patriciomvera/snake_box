import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s24277 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548830748) (lf 90117) (lf 90117)) (node (lf 11216124835161333678096) (lf 134700912082952) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 186922681532436) (lf 882786897133862932) (lf 186922681532436) (lf 186922681532436)) (lf 3162395)) (node (node (lf 5435957257) (lf 8265123228703135580212) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023605) (lf 1103509464403476536) (lf 66524816023605) (lf 66524816023605)) (node (lf 6913040483) (lf 7453313352777456877594) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 981886983818403986) (lf 9150566947541339553850) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8338874188302428700867) (lf 111055640756232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 7453376411968333201450) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473785)) (node (node (lf 10847144907794593103878) (lf 117655261069384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 8559982881516640485388) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 981901273039798283))) (node (node (node (lf 872488965) (lf 1008900880973955116) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 1103490769752735756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 7231844335302459260950) (lf 14430036119) (lf 14430036119)) (lf 3211559)) (node (node (lf 1220629) (lf 100060390490166) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 1103512766159634536) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 7305739403486046912544) (lf 57731139018789) (lf 57731139018789)) (lf 3539285)) (node (node (lf 88521223348365) (lf 981896874993221696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 1044936275599491080) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726117) (lf 7674737348549831868472) (lf 15906726117) (lf 15906726117)) (lf 918828887084204043)) (node (node (lf 1400875) (lf 136347495825480) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 7453277316283856453644) (lf 130306155323533) (lf 130306155323533)) (lf 16712130745) (lf 128650377510923))) (node (node (node (lf 1140924421) (lf 1008900882047959084) (lf 1140924421) (lf 1140924421)) (node (lf 1499191) (lf 1103509462121775126) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 7305739397988488773654) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211569)) (node (node (lf 954862087049461892) (lf 9150539923744552026166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12684992669) (lf 828743699054886920) (lf 12684992669) (lf 12684992669)) (node (lf 56631493189671) (lf 909818389160312868) (lf 56631493189671) (lf 56631493189671)) (lf 3375461)) (node (node (lf 1269911) (lf 1053959967663112256) (lf 1269911) (lf 1269911)) (node (lf 126458200121538) (lf 127550328913928) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584210993) (lf 8560199085085080240196) (lf 7584210993) (lf 7584210993)) (lf 100063074762763)) (node (node (lf 26941055131661) (lf 8634085149367948017748) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523156041) (lf 8559964871516177481748) (lf 44535523156041) (lf 44535523156041)) (lf 991329) (lf 819740901605031964))) (node (node (node (lf 112711552966797) (lf 981883680853590068) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015642742935) (lf 1103478676869480486) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 8560199059796312801302) (lf 14832738461) (lf 14832738461)) (lf 3359035)) (node (node (lf 3825377289) (lf 102262098100282) (lf 3825377289) (lf 3825377289)) (node (lf 4362543137) (lf 720660604922314760) (lf 4362543137) (lf 4362543137)) (node (lf 57731273498697) (lf 7305793449980110340134) (lf 57731273498697) (lf 57731273498697)) (lf 3285391)) (node (node (lf 2886000675) (lf 1117018059967332416) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 8781316788803793485836) (lf 50033081294923) (lf 50033081294923)) (lf 2007219) (lf 136347495432199)) (node (node (lf 1062952877965025420) (lf 9150593986731289870426) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6107619411) (lf 792714901499183124) (lf 6107619411) (lf 6107619411)) (lf 3326217) (lf 9150503880653881835548)))) (node (node (node (node (lf 548875) (lf 8043600165833586163756) (lf 548875) (lf 548875)) (node (lf 3691421747) (lf 134702522892296) (lf 3691421747) (lf 3691421747)) (node (lf 14832803989) (lf 7674737328758622568468) (lf 14832803989) (lf 14832803989)) (lf 3375389)) (node (node (lf 1204243) (lf 1008905280094470196) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 1103496271069052996) (lf 12416639157) (lf 12416639157)) (node (lf 7181459523) (lf 8560172040397571784730) (lf 7181459523) (lf 7181459523)) (lf 3391821)) (node (node (lf 15944730714125) (lf 1116994970223247418) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505183301) (lf 936839987327189000) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407546245323) (lf 8560199070791429079082) (lf 131407546245323) (lf 131407546245323)) (lf 3219847)) (node (node (lf 15503515811) (lf 119854284357704) (lf 15503515811) (lf 15503515811)) (node (lf 1495237412451287052) (lf 8560009903114404757516) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130775) (lf 116555749425163))) (node (node (node (lf 2483134469) (lf 1116987273641459756) (lf 2483134469) (lf 2483134469)) (node (lf 11363446580124630417428) (lf 1103478675661520916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 16711868629) (lf 720658410059857942) (lf 16711868629) (lf 16711868629)) (lf 3326247)) (node (node (lf 5704687637) (lf 981884780365217846) (lf 5704687637) (lf 5704687637)) (node (lf 105015911211163) (lf 720652908340805640) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603338648727093284) (lf 7453340377673756033056) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473751)) (node (node (lf 121506840682637) (lf 963886874261880896) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 936856480001851400) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 936849883871707192) (lf 15906676909) (lf 15906676909)) (lf 1053936877918584843)) (node (node (lf 90068884532267569981440010) (lf 963882477960216652) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 7674674273965792755724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007261) (lf 774704902110019612))) (node (node (node (lf 221195) (lf 819754092523339828) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 1103478676466827296) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960977551514) (lf 7453340372176197894166) (lf 120960977551514) (lf 120960977551514)) (lf 3391797)) (node (node (lf 5838921751) (lf 8634058111277509328950) (lf 5838921751) (lf 5838921751)) (node (lf 34638576148527) (lf 936830091722391560) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777063) (lf 936842186350477348) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)) (node (node (lf 1318945) (lf 1026940568519524416) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 666609713080860684) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454063665) (lf 7674755370644922777670) (lf 62129454063665) (lf 62129454063665)) (lf 102262098051083)) (node (node (lf 1351106279510458380) (lf 9150621005030519259220) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192781) (lf 7674539170375017906196) (lf 62128917192781) (lf 62128917192781)) (lf 794689) (lf 837755300114546716))) (node (node (node (lf 112161730035853) (lf 1053941275965259828) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653869361651925142) (lf 1103496269055787046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913153249393756520526) (lf 7305631313796454940698) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506491)) (node (node (lf 50031738724379) (lf 981886979388538938) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 936833390257324040) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 7674755353052736733222) (lf 66528037642341) (lf 66528037642341)) (lf 3457393)) (node (node (lf 15235080355) (lf 128650377510976) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 6493929530858903093260) (lf 120410282221763) (lf 120410282221763)) (lf 1859795) (lf 123151745351691)) (node (node (lf 7449485359) (lf 1026943867859796064) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7453250299084138692628) (lf 14295916739) (lf 14295916739)) (lf 3293453) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204357) (lf 9150404810258172526636) (lf 1204357) (lf 1204357)) (node (lf 12550840499) (lf 134703730999304) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 936830092662407188) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 10403094675) (lf 9150611980239078457396) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475188) (lf 1103496271203270726) (lf 136351858475188) (lf 136351858475188)) (node (lf 15369789603) (lf 909811793433018394) (lf 15369789603) (lf 15369789603)) (lf 3539277)) (node (node (lf 1279039888305635340) (lf 119852807815232) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311491) (lf 936842186350477320) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411962027) (lf 7674728336952530599984) (lf 131407411962027) (lf 131407411962027)) (lf 85766202163211)) (node (node (lf 15637815463) (lf 1035953265466703944) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323595) (lf 6272640659568023879692) (lf 130306155323595) (lf 130306155323595)) (lf 2023607) (lf 1026943867054456843))) (node (node (node (lf 10000375941) (lf 954857686519414828) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740181) (lf 1103509461987557396) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354475983060) (lf 909809593067274262) (lf 136354475983060) (lf 136354475983060)) (lf 3260715)) (node (node (lf 117110136283283) (lf 1053942375476887606) (lf 117110136283283) (lf 117110136283283)) (node (lf 855787295844155546) (lf 882782497342062600) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 9003074085041039229124) (lf 8560172043696106668064) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473755)) (node (node (lf 8117288054694580748428) (lf 1035944469373550656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 56630687899719) (lf 936857579513495560) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 7453376422963449479230) (lf 62129856929895) (lf 62129856929895)) (lf 954862082686615563)) (node (node (lf 129205167022243) (lf 8634085144969901506636) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 909804096851623948) (lf 6376005711) (lf 6376005711)) (lf 1810621) (lf 810733699129049116))) (node (node (node (lf 42334217707533) (lf 837768491032854580) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407757334) (lf 1103509462792863776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853205) (lf 882787996645490710) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 2214780949) (lf 1026920778115612726) (lf 2214780949) (lf 2214780949)) (node (lf 1432179320012849198) (lf 792716001010696200) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 131407143297191) (lf 936845484885409828) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)) (node (node (lf 53330676293661) (lf 1117012562409111616) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 6789068428839538032652) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 936859779476357194) (lf 974899) (lf 974899)) (lf 116553870213131)) (node (node (lf 130304007577771) (lf 8634085150467459645526) (lf 130304007577771) (lf 130304007577771)) (node (lf 15034097868) (lf 6272613642368306118676) (lf 15034097868) (lf 15034097868)) (lf 3318163) (lf 981870486714056732))) (node (node (node (lf 385035) (lf 7822338320538517733428) (lf 385035) (lf 385035)) (node (lf 1515577) (lf 1103509463463952426) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 909811792090529818) (lf 53332689952801) (lf 53332689952801)) (lf 3277119)) (node (node (lf 10404369013426299748362) (lf 1116994970222919738) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 882793492458504200) (lf 13624713411) (lf 13624713411)) (node (lf 13282196226605860044872) (lf 7453277332776530870314) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3424627)) (node (node (lf 29140078338083) (lf 1008918473160097864) (lf 29140078338083) (lf 29140078338083)) (node (lf 119860459299010) (lf 7674521151578461880332) (lf 119860459299010) (lf 119860459299010)) (lf 2040053) (lf 136347495497739)) (node (node (lf 7449468967) (lf 1035953266137808996) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 7305739396888977145876) (lf 14430134419) (lf 14430134419)) (lf 3260687) (lf 8412724189696705167388)))) (node (node (node (node (lf 1597587) (lf 94562832351276) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 134706147213320) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419007622332438) (lf 7453178242589612261398) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195173)) (node (node (lf 14161207443) (lf 8264979114614571089974) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 1103509465611436106) (lf 32439015923739) (lf 32439015923739)) (node (lf 15772442819) (lf 7453232291282698944544) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 86322065875085) (lf 128649974579264) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 891813885987192840) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071986469458690218) (lf 7453340390867895566392) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1053928081825431563)) (node (node (lf 127555698294950) (lf 126451354222664) (lf 127555698294950) (lf 127555698294950)) (node (lf 121510062301381) (lf 7453250294686092181516) (lf 121510062301381) (lf 121510062301381)) (lf 2039929) (lf 1053967664244621323))) (node (node (node (lf 73735) (lf 981879284283686956) (lf 73735) (lf 73735)) (node (lf 9002857885867424759956) (lf 1103489670912180246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 7453250300183650320406) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 117110136283269) (lf 8265060179407863906358) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685107373) (lf 675621309442588680) (lf 12685107373) (lf 12685107373)) (node (lf 1099008067021611204) (lf 7674755349754201849888) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3211615)) (node (node (lf 8117414157133615890572) (lf 981902372551442496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217821735768159698950) (lf 111056983244808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040935654) (lf 8781560010671462629438) (lf 16040935654) (lf 16040935654)) (lf 100059853537291)) (node (node (lf 1053944578930204834) (lf 963886876006727764) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731147) (lf 7231799298206673846292) (lf 7449731147) (lf 7449731147)) (lf 16510730430) (lf 8412526031313100505116))) (node (node (node (lf 81000833945388945089052676) (lf 98960878862388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 134703328296996) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 891795195900248086) (lf 15101305037) (lf 15101305037)) (lf 3522871)) (node (node (lf 3825475607) (lf 102259413745722) (lf 3825475607) (lf 3825475607)) (node (lf 35738356228145) (lf 909809593067159560) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076870067985174806694) (lf 7453250308979743342630) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003)) (node (node (lf 15033704604) (lf 123152819290176) (lf 15033704604) (lf 15033704604)) (node (lf 57729796874249) (lf 7453151215494289850380) (lf 57729796874249) (lf 57729796874249)) (lf 1666396739890462770) (lf 125351036977163)) (node (node (lf 846773498580123788) (lf 8412724223781565628506) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1835217) (lf 7305631310497920057364) (lf 1835217) (lf 1835217)) (lf 3178761) (lf 1116978477548437532))) (node (node (node (lf 2214731789) (lf 954862084565925940) (lf 2214731789) (lf 2214731789)) (node (lf 4362543159) (lf 1103509463866605616) (lf 4362543159) (lf 4362543159)) (node (lf 123709890896033) (lf 7674611231267590848538) (lf 123709890896033) (lf 123709890896033)) (lf 3547567)) (node (node (lf 120409073885339) (lf 9150539925943575281722) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 87967238717448) (lf 14161600707) (lf 14161600707)) (node (lf 16712016101) (lf 7305793452179133595690) (lf 16712016101) (lf 16712016101)) (lf 3252619)) (node (node (lf 10773132750418740527108) (lf 1008922871206674504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128657491845314) (lf 7010456379322219577356) (lf 128657491845314) (lf 128657491845314)) (lf 8121147495) (lf 1053954470104891403)) (node (node (lf 62126769446957) (lf 1117018059967430756) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 7674701299961603538964) (lf 1744981) (lf 1744981)) (lf 3277079) (lf 1026906484464451612))))) (node (node (node (node (node (lf 155653) (lf 8264952087519248678956) (lf 155653) (lf 155653)) (node (lf 11216124835161333661712) (lf 16441966600) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14295916741) (lf 8560172037099036901396) (lf 14295916741) (lf 14295916741)) (lf 3195163)) (node (node (lf 3288604689) (lf 981883682330198068) (lf 3288604689) (lf 3288604689)) (node (lf 8120639541) (lf 1103490773108179006) (lf 8120639541) (lf 8120639541)) (node (lf 7181475939) (lf 7674674281662374150170) (lf 7181475939) (lf 7181475939)) (lf 3490121)) (node (node (lf 1286173) (lf 1008908578629353530) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 882796790993436680) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 7674737340853250474026) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506553)) (node (node (lf 10847144912193109417990) (lf 1008926169741606984) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 7305631306099873546252) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 1008922871206674443))) (node (node (node (lf 1409359877) (lf 1026915279751872556) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 1103496267310956556) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 7305631311597431685142) (lf 16577650839) (lf 16577650839)) (lf 3227943)) (node (node (lf 3556941843) (lf 918834384642506806) (lf 3556941843) (lf 3556941843)) (node (lf 103916399648923) (lf 666609712007053320) (lf 103916399648923) (lf 103916399648923)) (node (lf 1603338648727339076) (lf 7453313356075991760928) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359063)) (node (node (lf 103914654638229) (lf 1008918473160097856) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026937276495052932) (lf 909831583300042760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726093) (lf 8560181064089500958776) (lf 15906726093) (lf 15906726093)) (lf 954857684640038923)) (node (node (lf 58827831877675) (lf 8265096220299510841420) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 8560081960708442816524) (lf 121509793800333) (lf 121509793800333)) (lf 16712016057) (lf 1117021358502264843))) (node (node (node (lf 4899020805) (lf 9150611975841031946284) (lf 4899020805) (lf 4899020805)) (node (lf 34638441930791) (lf 1103492969715548186) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558295504352788506) (lf 7453313350578433622038) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337)) (node (node (lf 7822230220957683957892) (lf 8486466144289054965814) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 851282596235411612) (lf 882786895388639240) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 61029808136231) (lf 828755793682972708) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 1564827) (lf 117655261069376) (lf 1564827) (lf 1564827)) (node (lf 15436792007) (lf 5534689831825006821388) (lf 15436792007) (lf 15436792007)) (node (lf 62129856716849) (lf 936856480941473860) (lf 62129856716849) (lf 62129856716849)) (lf 102258876825611)) (node (node (lf 24741897609229) (lf 1008922872280514644) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 5903651739295679725588) (lf 62127843434569) (lf 62127843434569)) (lf 991297) (lf 9150404801462079504412))) (node (node (node (lf 94568470126724) (lf 1008905279020466228) (lf 94568470126724) (lf 94568470126724)) (node (lf 135802505322647) (lf 1103489671985922086) (lf 135802505322647) (lf 135802505322647)) (node (lf 8265136760400524181660) (lf 936831192174034966) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391803)) (node (node (lf 3825475593) (lf 1116994970222854202) (lf 3825475593) (lf 3825475593)) (node (lf 4362477601) (lf 882790193923571720) (lf 4362477601) (lf 4362477601)) (node (lf 66528037642343) (lf 7674728331454972461094) (lf 66528037642343) (lf 66528037642343)) (lf 3309935)) (node (node (lf 6644097059) (lf 1053968763756265536) (lf 6644097059) (lf 6644097059)) (node (lf 50032947060803) (lf 5682272791614206427148) (lf 50032947060803) (lf 50032947060803)) (lf 2023651) (lf 136347495432203)) (node (node (lf 3288719403) (lf 1026940569324912730) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 936830091722522644) (lf 5839151171) (lf 5839151171)) (lf 3178765) (lf 8265096193911231774748)))) (node (node (node (node (lf 286739) (lf 8264961094718503436332) (lf 286739) (lf 286739)) (node (lf 3959857203) (lf 134702925594632) (lf 3959857203) (lf 3959857203)) (node (lf 14295802005) (lf 8560181044298291658772) (lf 14295802005) (lf 14295802005)) (lf 3440925)) (node (node (lf 1812111379) (lf 9150593965840568942644) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297269) (lf 1103509465208782916) (lf 136901614297269) (lf 136901614297269)) (node (lf 15504023779) (lf 7453376403172240179226) (lf 15504023779) (lf 15504023779)) (lf 3440973)) (node (node (lf 18143888187405) (lf 112155286896704) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 792726996127137800) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407546245291) (lf 7453313364872084783152) (lf 131407546245291) (lf 131407546245291)) (lf 3416479)) (node (node (lf 15503646887) (lf 1117012562409111624) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920055308) (lf 891789696731217932) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16712130743) (lf 1008923970718318603))) (node (node (node (lf 2483200005) (lf 94565516771372) (lf 2483200005) (lf 2483200005)) (node (lf 1387137825643986964) (lf 1103483073708097556) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950551) (lf 8560009908611962896406) (lf 16711950551) (lf 16711950551)) (lf 3162411)) (node (node (lf 46732801187861) (lf 1008906378532094006) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 76968229961736) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425541) (lf 7305793446681575456800) (lf 128108474425541) (lf 128108474425541)) (lf 3490135)) (node (node (lf 103914386137229) (lf 981901273039798336) (lf 103914386137229) (lf 103914386137229)) (node (lf 43435608825923) (lf 107758448312328) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906480301) (lf 8560226100085774745656) (lf 15906480301) (lf 15906480301)) (lf 94565516541963)) (node (node (lf 102815948431523) (lf 9150548943038434689100) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 7453340366678639755276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007229) (lf 8264916049926136627228))) (node (node (node (lf 352267) (lf 7896026217641687826484) (lf 352267) (lf 352267)) (node (lf 93694038668630720082395158) (lf 1103483074513403936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990912328639266970) (lf 7305793441184017317910) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424565)) (node (node (lf 10256777044238822162438) (lf 981884781841825846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11732417495893935570990) (lf 1044916484389896200) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 128108608413863) (lf 1044928579017981988) (lf 128108608413863) (lf 128108608413863)) (lf 3539301)) (node (node (lf 2214830097) (lf 1035947767908483136) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 6124985642184786214924) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583965233) (lf 909835982688829510) (lf 7583965233) (lf 7583965233)) (lf 4832362503)) (node (node (lf 1351104630041640972) (lf 1117009263874408532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62128917192777) (lf 8559982885914686996500) (lf 62128917192777) (lf 62128917192777)) (lf 3195139) (lf 9150422815860589019164))) (node (node (node (lf 918828892453707908) (lf 98963563216948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076626847213796245654) (lf 1103509463195516966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1576312652513886294) (lf 7453205266386399789082) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3522875)) (node (node (lf 50031738707987) (lf 1026922976333332538) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 1044919782924828680) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 909818390502785062) (lf 62129454227529) (lf 62129454227529)) (lf 3482023)) (node (node (lf 12013887651) (lf 1117021358502264896) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 7231799293808627335180) (lf 129206375243971) (lf 129206375243971)) (lf 1859763) (lf 125351037042699)) (node (node (lf 3154468903) (lf 1035951067114553440) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7674611227969055965204) (lf 14295916691) (lf 14295916691)) (lf 3162383) (lf 963856089681149980)))) (node (node (node (node (lf 1335429) (lf 8412553061706957799468) (lf 1335429) (lf 1335429)) (node (lf 12148170915) (lf 134704133701640) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 8560226080294565445652) (lf 52232641372183) (lf 52232641372183)) (lf 3178785)) (node (node (lf 12013707411) (lf 1035926877858742324) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1103509465343000646) (lf 1531963) (lf 1531963)) (node (lf 15772475619) (lf 8560199061995336056858) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 1279038238836817932) (lf 123151745351744) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 909823886718533640) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407411765419) (lf 7453376415266868084784) (lf 131407411765419) (lf 131407411765419)) (lf 954848888546885643)) (node (node (lf 15637880999) (lf 1053967664244621384) (lf 15637880999) (lf 15637880999)) (node (lf 114912724082829) (lf 7453232280287582666764) (lf 114912724082829) (lf 114912724082829)) (lf 16577781975) (lf 1053965465221333003))) (node (node (node (lf 13221601413) (lf 8412679162496524402732) (lf 13221601413) (lf 13221601413)) (node (lf 103915996995733) (lf 134700241027094) (lf 103915996995733) (lf 103915996995733)) (node (lf 16644751572) (lf 1044917583901655062) (lf 16644751572) (lf 16644751572)) (lf 3309867)) (node (node (lf 99516339626117) (lf 100063074844726) (lf 99516339626117) (lf 99516339626117)) (node (lf 846779546229620890) (lf 891789696731021320) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1099008067021611234) (lf 7453376406470775062560) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3490139)) (node (node (lf 8117414157133615939732) (lf 1053958868151468096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 56630151012419) (lf 108857959956488) (lf 56630151012419) (lf 56630151012419)) (node (lf 13503521126143398363182) (lf 7674755366246876266558) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 963869282075574283)) (node (node (lf 102266125508770) (lf 1008918474234003532) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449747535) (lf 5903633724897170210836) (lf 7449747535) (lf 7449747535)) (lf 134156258083004) (lf 7527082315773431414812))) (node (node (node (lf 42334217674757) (lf 7896044232040197341236) (lf 42334217674757) (lf 42334217674757)) (node (lf 105015777091763) (lf 134701314785316) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 8560172038198548529174) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 1543675913) (lf 9150611981338590085174) (lf 1543675913) (lf 1543675913)) (node (lf 12819325111) (lf 828744798566531080) (lf 12819325111) (lf 12819325111)) (node (lf 9076870068535266394310) (lf 1044931877552914468) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309929)) (node (node (lf 6510092321) (lf 1026943867054456896) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874309) (lf 7010429357724455305228) (lf 57729796874309) (lf 57729796874309)) (node (lf 811091) (lf 8560226109981379395658) (lf 811091) (lf 811091)) (lf 117653516058635)) (node (node (lf 130303739125901) (lf 1008923971792142422) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034097868) (lf 6493974571253223391252) (lf 15034097868) (lf 15034097868)) (lf 3482023) (lf 1008892084880932892))) (node (node (node (lf 647215) (lf 8265060178308352278580) (lf 647215) (lf 647215)) (node (lf 35737953558581) (lf 1103489672657010736) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338081) (lf 7453232287984164061210) (lf 6510338081) (lf 6510338081)) (lf 3309887)) (node (node (lf 12550643867) (lf 918836586081779770) (lf 12550643867) (lf 12550643867)) (node (lf 14161584323) (lf 891800691847462920) (lf 14161584323) (lf 14161584323)) (node (lf 136904835916005) (lf 8560081977201117233194) (lf 136904835916005) (lf 136904835916005)) (lf 3473779)) (node (node (lf 29140078338053) (lf 112157702848584) (lf 29140078338053) (lf 29140078338053)) (node (lf 128656552321218) (lf 8559964867118130970636) (lf 128656552321218) (lf 128656552321218)) (lf 2007269) (lf 954875276826345483)) (node (node (lf 7449600047) (lf 9150621013826612281444) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 7453313349478921994260) (lf 14698569923) (lf 14698569923)) (lf 3293455) (lf 1008892085954936860)))) (node (node (node (node (lf 1597603) (lf 918828887084367916) (lf 1597603) (lf 1597603)) (node (lf 12282388627) (lf 1103463281961631756) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 6272613643467817746454) (lf 14430134471) (lf 14430134471)) (lf 3227941)) (node (node (lf 12013756563) (lf 8412553067204515938358) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814629418) (lf 1103509466014089296) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442787) (lf 7453250305681208459296) (lf 15772442787) (lf 15772442787)) (lf 3424597)) (node (node (lf 103914386186389) (lf 7516782656) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182341) (lf 909828284765110280) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071986469458493610) (lf 7305793459875714990136) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85769423388683)) (node (node (lf 15570698406) (lf 1117019159478976584) (lf 15570698406) (lf 15570698406)) (node (lf 130306155323589) (lf 8560054939110678544396) (lf 130306155323589) (lf 130306155323589)) (lf 8121032761) (lf 125351842578443))) (node (node (node (lf 188423) (lf 9150566939844758159404) (lf 188423) (lf 188423)) (node (lf 1098979476296319124) (lf 1103490770423824406) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232909905947) (lf 7305703369191469744150) (lf 52232909905947) (lf 52232909905947)) (lf 3506477)) (node (node (lf 810733704834072708) (lf 9150503894947532996662) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685107357) (lf 693635708220506120) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 909815091967901728) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 1319067) (lf 1008923970718318656) (lf 1319067) (lf 1319067)) (node (lf 127008023044291) (lf 1044946171204288520) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584211049) (lf 7674737355146901635140) (lf 7584211049) (lf 7584211049)) (lf 954863182198259723)) (node (node (lf 128655344099490) (lf 8265123246295321624660) (lf 128655344099490) (lf 128655344099490)) (node (lf 6375989319) (lf 7305586274501646270484) (lf 6375989319) (lf 6375989319)) (lf 2015422) (lf 810733702350274588))) (node (node (node (lf 81000834017446539126980612) (lf 918833285130879028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 134703462531108) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 8560181045397803286550) (lf 15101304989) (lf 15101304989)) (lf 3178809)) (node (node (lf 3825393673) (lf 954865381221597242) (lf 3825393673) (lf 3825393673)) (node (lf 35738356162593) (lf 936831191234035720) (lf 35738356162593) (lf 35738356162593)) (node (lf 1908841) (lf 7453277330577507614758) (lf 1908841) (lf 1908841)) (lf 3457387)) (node (node (lf 1335331) (lf 1117015860944044096) (lf 1335331) (lf 1335331)) (node (lf 12101532530700077023300) (lf 7674512144379207122956) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2023669) (lf 126450682822667)) (node (node (lf 1062952877965025450) (lf 8486511200076538052698) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1728595) (lf 7453205263087864905748) (lf 1728595) (lf 1728595)) (lf 3227913) (lf 1035913683047874588))) (node (node (node (lf 3288473613) (lf 9150539922645040398388) (lf 3288473613) (lf 3288473613)) (node (lf 66524816023607) (lf 1103512762401538096) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101206689) (lf 765696605356900378) (lf 15101206689) (lf 15101206689)) (lf 3227975)) (node (node (lf 14698111123) (lf 963872582355566650) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 1044923081459761160) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093924) (lf 7453367404769078444074) (lf 136355080093924) (lf 136355080093924)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 116555749425224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 7305604284502109274124) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 112157702848523)) (node (node (lf 62125695672337) (lf 1117019159479058534) (lf 62125695672337) (lf 62125695672337)) (node (lf 186922681647172) (lf 7305793440084505690132) (lf 186922681647172) (lf 186922681647172)) (lf 3293463) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 286725) (lf 8412526040109193527340) (lf 286725) (lf 286725)) (node (lf 1450156) (lf 134701314785288) (lf 1450156) (lf 1450156)) (node (lf 14295916693) (lf 8781532965983954173972) (lf 14295916693) (lf 14295916693)) (lf 3277083)) (node (node (lf 5436088337) (lf 9150566944242804670516) (lf 5436088337) (lf 5436088337)) (node (lf 8120705081) (lf 1103492972131467326) (lf 8120705081) (lf 8120705081)) (node (lf 7181492323) (lf 7453340374375221149722) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 18143888236565) (lf 9150593969139103825978) (lf 18143888236565) (lf 18143888236565)) (node (lf 42336097181763) (lf 891803990382395400) (lf 42336097181763) (lf 42336097181763)) (node (lf 1630363545428901930) (lf 7674755355251759988778) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539321)) (node (node (lf 88859811120685952352403462) (lf 1026940568519524424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104516) (lf 7453205258689818394636) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2040055) (lf 1026937269984591883))) (node (node (node (lf 2483101701) (lf 1053936877918748716) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112869924) (lf 1103509461450686476) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1108003719927611542) (lf 7453205264187376533526) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260711)) (node (node (lf 3557007381) (lf 954863182198341686) (lf 3557007381) (lf 3557007381)) (node (lf 103916399583387) (lf 675616911396012040) (lf 103916399583387) (lf 103916399583387)) (node (lf 1603338648727339044) (lf 7674674284960909033504) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408215)) (node (node (lf 121506840682645) (lf 112157702848576) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172895966150788) (lf 891820483057057800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726061) (lf 7674755362948341383224) (lf 15906726061) (lf 15906726061)) (lf 1008900880973791243)) (node (node (lf 90068884478223274941366282) (lf 954875278705459276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 7231952416195958210572) (lf 130305886822541) (lf 130305886822541)) (lf 1121531563521933496) (lf 136347495825415))) (node (node (node (lf 9740205138888510980100) (lf 9150620983040286703660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638441930775) (lf 1103509462390210586) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960977617098) (lf 7674674279463350894614) (lf 120960977617098) (lf 120960977617098)) (lf 3309873)) (node (node (lf 954862087519248516) (lf 963870383332311094) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564735) (lf 891794094777597960) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 891806189405683748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424613)) (node (node (lf 1564823) (lf 1117010363385823296) (lf 1564823) (lf 1564823)) (node (lf 126458200121538) (lf 5682263784414951669772) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584161873) (lf 8560226106682844512324) (lf 7584161873) (lf 7584161873)) (lf 954865381221548043)) (node (node (lf 26941055082509) (lf 1026937270790029396) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 7305604288900155785236) (lf 53331750395977) (lf 53331750395977)) (lf 925793) (lf 837755296893321244))) (node (node (node (lf 112160656171140) (lf 1026919677798383668) (lf 112160656171140) (lf 112160656171140)) (node (lf 7010591510958326464662) (lf 1103490771497566246) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 8560226081394077073430) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 1261038684136980500) (lf 918836583665827898) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 11806208975238511067168) (lf 891797393312530440) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 62129454243913) (lf 7453376409769309945894) (lf 62129454243913) (lf 62129454243913)) (lf 3342703)) (node (node (lf 11476983971) (lf 126451354222656) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 675616912335618060) (lf 58829979623499) (lf 58829979623499)) (lf 2023635) (lf 112155286896651)) (node (node (lf 3288719399) (lf 9150612001129799385178) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 7453232284685629177876) (lf 14430150867) (lf 14430150867)) (lf 3195149) (lf 8412670146501176623132)))) (node (node (node (node (lf 548899) (lf 8412535047308448284716) (lf 548899) (lf 548899)) (node (lf 3959873587) (lf 134703328296968) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 7674755343157132083220) (lf 121510330671253) (lf 121510330671253)) (lf 3473693)) (node (node (lf 1812127763) (lf 8486529193584326639668) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 1103512763743715396) (lf 16711622839) (lf 16711622839)) (node (lf 15772459235) (lf 8560181047596826542106) (lf 15772459235) (lf 15772459235)) (lf 3457357)) (node (node (lf 10477894764999764770828) (lf 116553870278720) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 55531042086981) (lf 882798990016725000) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307900137643) (lf 7453340386469849055280) (lf 130307900137643) (lf 130307900137643)) (lf 3383707)) (node (node (lf 126456052375714) (lf 123152819290184) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912724082885) (lf 936825693676011532) (lf 114912724082885) (lf 114912724082885)) (lf 2023655) (lf 1008926169741606923))) (node (node (node (lf 4630683653) (lf 8265060173910305767468) (lf 4630683653) (lf 4630683653)) (node (lf 1387139475112755220) (lf 1103490770289606676) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 16711950549) (lf 765694402843934742) (lf 16711950549) (lf 16711950549)) (lf 3195179)) (node (node (lf 99516339626131) (lf 1026920777310011446) (lf 99516339626131) (lf 99516339626131)) (node (lf 855787295844221098) (lf 765688905285599240) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 130307497681093) (lf 7453367399271520305184) (lf 130307497681093) (lf 130307497681093)) (lf 3359067)) (node (node (lf 121506572181645) (lf 1008922871206674496) (lf 121506572181645) (lf 121506572181645)) (node (lf 56629748359235) (lf 1044942872669356040) (lf 56629748359235) (lf 56629748359235)) (node (lf 1067481769849749676) (lf 7453367415764194721854) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1116987273641295883)) (node (node (lf 129204227498147) (lf 8265123241897275113548) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 7453376395475658784780) (lf 5436465227) (lf 5436465227)) (lf 1941725) (lf 774704905331245084))) (node (node (node (lf 614411) (lf 819754095744565300) (lf 614411) (lf 614411)) (node (lf 93696104730989123407855638) (lf 1103492970118201376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410617757850) (lf 7453367393773962166294) (lf 120410617757850) (lf 120410617757850)) (lf 3473717)) (node (node (lf 14429905047) (lf 8634085132875273601078) (lf 14429905047) (lf 14429905047)) (node (lf 1432179870104240174) (lf 720658405899026440) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 131407143526599) (lf 891809487940616228) (lf 131407143526599) (lf 131407143526599)) (lf 3408231)) (node (node (lf 4362346525) (lf 1053962166686400576) (lf 4362346525) (lf 4362346525)) (node (lf 57729796874311) (lf 6272559594774731063308) (lf 57729796874311) (lf 57729796874311)) (node (lf 13577312605488242360368) (lf 8560226107782356140102) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 4832362507)) (node (node (lf 103915728511147) (lf 981902374027870294) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 720657306655916052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907) (lf 85766739329052))) (node (node (node (lf 139275) (lf 1116991671687970868) (lf 139275) (lf 139275)) (node (lf 9076653869361651826838) (lf 1103512761730449446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1576312652513886286) (lf 7674566195271317061658) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3211583)) (node (node (lf 10404224881745549475850) (lf 1035930175722291258) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 792721498568917000) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 6789194546121779052586) (lf 66527500738633) (lf 66527500738633)) (lf 3359091)) (node (node (lf 15235113123) (lf 136347495825472) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 7305586270103599759372) (lf 129207314784459) (lf 129207314784459)) (lf 1728691) (lf 128649974579211)) (node (node (lf 4228243499) (lf 1053965465624068192) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 7453277320681902964756) (lf 14698602707) (lf 14698602707)) (lf 3211535) (lf 8265123215508996046876)))) (node (node (node (node (lf 1597573) (lf 837764096207568940) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 16442441736) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 8781587009179482718228) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277089)) (node (node (lf 14161191059) (lf 9150620987438333214772) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115739) (lf 1103512763877933126) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007363) (lf 8560226083593100328986) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 1279039888305586188) (lf 125351037042752) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377247941) (lf 936845484885409800) (lf 125908377247941) (lf 125908377247941)) (node (lf 129207851638955) (lf 7674737344151785357360) (lf 129207851638955) (lf 129207851638955)) (lf 981870486713761803)) (node (node (lf 15637881009) (lf 125351842578504) (lf 15637881009) (lf 15637881009)) (node (lf 121509793849541) (lf 6789167508031340363788) (lf 121509793849541) (lf 121509793849541)) (lf 16577781943) (lf 123152819290123))) (node (node (node (lf 13221666949) (lf 963864885774172204) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447573) (lf 1103478675795738646) (lf 103916265447573) (lf 103916265447573)) (node (lf 16644833494) (lf 7453232285785140805654) (lf 16644833494) (lf 16644833494)) (lf 3375405)) (node (node (lf 117108525670533) (lf 1116992771199598646) (lf 117108525670533) (lf 117108525670533)) (node (lf 855786745484361882) (lf 909804095508938760) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099005867797004484) (lf 7674737335355692335136) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3539291)) (node (node (lf 8117414157133615939724) (lf 116555749425216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630687883331) (lf 1044943972181000200) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503516619794991923246) (lf 909831584642318398) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 981883680853491723)) (node (node (lf 128654404575394) (lf 9150611993433217990732) (lf 128654404575394) (lf 128654404575394)) (node (lf 5302214727) (lf 6493929535256949604372) (lf 5302214727) (lf 5302214727)) (lf 16577847487) (lf 7896017197248293535772))) (node (node (node (lf 42334217805837) (lf 8264979113515059462196) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 134701985955876) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 7453376400973216923670) (lf 14832853149) (lf 14832853149)) (lf 3408183)) (node (node (lf 3825393685) (lf 1053942375879884854) (lf 3825393685) (lf 3825393685)) (node (lf 1564859) (lf 882787994900283400) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266394278) (lf 909831583300042788) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359083)) (node (node (lf 10625756967207516209168) (lf 1035951066443415616) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535120437257) (lf 7231790286609372577804) (lf 44535120437257) (lf 44535120437257)) (node (lf 811059) (lf 1044949469739335760) (lf 811059) (lf 811059)) (lf 119852807749643)) (node (node (lf 103915728511117) (lf 1035945569556414550) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712332) (lf 6789122476433113088020) (lf 1712332) (lf 1712332)) (lf 3514795) (lf 1026906483658850332))) (node (node (node (lf 9961593105863934033926) (lf 8265096207105371308084) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3825655861) (lf 1103490772168654896) (lf 3825655861) (lf 3825655861)) (node (lf 15101305041) (lf 6494019610548032061466) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 14698127515) (lf 9150503897146556252218) (lf 14698127515) (lf 14698127515)) (node (lf 15235326147) (lf 909815090625380360) (lf 15235326147) (lf 15235326147)) (node (lf 15638257893) (lf 7453313361573549899818) (lf 15638257893) (lf 15638257893)) (lf 3506547)) (node (node (lf 55528894341157) (lf 1117004865827602504) (lf 55528894341157) (lf 55528894341157)) (node (lf 128657491853515) (lf 6125012663782550487052) (lf 128657491853515) (lf 128657491853515)) (lf 2007253) (lf 1008918473160097803)) (node (node (lf 1450033) (lf 1053967664647323748) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 7674674278363839266836) (lf 14698569875) (lf 14698569875)) (lf 3326223) (lf 9150593952646429409308)))) (node (node (node (node (lf 106663500726404) (lf 954857684640202796) (lf 106663500726404) (lf 106663500726404)) (node (lf 12550824099) (lf 1103464381473275916) (lf 12550824099) (lf 12550824099)) (node (lf 14430134423) (lf 6493974572352735019030) (lf 14430134423) (lf 14430134423)) (lf 3309861)) (node (node (lf 14161240211) (lf 837769593765707830) (lf 14161240211) (lf 14161240211)) (node (lf 1414164371814629402) (lf 1103512764549021776) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8634112179769926238370) (lf 7453277327278972731424) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749)) (node (node (lf 103914386186381) (lf 136347495497792) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276964839618) (lf 936849882931986440) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1062978719843958954) (lf 7453367412465659838520) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94562295316491)) (node (node (lf 15570763942) (lf 128650377510984) (lf 15570763942) (lf 15570763942)) (node (lf 114912724033677) (lf 8781415867995595816972) (lf 114912724033677) (lf 114912724033677)) (lf 1693419988264484920) (lf 1117018059967332363))) (node (node (node (lf 319495) (lf 8412724198492798189612) (lf 319495) (lf 319495)) (node (lf 1098981675319574676) (lf 1103492969447112726) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232909840411) (lf 7453277321781414592534) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 954848892909928580) (lf 8265096208204882935862) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685058221) (lf 720657306387382280) (lf 12685058221) (lf 12685058221)) (node (lf 61029942616103) (lf 8560199065293870940192) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 1319063) (lf 1026938369496236096) (lf 1319063) (lf 1319063)) (node (lf 14362927298) (lf 114355518177288) (lf 14362927298) (lf 14362927298)) (node (lf 62129856913457) (lf 8560181070686570725444) (lf 62129856913457) (lf 62129856913457)) (lf 981884780365135883)) (node (node (lf 1417261) (lf 981901274516242516) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7453160227091591118868) (lf 7449862223) (lf 7449862223)) (lf 1949886) (lf 9150395794262824747036))) (node (node (node (lf 81000834017453136196747268) (lf 954862082686713908) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669463) (lf 134704133701668) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 7674755344256643710998) (lf 14832804045) (lf 14832804045)) (lf 3211577)) (node (node (lf 2214764553) (lf 981886979388473402) (lf 2214764553) (lf 2214764553)) (node (lf 4362592305) (lf 82469680496648) (lf 4362592305) (lf 4362592305)) (node (lf 62129454243941) (lf 7453313359374526644262) (lf 62129454243941) (lf 62129454243941)) (lf 3506539)) (node (node (lf 2617548835) (lf 1035953265466703936) (lf 2617548835) (lf 2617548835)) (node (lf 12101532530700077006856) (lf 666609716973174796) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2007267) (lf 128649974513675)) (node (node (lf 1062946280693907596) (lf 8634085152666482901082) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 7674566191972782178324) (lf 5839167571) (lf 5839167571)) (lf 3260681) (lf 85769423749148))) (node (node (node (lf 2214731785) (lf 8043744285419708792884) (lf 2214731785) (lf 2214731785)) (node (lf 8120639543) (lf 1103490772705525816) (lf 8120639543) (lf 8120639543)) (node (lf 123709823778976) (lf 7231916395095520575514) (lf 123709823778976) (lf 123709823778976)) (lf 3293511)) (node (node (lf 14698373275) (lf 8265123232001670463546) (lf 14698373275) (lf 14698373275)) (node (lf 14161633475) (lf 93461307228168) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 7674728333653995716650) (lf 1925227) (lf 1925227)) (lf 3408249)) (node (node (lf 1368103) (lf 1117009263874179144) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7453178237092054122508) (lf 44535388921925) (lf 44535388921925)) (lf 8121147447) (lf 1117004865827602443)) (node (node (lf 11215908654132681342992) (lf 1117021358502314090) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647124) (lf 7453367392674450538516) (lf 186922681647124) (lf 186922681647124)) (lf 3408153) (lf 1035913683719208988))))) (node (node (node (node (node (lf 286731) (lf 810742498443296812) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 134701985955848) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 7453376399873705295892) (lf 117112149942421) (lf 117112149942421)) (lf 3293467)) (node (node (lf 5436219409) (lf 8634085131775761973300) (lf 5436219409) (lf 5436219409)) (node (lf 11511308769138242404404) (lf 1103490773510832196) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6913024067) (lf 7674728324857902694426) (lf 6913024067) (lf 6913024067)) (lf 3375437)) (node (node (lf 18143888236557) (lf 9150611983537613340730) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 909818389160312840) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630361895557480490) (lf 909820589526040618) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3187075)) (node (node (lf 12282290339) (lf 1035947767908483144) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104460) (lf 7674566187574735667212) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712130791) (lf 1053958868151468043))) (node (node (node (lf 4630585349) (lf 94565516705836) (lf 4630585349) (lf 4630585349)) (node (lf 1387139475112869908) (lf 134700106809364) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 15101255893) (lf 7674566193072293806102) (lf 15101255893) (lf 15101255893)) (lf 3309863)) (node (node (lf 5704491029) (lf 963870381587300406) (lf 5704491029) (lf 5704491029)) (node (lf 105015911276699) (lf 693631310173929480) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603336999258325028) (lf 828750298675085344) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424599)) (node (node (lf 103914654638221) (lf 1117004865827602496) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276964839556) (lf 909834881834975240) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676941) (lf 909828286107435064) (lf 15906676941) (lf 15906676941)) (lf 1026915279751708683)) (node (node (lf 90068884532267570048622602) (lf 9150539935839179931724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132676) (lf 7453313345080875483148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007277) (lf 136347495825419))) (node (node (node (lf 106507) (lf 1116987273641852972) (lf 106507) (lf 106507)) (node (lf 31339772698647) (lf 134700912115744) (lf 31339772698647) (lf 31339772698647)) (node (lf 120960977617050) (lf 828744801116946454) (lf 120960977617050) (lf 120960977617050)) (lf 3375413)) (node (node (lf 1237015) (lf 8265123229802647207990) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 909808493555515400) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777095) (lf 909820588183601188) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)) (node (node (lf 104464343318678) (lf 1008926169741606976) (lf 104464343318678) (lf 104464343318678)) (node (lf 44535120453701) (lf 5903624713299868942348) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161841) (lf 1044942872669569092) (lf 7584161841) (lf 7584161841)) (lf 981886979388424203)) (node (node (lf 1351106279510458404) (lf 9150611997831264501844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843418185) (lf 7453178241490100633620) (lf 62127843418185) (lf 62127843418185)) (lf 925761) (lf 8264979100320919928860))) (node (node (node (lf 112161729912964) (lf 1035926877187342388) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076653869361651925158) (lf 1103492970520854566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938767) (lf 6272613645666841002010) (lf 52232909938767) (lf 52232909938767)) (lf 3473723)) (node (node (lf 1269787) (lf 954865381221662778) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 909811792090447880) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 7674737338654227218470) (lf 66527500755017) (lf 66527500755017)) (lf 3408241)) (node (node (lf 12013854883) (lf 1117019159478976576) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 6272568601973985820684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023603) (lf 116553870278667)) (node (node (lf 4228259887) (lf 1117012562409291866) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7674593213570546450452) (lf 14698586323) (lf 14698586323)) (lf 3244301) (lf 954848890426392604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749697698054188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282405043) (lf 134703462531080) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 909808494898135060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3490077)) (node (node (lf 10134659219) (lf 1026919678603984948) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 1103492972668338246) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 7674755346455666966554) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 1279039888305635348) (lf 117653516124224) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111747289283) (lf 909820588183601160) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407411962059) (lf 7305793455477668479024) (lf 131407411962059) (lf 131407411962059)) (lf 810733698323546123)) (node (node (lf 12416589991) (lf 1117015860944044104) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301387) (lf 1044912086343516172) (lf 121510062301387) (lf 121510062301387)) (lf 2023639) (lf 119854284357643))) (node (node (node (lf 4630814725) (lf 8265096202707324796972) (lf 4630814725) (lf 4630814725)) (node (lf 103916265447603) (lf 1103496267847827476) (lf 103916265447603) (lf 103916265447603)) (node (lf 15034138836) (lf 792716001010810902) (lf 15034138836) (lf 15034138836)) (lf 3244331)) (node (node (lf 117108525670547) (lf 1035927976698970166) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221082) (lf 792710503452475400) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307766132933) (lf 7674728328156437577760) (lf 130307766132933) (lf 130307766132933)) (lf 3440987)) (node (node (lf 6936696433977169445004) (lf 1026937269984591936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834058006599) (lf 909835981346619400) (lf 47834058006599) (lf 47834058006599)) (node (lf 1957999) (lf 8560172060188781084734) (lf 1957999) (lf 1957999)) (lf 98960341893131)) (node (node (lf 129205167038635) (lf 9150566957436944203852) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 7674755338759085572108) (lf 5436465223) (lf 5436465223)) (lf 1941693) (lf 9150359765465805717532))) (node (node (node (lf 1155085) (lf 9150404814656219037748) (lf 1155085) (lf 1155085)) (node (lf 93696104703966975552176150) (lf 1103496268653133856) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101305051) (lf 7674728322658879438870) (lf 15101305051) (lf 15101305051)) (lf 3506485)) (node (node (lf 117659959222418) (lf 1008906379606097974) (lf 117659959222418) (lf 117659959222418)) (node (lf 1432179870104207406) (lf 765694402843820040) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 135805726941383) (lf 909823886718533668) (lf 135805726941383) (lf 135805726941383)) (lf 3424615)) (node (node (lf 6509830173) (lf 119854284357696) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453641) (lf 6493920523659648335884) (lf 44535120453641) (lf 44535120453641)) (node (lf 974931) (lf 1044943972181196870) (lf 974931) (lf 974931)) (lf 112155286831115)) (node (node (lf 97318390292621) (lf 9150566962934502342742) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 6125039689778361270292) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293443) (lf 954848888547180572))) (node (node (node (lf 647185) (lf 98963563282484) (lf 647185) (lf 647185)) (node (lf 9076653868811560468630) (lf 1103492970789290026) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 8560009910810986151962) (lf 1843297) (lf 1843297)) (lf 3244351)) (node (node (lf 10404368996933625331722) (lf 102262098165818) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13356277955) (lf 828750296124751880) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642313) (lf 7305703380186586021930) (lf 66528037642313) (lf 66528037642313)) (lf 3391859)) (node (node (lf 1017911383730471075) (lf 981896874993221704) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 129207314768067) (lf 7453160222693544607756) (lf 129207314768067) (lf 129207314768067)) (lf 1108019663920054450) (lf 7516782603)) (node (node (lf 4228243495) (lf 1117015860944175200) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 7674638249566820237332) (lf 14430134467) (lf 14430134467)) (lf 3244303) (lf 9150566931048665137180)))) (node (node (node (node (lf 1335443) (lf 9150422824656682041388) (lf 1335443) (lf 1335443)) (node (lf 12550856883) (lf 134705744510984) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672278) (lf 6272586621870053474326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178789)) (node (node (lf 12013723795) (lf 1116991671688364084) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 1103496271471706186) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 909815090625413152) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 88521223397525) (lf 126450682888256) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 882806686598234120) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071986469458690250) (lf 909823888060923952) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1008892084880637963)) (node (node (lf 12349472934) (lf 1117018059967332424) (lf 12349472934) (lf 12349472934)) (node (lf 112713566560397) (lf 7305676342096147333132) (lf 112713566560397) (lf 112713566560397)) (lf 16577650871) (lf 1117015860944044043))) (node (node (node (lf 107762072780933) (lf 8265123224305089069100) (lf 107762072780933) (lf 107762072780933)) (node (lf 1098981675520925874) (lf 1103483073842315286) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16644833492) (lf 6494019608349008805910) (lf 16644833492) (lf 16644833492)) (lf 3440941)) (node (node (lf 117110136348821) (lf 100063074910262) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685107381) (lf 936825693675814920) (lf 12685107381) (lf 12685107381)) (node (lf 1099008066820260036) (lf 8560181050895361425440) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3162463)) (node (node (lf 8117414155484147122316) (lf 1117009263874179136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217785703672605851654) (lf 936859778536783880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943847) (lf 8560199081786545356862) (lf 16040943847) (lf 16040943847)) (lf 98963563118603)) (node (node (lf 128655344107691) (lf 1117004865827897420) (lf 128655344107691) (lf 128655344107691)) (node (lf 6375989323) (lf 6789077440436839301140) (lf 6375989323) (lf 6375989323)) (lf 2015470) (lf 8264952078723155656732))) (node (node (node (lf 80999653353768227677749252) (lf 9150422829054728552500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 134702925594660) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 7674737329858134196246) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 2214780937) (lf 1116992771199991862) (lf 2214780937) (lf 2214780937)) (node (lf 1564855) (lf 891795194289242120) (lf 1564855) (lf 1564855)) (node (lf 9076843046387410583718) (lf 891820483057057828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391851)) (node (node (lf 15100813469) (lf 1053965465221333056) (lf 15100813469) (lf 15100813469)) (node (lf 57729259970569) (lf 7305577262904345001996) (lf 57729259970569) (lf 57729259970569)) (lf 679987) (lf 123151745286155)) (node (node (lf 130304007577741) (lf 1117010363386036310) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097868) (lf 7231844334202947633172) (lf 15034097868) (lf 15034097868)) (lf 3547567) (lf 85769423683612))) (node (node (node (lf 1140957193) (lf 8412670159695316156468) (lf 1140957193) (lf 1140957193)) (node (lf 66524279136309) (lf 1103496269726875696) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304993) (lf 7453250302382673575962) (lf 15101304993) (lf 15101304993)) (lf 3408193)) (node (node (lf 102814874558611) (lf 8265096210403906191418) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 936836688792256520) (lf 13624729795) (lf 13624729795)) (node (lf 16712016103) (lf 7453340383171314171946) (lf 16712016103) (lf 16712016103)) (lf 3539315)) (node (node (lf 55528894275589) (lf 981901273039798344) (lf 55528894275589) (lf 55528894275589)) (node (lf 1053962173263995074) (lf 6272586616372495335436) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 2007221) (lf 1026932871938015243)) (node (node (lf 62125695688749) (lf 9150639028225121796196) (lf 62125695688749) (lf 62125695688749)) (node (lf 8043744303020015894674) (lf 7453340371076686266388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3227927) (lf 8486529180390187106332)))) (node (node (node (node (lf 1089541) (lf 981879282807078956) (lf 1089541) (lf 1089541)) (node (lf 12550824083) (lf 1103473177566429196) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 6789122477532624715798) (lf 16577650887) (lf 16577650887)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 9150422830154240180278) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414162721943142426) (lf 134705744511070) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 7231952427191074488352) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 121506572230797) (lf 954875276826345536) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284410613892) (lf 101161378447368) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071985919098699946) (lf 7674728341350577111096) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94562832187403)) (node (node (lf 15570763952) (lf 1117021358502264904) (lf 15570763952) (lf 15570763952)) (node (lf 121510062301325) (lf 7305703363693911605260) (lf 121510062301325) (lf 121510062301325)) (lf 16712130793) (lf 126451354222603))) (node (node (node (lf 581639) (lf 8634085127377715462188) (lf 581639) (lf 581639)) (node (lf 1098981675520925844) (lf 1103496267982045206) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1558297154224275530) (lf 7231952421693516349462) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801)) (node (node (lf 954862087519248530) (lf 954863184077553718) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685058205) (lf 792714901499052040) (lf 12685058205) (lf 12685058205)) (node (lf 57731273252903) (lf 8560226086891635212320) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 1564833) (lf 1035945568885194816) (lf 1564833) (lf 1564833)) (node (lf 15436669122) (lf 1044949469739221000) (lf 15436669122) (lf 15436669122)) (node (lf 7584211025) (lf 7674755369545411149892) (lf 7584211025) (lf 7584211025)) (lf 1008906378532012043)) (node (node (lf 26941055131685) (lf 9150566961834990714964) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7674521155976508391444) (lf 1712209) (lf 1712209)) (lf 991345) (lf 819740898383806492))) (node (node (node (lf 95118293049477) (lf 963869282075672628) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015642841239) (lf 134705744511012) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 909809594409762838) (lf 14832803997) (lf 14832803997)) (lf 3277113)) (node (node (lf 3825475605) (lf 1008908577555349562) (lf 3825475605) (lf 3825475605)) (node (lf 35737953509409) (lf 1044917583901540360) (lf 35737953509409) (lf 35737953509409)) (node (lf 66527500755045) (lf 7453340380972290916390) (lf 66527500755045) (lf 66527500755045)) (lf 3539307)) (node (node (lf 2885984291) (lf 125351842578496) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8559955859918876213260) (lf 1663051) (lf 1663051)) (lf 2007251) (lf 7516717067)) (node (node (lf 1062952877763674252) (lf 1008926170815397978) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6107603027) (lf 8560009907512451268628) (lf 6107603027) (lf 6107603027)) (lf 3293449) (lf 1116978477548503068))) (node (node (node (lf 3288473609) (lf 963869283820683316) (lf 3288473609) (lf 3288473609)) (node (lf 4362543157) (lf 1103496270263746616) (lf 4362543157) (lf 4362543157)) (node (lf 1859683) (lf 7453277323980437848090) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 120409073868947) (lf 981886980865081402) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 96760244764680) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 8560172049193664806954) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 10846928735012479320070) (lf 981902372551442504) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 7674539165976971395084) (lf 44535388921869) (lf 44535388921869)) (lf 7986798679) (lf 963886874261880843)) (node (node (lf 11216124826914795126800) (lf 134699569741832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 7674728321559367811092) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522841) (lf 1053928082228723740))))))
set_option maxRecDepth 524288 in
private def p24277 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4846d681bd1a6a069431687090bda38043398d328c2f06fc66a43338092377a16cc30505b2336c66c8b0718e630d40f3804b052e023419980ed0c2e326416d86310c5a1c2433682cc8c63079c30246178206012c0f3860519d618b438485ed1011181602581a90bf7057c6604333852e012c0f383328bef023403f8039052e012c0f385f701e233ac168c605019617ec6f682d08c0b119c6f382d08bef012c199c6050dc218c40d380d701a606f464c8dad17c90b66182803d03de0b641248c19187a30e4024829702c206a431687090bda19b41998c5e874f0b6c16643339c02317416682db1bde309216cc1ef007a0b645738c771832012c0b080d71b4a31ac31180d30df22f1c3178dad037a069216cc1ef007a012430b8cf118722c3c53780d719360b6467a80d317d204840188dad00ca14ac0ac847708f616cc1d3823508160312182c305066617dc66d8cd9160e31cc5c981e700960a5c03f80210382069c31686330e121af42f685e900ae040c0838c99101233aa696c1e70599202601c81e71c0233a4339c47b02b117de1248dff18310cce1828dc5060a2024024833319b633645c981e7052e07040d385f38c5a1c2433682d08667012401e81ef0be62c4c6788c3d17420a5c0b0808d00ee00840d4862f0c5a1be438485cd0bee188c2f6800f0196061403a82e70666104425d83451a2517ce0f7803d009217cc30bc29702c206a46ea862e8be730e45878b9903de01fc06d8cf501ae326c010803d0092341c2f9847b0b7634142c28e01052217ac1118707198e185c0ae81c502f117ce68385f303de00f40248159020619cc6fc83b107b23412339c46708ca01d42f58707119e178c0fc80568be702340f7803d00920b3c33786730df21af42fb85f30196119c03a430599be34346428cf7164631245d5803d03ca01240b0807f011a00840e081a51b8e18bc316863309761be438486bd0b9a176c2f685e9001e011403a805b060a0cac6968d6b1a61202670588091b8b31cc63f8b7d18ee00f40f7804703823712404ce0b0092382402481ef101233c461e829702c202346efc0f11193377c0d448099c0e232445488cb03f22024292851d0ac616ea705ce0b18e6092460c4e0b809237fc704ccdb19b230d45c981e7052e02340e080f1034e377e6ef86049bff012401e81ef049230f456c8c3916de01fc14b8161004207040d4862f0c5a18cc37c87090d7a176c2f686410bd2011403a81ff00b60f0c1bd83d518b937b635e867285b30b646f68c3901b62c3a6f6c1ef007a37fc6f64e07889a38162b285ba848b381461a824519b93816124824318851806383860083031be4384861b0c4619040bd818109ba07fa6e8cdd10351380e01e81809c03021c1d880748be317c403a4dbf9b7e016a6ffcdd50cdd1b3626286ef0d99191632280749bfb07ac6d246858e121a12002c03900ea17ac38385d9008a00146d44df9809237e26fdc2dd03f936ce2088db29bf302341248db29bef008402d45f58bea01d26fac0750bd61c1c2ec80449be7104c6d94df18bd601d26d4cda90301379e6f380748ddf1c2c37785589bdf11ec1ec4ded852e0b2a6f5cdcb0c8537a61ce80648c8b19140c14de78be219c637086709b5f003c03a8daf0b95379635e86328cff19d433f4dbf9b7e01d26f1c5ed00e937861f084650881198e38586629bbf1b843184ddd80ae376e31986bd0bd117562ea869e9bb317cc03a46998e161a626ebc20b044d35ee105829c8c5718ac6bd81fc9b8b05846e28da49bab1be43118da49ba7082c1124dc9841637226e8c0751b5e18b26e7c0750c8a36926e6c6f90c45372e37c85da9b6700ec03a8db30195372611281690539198638686609b6b18b46da81fe8bcb1c242f246e98dd207fa6d5c5591b561b026e3c04b007a05846dd8dc5834a18846e1c7090c59191632286229b8300f46dd405980ea01646dfc5eb0e0e178a6dec07b038a07fa2f7c5ef00e919ee37c867a9b7705840c04db980ae07f46dbc5e51b6b1c243204db38bee191637c85ee8ba317443224dad8242196230fcdad0c3d36c6383861e8c071c243014daf8e1217b22fcc5f90dc218926d6c7070bb136ae38686ec8c4f174431346d78e161b5a6d4c62700ea17442f94da582c205fa381c1fd0dd301d431f87070bd5196601880628ba7174c37445d78bae19620b4cda50cc1059e0b381690add17562ea87029b4f03a408746498e16192220ac57f06621052329c70d0ca5369638686469b470f7c1fe4da181920932378c6f10ab1367e305869b8dfe1a6a356c6ad0e1a18226cec5850b71366e06480e49b331acc35f86689b2f1a5c6cac70d0d59364e074829e9b231a5c351c70d0d45363e15782b1043a06d26c6c2270c9e175434f83fc9b17089c6c4c60b0c971bfc3254d8782da06d26c2c5830192105a6c1c3dd07f536060088019063d35fe17b83709afb0bdc1bc4d7b8e0e18fa6bcc2b9056535de19f8593067935d637085f89ae70adc10882369ae302541fb46b78e0e1ada6b7c8290572238a6b6c5850b1a13ea23cc4790b6535a61788d689ad70bbc19f4d69871a0dc26b3c461058216ca6b2c4610b65358e28581b69ac305940d946c38e161b0a6afc4590b6535761b284429ab70fa41f5801c9ab30834163829a9aaf05940c6443f87c210fa1adc33106b5) (q (ReplayFast.packedGroup 6 0xa40af805780ae376c0d2466f809606fc0af80888c2f07fc2e381fc82530ec46754127824e04a42d942f585ea0bcc2b74605827e000a1d3c58f0b6d0cae329864684cb168c14841a78c3618ba001c0030482069c132860484db042433642658006069c1368265173233dc1958cc700f636c431f81e5038a37ea195c1e504820caa196c3df060e0fea007c03d02fe18943138d750bbe37640658411008a003c19782e7067a3402136c1a702c207941328003048209b45be81c1034a0b3e3178dcd0b4909b60b081e504da06a40d2829703822eaa132c1a70006090430281a700060b3c63b8b0f04ca326c1208cf703ca0cac16d866e86570cb40bf426583ca01fc09e826484df10841a14265809209041328c39011a034c5f481211a0e0e9c00c821b04de16542cb83451a020eec6f942cf834e0794001824102c20cac16785a50c42370c30b81a4859f05840f282410b4a18843128dc30ce206a414b8c6b05b60b3a195c1610096079401e82410daa2c8c642807f0b4a18843138dcd1b86177c0d281bd1b5a2fdc04580230b9601140698c490bde0b9c1958d310db7108419e46d5848205840f285a50c42370c0d481a5052e377a336c08b0d8d18166868c7f19e217de0f6829702c20b2e0d4826d8c5e37340bf426584ca159c13641a7800609046398cdf19b2336c14b81ed05962e4c0e085f3034d0b2e6398cdf19b207b414b8cdb0006090458385f719320b6c16586050cd917de63985f70da704f461a408983c60222368c0471b7d1b3e01e8da88c8b00f432246c783da2022362c1ef1bf10cde0f58dc6808b00e4022417f807a05fa02dc04700b50176023805c834b012c0d240ef809203ba078c04901e100fe01f833680af011c02b4367809a0d9a19cc03f0671061601e8184830700f40c140cb8076032a0d4c04b0351069e02581a68d7f1bfc37846bd8dfe1b3a353c6ff0d4d195e37f86568d771bfc36246898e161a222e6c6f90b99186e37c861a8cf31c1c6f8466b8cf219aa328c6790ca118f633c863c8c2319e430845ff8cf217fa359c6bf0d651aae35f86aa8d3f1afc34f468f8d7e1a3a341c6bf0d05183e35f860e8d2b1bac36d468d8dd61b42340c6eb0d1919d637586808cbf1bac36345cf8e1a173a319c70d0da918c633a86e48c5b19d434a462b8d7a1b8a30ec6bd0da5186635e861c8c2b1b8435d46078dc2197a2f6c6e10c29172e38485ca8bd71c2430c45598dee15622f4c6f50ab1176e37985588b9f1bb42ac400f8b9e003a2e6c5cd001d172e2e5800e8b4b00f46fe44b9806637a2259c573096508ee2bb823a847b15dc11e44b18ae612c225bc573097112d62b984b4881f15cc25b43c18aea103a11cc577047108fe2bb823e846f15dc11b42d98ae21692098c5771ae503b617b833c80eb0e842d9400385b2000c66f8d0d027a32a46428cf700922c8c06e807517ed022631581a480eb023c04180cf1a6a185c0b081e5007a069431687090bda01d41dd84211a61000e16c80ed000631fc5898cdb19e22e840f7816100ee04f40988c9c8007079c09e800318e62df463b8c6b008e07040b088c88007079c02485eb00062c3c5cc8c9b00fe008416d81071b71000e01e804903ce0a5c0b080890352033c317862d0c661be438486bd0bb617b42f4860700fe01d41e080030c610f0603f803d009218c401081c1020e01146fb837b07822eb61ea8cb88c632ec41dd84211759181e0f38af51b4a2ad2001c1c1000517ae02481e719b22c1c64c8b93052e01fc0838021038218c2196c15d198d03b616c832d18fe2c4c66d8cf100920a5c01c81ef02c206a431686330e121af42f68607027a327403e807501da2fb404780cf1a2e0eec2108d1281db0124045810501d90cb616c832d18ee33645878049007a04f464d80dd0bd62fa267dc499003917ae047803105b6079c06785eb0e07009466346398a4616ca2f5c07f0842340468383bb00ea1c0c2f581bd0e0e019c2ec8045069e0d2c682839d19f5188e32686138dd618e2196c2d91bba37b401e832d15ce31ac06e8bc7011e033c30980e31901184e648808f05b601fc02581e7074e040c31180750bd61c1c309815508de11c41ec8c8e8c470eec2108c8a874f00c405d865900ca08d46e2432d82c200f402581e7052e06a431687090bda19b419683a7011e033c311807f00ea34b416d8cbb07761084659462383ce2bd459c808300ea0eec2108b2e865b079c0258161052e06a431786f90c46176c2e6803d011620240828af500fe008c6dd800f008a12ec173832d067e32ca1d3c1e70096058414b81a90c5a1c2433683a717b537b602581e7160e31cc64c807f052e03745f2808f019e33ac6f686058e1218b43024ded807217b403a83bb084233926f3c48d0a39377e0df8c709bbb04f416c4dd58a4e16ca098c1070006070c667412f826216c40974db99b7207146634dc58a56076a337c6230df219bc1674181807a18bc0c0862c9193069431687090c8223226d2c07b0382041c00140898112023c4048da5020e04145ac4da5970a04245ed400380960a5c0d486330d7a17a4404800300ad23260f3808305b607f2404c04b052e232407646319bba069a182c049052e07bc0b082490be606a216cc30505b2337c6868c8519ee2c8c624863101ae32a2318c1610092079401e80d317ee) (ReplayFast.packedGroup 6 0x12ec1a146f7807a058418281450666342c37b80dd0e111b9637280e101ba328a372cbdb01c62fca199cbf701ba32a2182c305184a03745de430581a6035c5ed4245825209141828def191d0c16182813f19090c1664883b119e207ac01e804b0492373a173c0d319e10b461f086eb0831091609f80030252060419986e505ce04f440481eb02c200f402582970486091469382d118850b9e0f5813d060a11ec0ac810302420b9a182c19503d6058401e82971a1606a43178dcd060a317c63083bb18aa370425d82051ad606f46268c31004e30f2372c12903020ccc09f86e49013346406d8c488dcb07ac0b0803d009604f43728d331a6a0ec46ec8de5034a06f46d68b0117551b960f58161007a0a5c68581a90c5e3734372870c8667202409f8161027a0ccc04580d318921b1c23d810302b10cce0f58161007a012c5fb8bbd0666303a168c08d05a12eb65fb8c0f180e0eec6854a6794ce310c0708bbc94cf036c0698bf2901304fc4048bf701a604f4624480983d6058401e82971a1606a43178dcd0dca04f4386c70d18b91bc604680d30d8e2fda0c0c12902c2000c5338ae715ea0b2c573818103d6202458386f09673117c2d94b07942207741cf8ac7840a07542d94181966e07ac0b0803d00960604010cde31b860082404c0310de3202455a42cb95ea2b1c5d680d10de20b2a131ccbd196632ec25f8262848707ac0b0824294cf04a457381eb02c200f4025813f027a2c8c56c8b3906670a5c046824905a30b4419945fb8b2216da173cbab05ce3352094ca6718e62c1c01c81291932038c03e80dd01ae33745f28c35011e051466f8ceb0bf60eec67286d38842033c19e825504ba19ce17d866f85f215ba2fdc5fb1a1504a65838a67000604a4040807719d22e4c369866e8253000c58386d317ca00e46398d17172604a467486730206344c0f682e7198104a65838c73007204fc66f8cc102be04a46854d1794ce36b4090813f03ae07540ac8cdf08f233046758ce902be0ec468546d381a61b4a689c13f19bd343615f82369a17012c0f682971ba1187e30f8e0280eb01d414d4cf1827a306266dc1590dfe11e2667c357097232b264ec2f5063d30f625081a683bb075c0ee42cf84820b3a165cb230cda2b1a121c29704860b2a5d6cac7020a2bd25d0c421019d2c6e10782368db70bbc36d4b138b1e16ea580c1c319a92326291851c9013041c1738b008ddb1234258402180420692372c2490b491b5624084a681e310e4078466f97ca18166d68031073e075430241a782be06940d3817a8c0b075c2d9402f817a03140498236804306f41024003800600840178d0b1626038c09f8c9c84c70eec367402f8042000c0178cf5161e038c302425f85ea0c8a044c26304be15ba017c021000600bc640813f175a038c573402f81120084001802f01c6035c0a28c42805f2c6c04182df0cde2c02010c003005e0084678813f1742336c0f58c7f193a041c03c8ccf05cf070c36a4021805e000c37282e711921bb401080d7028a30e202bc20b053500860f281611012008402b4809828a035c5b746ed961e020c0f28ab50382041c36a8b0080af020c08381c100ad0b9e00182e700060224302c13f193500be001802f162604fc64e80d7028a30f2017c003005e2c3c0a28c39027e035c64d43c3825616ca1cfc12d073e0192017c0030c0a23241e1860501060efc3728003005e2024018814501ae343463085a30dda05840f181a5066e18bc25d861b09f6127c618802502f534360a28031077e3434376c1bd00c6019c095812d0dd934360b081e3034a0cdc379862f097612fc2728dcb18aa01146b5802718992fb6177831e9763006c1904bad811231aa1e1c0030c0a0f0c464cae7028a035c60c43c38c0a1b94001802f0106058401e814501ae317461881e3009606fc01281a50de618bc6e18dcb1bc60f0c022480981ba035c0a28bbc8e1b0ec462f46f58ae216ca302c00301120b9e09f8c6a80eb19ac2ac402f80061b9404486f5142200c40418161007a078c0258605166e00bc6ec8de5034a06f40318067025604b403a402f828a2b640468b0102c200f40f1804b037e0cdc0d284bb0c5e2ce41dd8b2f1ad62c9c19f802f05ce1732302c161007a078c02581811bb2379430247078b46066a37bc70718191bd656380d10de3051456c46058de206920c0c3b116710226372816100961bdc03f81810c0a0222312c5850b6d060637b80030c0a09940c08ca284cb036c40441818c0a000c02581e30dca058437b807f11922f6c018803d028a30940468cbb030209042d286210c4a189c3018dc31aea37640d280cb037a119c031810301dd06060188a4d00fe0604095812d04ca019c386807f02c200f40f1804b076237646f286f5034909960b0803d03c6012c0de8061034a370c6f183b117590606018807f02c2078c0318065037a14ac64b81a503b600940c082bd04ca32f2464c0d31013051461242e985d232ca386c07519711c2e22e85b28e1332e41d88cba8e0f0ec460746ff8aee15c414846f98b9e191a37bc60515e907761d0806681132e140e080890b8e1bca0ecc1dd0b5e076237ac1bf192d1bce0f18db503491bc60df8b008ddb28f403a8c5c8dd71aac2f446e58c0a32640018b07028a035c61a45d78bae1562371c39d00cd1b8617783228dab))) (q (ReplayFast.packedGroup 6 0x250c58982d711651f9643b80a501521f9243bc7b9014e21da675c4410d5b1ab40884cbb80aa32ea674c58d0b6d33961f28cdf8b2e15ba114c30b08021a74350865f0ca2129c2aa822899bb0c2c2a8c4830945153e2a785511b19336e22d847c99b30fb422286f308493356185866e999f16bc2d68135026600c40334cc7870a1a3c364432789060c9c2804cc1842a02c411e4cbd8a6212142804cbb822a367c1ff4cb9806601aa659c483094a1b1e36386ca8c3f187c0224c178346032460b4cad814e1bda654c4930a6e147a5b8c2c50b712dae6548b7106fa2daa654c37f0702313a651c58705b1326e29785bc993317a464bc69f07f5324634f85e8991f197c3264c85841202941134c5f8412089a5bcc36106c636ba5bacb6316ea09245bc4c498906129261ec3650a0130e624181a30a0530d62c18da09863160c06480a7082e30966c883fc9833120c0d183650a0d303e1ef8c07815236325fbc22717d319443504be58d2a199a5e3c65f09452ef61f6844c975f198c32a4b7f821604145bf4bad8066019a5d0c16b02da15ba5c2c56f02da0aca591c37306f2114c0624b0f83de17ba583c4ed09d22662580c4e309ce137c4ca4aff87da11a257ac483094d2b9e1bf837d16a92b1e563896b0b7e25a2563c5c3150b171c4fe4a6f8b8e279a27fc5c71161133628f852306e1094627b833e8497092c2a8825085f70bec2db84cd067d003e27f800e94cf13440c64a4d8382070c57f4a439afa35fc51ec5230a311e7e2ca856e8eb7109c18f470d83ae019a384c46100c204e2381c48109491bde1ee83fc818b0fb422340bf818a004405f46f385ee0cfa193c4a30d761b6218ec31d002a0c9a378c033072e0bc418f46e58ac612ca363c651044919f62b5840e8cdf1a6436184a30aa60fea336c69b07f518be107823a8c0b0c5420745f782d2375a2f9c1af1af1173634d8664899f123428b449b88a60db4222447988aa11a607c84468877124400e43c3809201340d283df0d5e0e7e34d83fc873b02d41e043378922123c00e430587ce1112174c2b90b650b9e05b823c859f184c33342cb8156044a14bc63d039509963cf85c70eb5098e330860884bb06bc28c424d835e0ab2122c20b053d0776026804703b9090e026804b034d07761e483868353012402381510221069e2418506834b0f7c22141818d0218320a3c03d0cfa19ec31385ef000e380a094c4530895022e177833c80f300cc0324077804e01fc031c35700890106249851680470fb422240218a42379a007c1bf02be1bca001c00300423364587800f1936038c06e80d719ea2fa461c808f1a0e051467b81ef00fa31dc024803d14de1b4c68083bb0cf217640208351004501063818044801f2c3c020800f14de020403b8d050c0a2e62007cb0f18ee012409f813d19ee331c61c81ef02ba00940468249001d01065878be901a604f461c4023832a3422010c00302520084011807d0102010403b807918d632e45c280631946036c12181471849018e0f58161007a022c018839f03ba29340f58195197a325c1e1806300ca06f41ce81a7094232b2045cc6b060a2f6c0458147828a32a2045c08b149a012c14b86c70352040c052862f0c36173464b8179037a018c00880330da60ba4656407980f2051c0c081a5174e036c12241a59b5a048401881d703aa0564017857508f106060a3813d14cd051e0a38b7d03020b9c5e3414782c2051c0c081a5048b04f45b741a5811a11ec0ac813f02061b1c5d5418183d605846d68121037a075c0ea81a5059e336a0a3c161027a11ec0ac813f02061bc45de866d189101e65d78a97027a31740698c0d1b5a04840eb81d502b211dc2d9402395ce008c01081290006051c0c08af500f22ad40188b06828f008c010814715e906060b082ca80472b9c09e8022828f021459b402382522b6409f81eb02c22c8c14b824904c9008609481eb007a012c0c082450042290c63580e301ba035c6408bc71832023c0a28c910da6322c1dd8dd90c4e11a42d24021848a060409480030042008c0a2824d03d60584025825d01ae28f46218c5f032a318413186cf097e051a131ca3d0776051e0a38c5484bb09340f5816100962934651819504c6051e10283d907aa06f42958475066e2b1c25d8d6b0751008e00181290302091401181eb007a012c0a3808f0876038c24d8d191a6a09746ec86270b4a370412080cf084234c425f81951a6d097654283bd077634e46988421019e0d0c19e825d04aa1334337449b8046051c04785f708d3090406784230b7510ee0f58161007a32a465d82971a160eec0d48cb30c5e37342d2824117410cce012804484cb17cc0d440c7893633ea010c1eb02c200f402580c7049a051413280d70e1a0082132c04b19721c2465185ef1b96065464b8cbd004a0d64022424d81c60992063c02303d6058401e804b028e031c04783331a6632a469a80e3076211c46ec85f10c4e379430a81a9053216946e082410b0209340678655082210842348d3108761304377433382c200f468585f70482033c210833307620eec6a443339aa20ebc6a5426d899a133c2b74023860a1bdc0a286e503d605841998297035218bc6e581951602022c06e802304da1b1c65e8b850206333c0224b0182c207ac1998297035218bc6e6803d060a2eb46e084211013) (q (ReplayFast.packedGroup 6 0x1a462c285ba8cdb0ef4368463d8cda1b6231dc4dd0d8d0bee20f82fa8c6715ec612460d807a2c3a2a5c3bf1c01016e2928df0805300a402d454186a2327a28fc57519c9142626f8b06899f0f7461843ab88a21502167c46107550a5e22a8afe83bb148426741c98a22361a0d4cd0319fa0d2c588418183920604290879b0e6e0a5c023804d009614943958175039606a431d41c983021cdc14b837b00920134023804b0f4214241678b9916fa07246f9852d1726077433382430e920aa45d585bb0b221d040a0824916dd0b3e39b81810f420a5c1bd85ad059e14b40ee860d0cce090c3a4851f0e3606e426683748a3f01240238113015602843c4846986ea0dcc1f382f1078106e61ba837300360bf423481b88a131cdc0c085090f42072414b837b0b5a01240268bad00d2019c018852d03ba199c35882430e92147c3c78443034a0f6c1e087888a3f03e422445098e6e060414b837b059e019c00a8372899b16bc2d684a981f20e1e223856d05650b3e3d081c983920a5a121c049009609120eec04d008e012c34086950712141c181847f090a12d427a82648393013402385290f36090c36e81a98d1e0e24184876e83031cdc0c084cd0392012402585c70eba1d0c2928521041606a4167829e83030a5c026804703020e1c1e385c70e9906060c085210a4a1a4431e85c70353011c025871d0c6a1d620c0c1c9052e1c643ae84a90a9607740c081a88953072414b84a90c661e1a266c1c90b5e16b426680f9088e11242b682b30a1a1422266c29706f613340e485098b8e1d72266c5250a1216dc67485bd0ac6164426682a9027e333a266c265008e012c28f8a430e3e2e745cb84c3099a2e4400d818c8e3f1494033801509991426024804d0096142428580f318ed18de2b382ac8c6b05d40e546338eda013402383c7060e0e1c345869b183d12a60e48297009a011c21686330a4218d429286370e3e0f1c18483870d161aec254471f8b7e1dc231bc4eb09d21dc2254c4a902ea1cb231ac5bf0f3918ce2df87a28a970a5c2d6804d008e012c3c985250a421c943c88175039618dc31a863b0c963654347838906060c2418687830c660f042a580a10f2e0a0c1164633809201341ed83e708861e322a0c0f91bf90726026804b0e420a5c02680470dba1a3c1c383c70b7e07242a08771009a011c36e868f070e0f1c1c481dd0a971da4216876b061a1d9a2a0c5290e3d072602680470096150428286df0dba18f4347854b03911506023804b0c6615040e44633809a011c31d868f0a7e0e1a14bc2970a4e1dec2e3874e852f0a5c023804b0eee14ac29187270f361e6431981c903f21d62319c04d009618d431987218a0a32f42978ce904c90a5e023804b0e421d943bd85230f421cac1218175052e1b7a3b2c52b0ef51c8639087750ee614ac3b247758e42011c0258175039618d431982430eca148c3b647738e421c7a396c5bf0e591ca610b82668e43384c39485250a461c82394ce1309d616fc2e287290a561de43ba877d04861b6435d8cdd085a1dca394c7290e5a1c9412186d90d76337421687229c2713ac023804b02ea072c31b86350d7618cc2548243061616fc2e28e130a461e8c3c3842d0f25384e3b98775085a1df2708c4f71b21152e2a583868e6f1cdc2e3872e9c1f123429084b29c1b15b41354e0b84220adc1574e078a2614e2612c3dd184a381a704c30d15e9381e1ee841893e713ac27284ef13e538061a78de29603137427584e9133526464cb8b01132120f641e830d105d37fe2278dfd87ce111a6fdc497003937e6263833e9bef144c5914df382ca06d2699c2bd1a6537c60d781da9bdb118409c4deb88ba0f022afc55f0ab610926f4c3df07f5379e23a85b29727011c0268b928bab0f7c2ea4de581a631026f1cde306aa0d5c6a64de39a760d6469e4a8786ae2a1a6efc4b11bbb15a41e04ddb95e22bdc1a38af29ba30d1c56d4c9f869a327a02dc1c500b5373e24584b09b8f035c5a34dc5834635626e1c6a10ca208b26e0c8770b3936fe2b68567084917562ea83fa9b772a441aa8a8682c305843674d19897a3462320c1eb1b8117ae2f586409b7314dc2dc4ab7966e0e0455b4caf99560d3c6574d498ae6149c6a44d2d8b3a173c37d4c9f86922ca2634c48b09652e0e2bb8d4896f730fc06b8c9e95c30d2c68f4abb957631a40848b829577042c0828b7a875714ac03083aa955305746964aa7954e2af4551810715752a9e5538aa902122b82553c10b020a2a9a6dac175095136b66d28b18882b120420a458b851a162a6d4c481094536961a783551a3536865628347158536462c282d89aeb14a42d94d738d3e307e05484008d8f1b1c38141ff9bd607fa55cc0d915712b4e0688ad2976f307c07180d701ba2eda60fcc1f17aa036c5d94c1f81a6038460f4d6595b603445644ca781ae329a2c5c58b05b11c2616087089aa319241134d4b81ae03745df4d49857e359269cc4550b6534de0548d311a6b2fa46eb4d338a5219f411b46eb8916135a20ac57f0dd61052698c0a90ded34b60f286ce9a4f0ae41574d1982ba07c47014d17872e344e17883709a1716442dc4d0985763592065c08d0195341e01d8dd89a0b0bfc2b74d018636103a67dc9650a6e25a267bc50f05fe0dca66dc15719b533c634a86b090ef15ec2be85bf0b86) (ReplayFast.packedGroup 6 0x390442d868307f637844504e419152218413a8e409d2f0e7c2b88e9581ee0aec22a8e938a5a16ca70bc5c91c27171449a439f8b92171449a8b9d11660e7c4a78e131bc21da2709c5c50b9224d41cf894f07be1d9448d8e171b1f0a3c709439f8b8a11842e48571173a22cc3b284830b0a03e414b89431b1e160c1ee80a10dee1a5c2e782071caa0e7a4e8c957107e221c0ba8b9d119a340c327869f13620a5c4e88b9113813a2e64883fe92f32bd4184897899fb21cc4918cfd11713a0e7458874845302a411448bd925a21d445e81751d0613ac4bc4e9189d6385a747c9ad0612260a37cc8cf13be22244e9817504120f842c186f91a053a3624188ab128e24ec4ac886312260f842c18175041213ac2e786c11891072622f8211016e0722745c82f125a33f445e4e89841209d47394e8787c23a1610485830d7d38a60738132970b0a3c098439f8576363c1598b85014206841ed839f0c45363e15d8133027e363a311c4830a05072e0ba81cb0c4608b25c2cb851c510da61b4821e9d07340c6478c48996705d465945fd8c9217f2740c2bb05aa0aba73fcce506f139f600d83f69cd7136c2524e1987fe1e3c2a84de1841209d460748a386ca0e1238cc1751a151a0e485881b11460c2c05482750e310d76364868306b91c660ba87188d4f0f8423286a71bc106e61868e1881ef222c07b81b91cd639ee49685c7138539d61048d8d87be3632737c3c7070939ae0dc8b9d1cba39ac7368e331cde39d47344e79927639de2e389d29ceb38ec3b48209060e38e46f486a10ca239ce05482269ce300c40604e6f9366171c4914e6d928e171c4ef4e6b81ee03e422a80c5085d39a648985c71319397615d82111cb9390645488611c82399e1048e658152327a42dc85907f6216a0dcc0f71c6606e42e485c512d224944a7893507f6246a0dcc2bb1c6615cc22a85b308aa03e40dc8448813302640674e638b1a16e2730c52f058a367272fc3ef160d397614782369cb70b642c4842e9cb30b143484e579c9200cc09b4e558a5e1892729c56705b12fde0548bf69ca30fb471a4e4f891612d2726c6fd0b390fee1ef8307078a0d941fd83850d021a72725c3df0881392603381369c8f0f7c6ae4e458026006c18f4e4192220c1c490479f8ae6122c3cf4e37850609fc72040f7857638dc07b87689c6f084417341c985760abc09f813281ef072418d8313111616142018e3701ed390e1f28b0681ef0aec10f801d01ee38a210fc21d043e00720e4c3ab039138fe2be857b114d318e214888a83932e740e4845f1c7e0f040578e33111610a46314e4184ea22d271fcb9d03920fac1f28e3318c7033c1e885c90b8a253c459891b128624940648465078a318a71ec379075107261d581c89c7309d471d41c98576117c2b98e390782072405080af1c6638ec13a8765111638ec348842904120b1406783d1044e191c3298e3d06ea38fa71ecc3513a538e61f483eb07ca38e43b2888b1c660ddc06783d11c7638fc4ac82731c7938fe2e389471246244c49d8365078e032462e4e3d87d60f9406785691366277c4e983650192310c2d184b49c77233c2e388aa8f2f166444541c9842e1e5c1698591055a07242b74e3985a6381271bc573043a12442b74ca389e6328a71ac33d09ad38ce2b985271a1138c627b82d89c5f085c16982ae93eb085c16982ac8d5f13e46c846a78d5e1a9c6c2499393ea13a4277899293eb27d4276899c8e9302943a44e2d829e043a715c4970add38a60da82b29b17082405282751b16044a1c4c6df0dba184434783889c4f00d41904e258b921fd2711c491096538862c9856e9c3f062424b816e871301541c48113060602841e0408381062aa270ec3e11a59386e2e1887a9c33325c2a84e178616337464bcc970d91273e1ef83dd139d38561388e1389b636423bac30d0ee938060c681968cdf02a41fe44cd861a19ba0dcc5ad037213326f8c4a3183f307c3644dcf81fa0b5470284469b2f082437c874c9b0f08242c085ce887712dc25983190875342e10482249a0b16541354bf797ee34c2681c20904e6089267ec20904e605d411244a988aa0aec2544ce585fa341264fc227183e193a618c6510455309636486cb0ca21a7c115855707fd307e34f8400975b0bfc24e4bab8a5e0b142de40ff87ea03fc2234b9d85a62e4e2c885ba97230c346c14b1185ee0dca31bc6370b752c3e05583c2960f163c2b74aff829e1f52521c4e909d6267a1cec45d062e0e7235dc6d90d7615424f6cd99053d222e44585c70b8617244f7488b911617042df8958911725b42e2895a8edf12143b747a38f4617042e188628f47222c2e4886c8f43006400a80c0834f1a540d3479d8b8625a23ccc3ef00391e5e1698d0a8f2705a402b479187fe1e3e34f86c88f13163426c47878376006c1bc4269828209a23c1c6fd0c921a64113855707f91df61f8808f08491dee27c84b68ef313cc6e7439f873e1b62390c5810e411dde6b8856e8eeb0f7c0d28d9707f51dce12281691ba51dc619884c48edf1afc36c85068edb0c2c6c147698ed21dae2e385c911111da643187678b8a21aa3b2c7650b92171c4f6476592ae17144b44075841615fc24080748e9b09cc62f474984ee317a396c319081d1c9e40080ab13951c8635f86d88e3f198c6ac47199b8610020b2c1650375)))) (q (q (ReplayFast.packedGroup 6 0x224e2b885750865223e1a78a92911b224c44684e3111d3b9e040807f14ed08962aa82249dcb0e4c1ea4ee3890236ae6d584a29dc324dc76fc5bf126929ee0f881e514f53b760ae8edb83ca380a006c00d1c053b664bd85bf12f90e5e1cb83249daf15cc2ba86e09dab1fa405487bc9393271c4e584dd13913b4e2e389609da3124c29b85189d9f15d41608b3896e314bc5b84bb180262ec23b8c03100d517ae29484b283fb14dc31241e387da09aa0bcc4e50ee1057e03f81e302be00940df81fd0bd605e2766c5ad0b5e04d2321c1c500f6373430bc6430c2d3b2e29384b69d93117c1e04ec785122c6a762c309094531be2ab8418978b2d5c5ec81071789042e5ef8b5f020e2f2a077c10b021231ba046c08d01dd2ed65d081b295a30e341ea4abf83de19e20a4c20d0539037e06f814895732ed45688abe829305245db8ab915812dde025804916ed3b0e00d801904420bd23fec4bb02ba380a3edc2c10a4a1bd20a3c7db09d61ff201fc48b09e612ca004c147007e002400686ce9d6314847584eb789163ada29ac3bd0a6900ee01d803d049d04a61b681289d83113c2234ebf811e033a6a8c0a91aa13af60558c5e83ff01fc0ff80449ca7172440d46e5851e394c11b85af0dc93aee15b823c9d73029c20046e58dca0b6275bc4f509653ad61b7844487af0e4c1eb4df5807237d2759c1b7036605b428b4bb581ba035c5da4eb1891a14626fec4511bf93abe16285ba9d5b01fc022425d89260972755cd89021d3aa61a58d449d4f034c0688afa86570824195824e9d4b15d42b784050479093615c824c9d473774207425d8a4a0972396c52b0e591e1e28987868ef714a43bd46058a4e181202dc2b900b500a603d80289d43113c0624e9f8a52388a5bcc04d16f13a76227847c9d3700d46c080bc9d3305346cf4e97857a08da74ac0ab1bad3a4e15e85b2863f00d418f44ff89fe2352747cda71b12375a6cfc3df014e0ff46cf8da69d1b00cc01a812e9d0714646b084d89d03122c73cc595031638d2736c1a300ad213e4278e379c6e33c2568c0dd01a22b42728c3df07fd086e18d821a95df00d40604ad3827e04ba0e3c1a3038d2b065db8aef15a62b02676c2bb1b091c1632887050b39330e18983e907812e566768cc3038a2e5268ac5651ca134460d1829a981f0bc400e42fd8416303a135c2fd06e1099e135814504cd337e1078cde962b2c54688834b1a2939a607a8446988f02b400e46e38426085400e421b857e0c4c62342198432086a211c0330dc51076211841d0add086e10d801c994f2b7c2098b34988f02dc72e4b1f963e329c6234e5d998208f4109801c9c8302dc11f45978b2e0fc410d856e8deb116c37a4e3b812602542b74e158a4a16ca44cc20b04122262704c5a31a3d0e1e16081af1c1203e422a83869c1338cc2468525035e14741b882f1081d37ee29282c11b0b116c2d942a7854e18da6aec3f306e5340e1c885b295ab313c56a834f189533f645880c91281224e26f84e911251e762df879c99e30a1413e8848989309fc4b64c3f85de0d0257ac8690ace29be16a85ba909f38dc42749d189061402427c86d04f2213a4e0c4e113f526c61ef83dd1399268e2e185bf104d25e61ef83dd127125c62df896f8b8624d242dc30d10b5255e16a8b12919b0b1458947718a621dc245ec9270b8e26da443c84702ea225a1cec39d1bd121ce1048c0690d30aec16a80f3055d216e185897490170c34405483f987e168c629483d926e171c4e5482f94de2542405c30b12dd200e6788d5c8d4f1a9c112478f892a37ea37cc4970312135a35dc30f07811aae35d86228d070684297850281ef03dc44543fb97d20ffa1cfc583041217a21b4c30d061625ca14bc3dd090632620e4c20904ea2fda07bc1c9052e03dc4a985c713d10cae1958226852f03dc0e485c50b92257a0e4c39f052e39741b481c901ee2e7421483fb107e255c34189c087f710a4241878f07f61aac4018837107a20bc40583df04e60824054854f19311aae21483fb0f1e1da40ba86ab10b61b2c32886f91d05216e70489788d571aac46343fb905a33f44d1887302ea19341fd865f15e91e3e410892310c624b44a381750df30c3470485db8bb61b221cfc3690ae203dc15d839f08be3a4a355c8811d1e05d468186a7991e2bd21cfce5d06d207245ce839f107e255c4e089d10d0726c444388cd13ba0c340ba8d030c9e176e34f8de8873f176c72e81c9173a120c1cf85c70df221022edc57106d23a521fdc30d07f50e7e4108863127624b44558175073d0fee185897086d307243b28b9d1c7639743b483fb0b8e21040ba8d030c9a197c57a83690852270c1858e6886d339743b481c907f6171c4208175173a38ec3b284831cf21be41cf836913850fee0e48b9d1cba1d9441089590bb60a5c21488bd1cda0f7c1fd45db9cba1da40e4882102ea2e7471d876512760e7c49683691d190fee7488912873f082424183dd0b0615642ed86510cbe089470a8c48873b1e3c57a41c98ae203dc15d839f08be16cc296839f0b9217143b28b9d090622cc0e484290ed2250c104858306d2253c23283e10bd21aac6c2436988be03e41f38e8108960e741b441c9839210a407380f912861a9c4a7439f9cba3a5c70b85c9173a0e7c45888691bc225321cfcb9d1cba3a5c70b839f0b92) (q (ReplayFast.packedGroup 6 0x2cc137461987ca0fa473c44b7896a12dc2b585af0479185618684a2862f0c5c6f545f9857a08f22fac2bd1d8d17c600c8015017517be2f780a701521eea2f7c7e7014a21e21b3c36717462e3c0df8b9a81c32004052889681ab03545df8c4501c22b6a06ac0d51592036c5fa40d581aa034c58e40e3963e038c61480db15f1038e07180d915b917b62b98d748a6b124c24684fa83d714ac1ea416183d60582299c0ab1a6a1002284c3130636103472e44c388a612f62bb8e9287a714a420742e7857e0b9a1e6c36d11910ec605c823c872b0aec2ba8b3886f314a475b436786ce33cc0e18cd286cf07140e08cca85d7050c56942cd9322142458089a0856b148c020426f84223aea124c02706aa3bfa100c34f1dfd05fe0ae80251dfe05ec30c85de82ab123420740fd85de37e2078c52503c1021628981ba810309240bf406f8a1e0032022c3950b6500361bc837308a6111a005cd271be60ad2004c5b50a2215ba002caa3000a00245ad800b16ae0d541ac8b5516be35ac263800d16c100160048b5b07622a8c0428b47000a01245a2814105d500160048b5b010201bc1008b4b008a0012042c00916b602040378201169604ec09f8aa3168a2d4c02481ef000902060408aa280df2a8c25d800b16ae021419f86f305de2d645aa804d00dd02161008045169501be0138df4801700245ad800b168604f45a38085075e05045a2804904022d2c01e814516a607bc33c869316ba11c4551834f079a0dec2f8861508da10e421e8b591bea344c0138b5480173c3c0048b5b075e08045a5813b027e2a8c5a28b5d16a6020420986c480132a8c2fc800b168604f45a3807d02822d140248b5d04022d2c0f7800916be00f40718b5107b2168c23784c316ae0eec2f885ed0ce218540ca8b4f05b6055416680e908d9002e06b800a8013002403e800b9bde2d1a004c06f04022d2c0058b57097e0d44004804583de17e2005c201169601bc50d804516b201341b38b530c1a37340058b43027a10845a3833d01c600643698b50801707bc124864502fe12ec0058db30685011617b82011696136c50d86f301da35dc25d8ad116aa009c1ab80450bb236c43208b4d01e235f459183ed01fa060e5d081ba81e3124c28984d480df2d741db8b5900de0d5c5688b5480df3c0c5b0806f16ba0eec5ab80f10bb20edc5ac82f7008a007c0138b5501da0e343ad83d281e336c4300807304022d2c13784bb0c82380c0c18b4d02b6002c0788b4304922d4c09f8dc681e305045a28b5d076e2d6417b851303760de414980f084df2d741db86f316b108061008b47027a04ec09f8aa316862d145ae8b53001a036c0248b6116a2064c0c78b5f169e2d2403f81e7004a09bc6fa83bb076e2d5c5ac84d10de509be1ab835116aa2d5c2688d6a84032a8c06b800d01c601f45a18b6116a205140a08193031e2d4c5a28b5d16be2d245a781e7009200941008b5706a20eec6fa420189a209ba0f8c01b067d003678181f116be00e40068b47027a04ec09f8b43168a2d745a980db1e1a2d445a58f07032a3c2c100400d9e0607c45af80e316a200340c98b4a801b3c0c0f88b5f01ae2d0c0718b510b46130c5ab807d007205145a981f302822d1402485f10c2a376431585ef1b9a19ec5ae84bd0a6a13f400684110a65003600683388a672d745a28435086611bc6ff846d087a2d641bc837505e20fa46f544c38842022c19e843508660be422b83c0897b12ec261826f16ad08060f980490bea1b143188411082614cc4048b5683e308045a581f1097a187c5a180d7168e04ec09f8b4516a601241248f090c89187e0f8813d168e01f436d861e840300e47868f0506ce2d0c5a98141027a2d145a3804900fa038c33c8b510c7e080236dc35106ae2d5c36d8b549e0f06545a785431e0d3c36786813f1e1f2d1c06b8aa29e1b2a8c7868049168a04ec6e34f0d95462d4c0f980db16a2063c0c98b4f16be2d245ae807f0a7a00941de8d071bea18ac1a883570a662d5c5aa84bb1ad53c2e03f8b4e9e130204783cdef16b508060c78b4f05b614f41004f05954607cc2fccb5306cf04fc0a28b4705d7035c5a14185875a0bac1b340cb849206142fc80ca9e070ef45ae43b187622d72780c0251dff02040224efb810e15241e741618096058230fc4bd1df60004003861e985f17dc6bd4bb785420b040d9441f883e106c2b74b6985722eda5b2cb65038606fc5b44b6596ca07046174e69926e1f64055886c88ab11547344b7b96f6038c06d8c2095cf2b9c5ff4efd9dfa30341c08b5a9dfb0e0c1be8b58872f00cc2b98575072d030e01a80c2872f0bc41cb4efb83e200121c9c39316213b5e23d84369af300cc76b4bb79af2050c1564ac1869632c206fcbb71582037c55e80d515993be61a7834716593bde009801b064530f62428c3c9deb0f947104de387be029c1fe4d678a7216da5f0c35906ae2ffa5e2c1c303822f8255dc52b1acd2abe1f08d86955b136c1a88de295572aec5e24a4d955a293455581bf155d3bce26d858a9617102c1914afd8cc235ea556caad15fa0714585443b8a4e10ea778c01b00320882258c52709613a161f083651d0a1b642804ddd88ba0c546ee86049c5716347154d018a523402777c1af05723bb603281de9dd70af40ed488f942e223c54d4a5b869e296a774c5bf10d5) (ReplayFast.packedGroup 6 0x15b41734615861a307c30a458981560f741868e8a8a670f84074880288e713842408ec485cb0b043ec85c71001013e160804f10f611cc2998e25009e21ec062853308e60b9415c8589120a09fc0528d1513c116262e484728a6711cc2e480c5009e0b0415c82bd0852162423982e50ef61fb44dd88fd130609fc669853313b11dee214877b0f8e23dc0558159017e09fc0a68bd5051a22646c6477b8ef61f8c054827f15f91dee07480a504fe33c2239c2e50f7e21ec02780c505820ae423988df128e1f4c4ad89550b1210a449683df01561dec4a984f903eb07d416c477b8902244c270830b16a20ffa239c0c505820b943df887b08e625443e8894b085224ac3bd89491222120405584e1061637c23bdc473018a0ae4160887b12a210a4495858911ba1f4417285338ef613e418182d904e214ca239c87b08e617144b644738b8a11cc214893488e70b9416082b90b8a1f5c2e280ab1b461a5c3508d950c2223840748da708e6392a172c04f05820af417287a310c605343db47a3829e054c3d842e58f46013c06282bd05820ae421482e50b9221543db887511010b963d882e510a121d66cf88748f7f1efc027888a82d31d340b4814891f317341ff48859c2624b23dfcbcb11f21efc442804f19be02942c989bf09ee10a416c81f5125926fe4df8d179bae193c307814f1b4d26fe2c989be99bf22143df8bcb11f2337c2c984f705b209c468acdd70c9e183c0a68da69a13171c4674cdf8f7e029447c4bcb809e0ae45e585c912052f2e46f85c511c1240e2e3890291f3013c15e82b911f221542e48850937f09c471848f98f7e013c06282bd11f2218c214814f05c923e615e804f0f7e221421485c91d3221d2442c7bf0b26013c06282bd057213dc1bc842905b209c444288f9137e172447e49bf937e2f2c66985c913052f2e2e489d8937f17244dd4885857a0ae446e886112222214669892a920317144a748f98b9222023dfc0c505821efc3e8804f0b921fb23dfc87b009e0b043df88f90db61fd23dfc2b9057a0b04027887b0f7e17243e387b70fea38e421482fd0fc523e615e82c110f617243dfc7d90db61efc3d88de108521f3a442c37912911c163828dd690f7013c3cb4857805236dc6de47a3809e0af43d147e98a6e01023e5c13f162503be0778b89020a2e023e2c7d7014a21aa3dec0e9179519de0a687e6850303a474a8d8905010b964308d9f10b907d61388afc809f1f14213842b018a0af415c87bd0f961fa42c785bb058a02ac2e180c5057209fc0a688571202375c323864f0c921984307867700ae045417281a1009e07d40ec485784fe02ac2e182b915fa1fbe2e389088fd309fc0a680a50b8623e474789be8f97386c3e585c310ad1f2e2e18e9911091ef63e2842b05820af43e585c30f791f2e15e842b0582337c3e28427018a0ae43e585c30fd11f2e3e585c30fdd1f2e43d85c30f9521ee57e85c310f52bf669a8da28f8b109c21580c505820af415c81bd15fa1f4466f87cf0f8a0bf43d84afd88562bf4679cee910d92bf62138afd19e624ac46d858f0b760a0c05280e9058a30ba679c5bf129e02ac6d186970cc2238410580e9119a0a7257ec4270856254449b887b1ade368c2c785bb01d21a5c1628afc99e3375c0a68eaa90f73b5405380a510f50526163814898572f7c7538c2a99bf337c3de82850f61337e141827f0fb1334e1858532818b16c40624ccb89f217aa062c0c51977163c61bc1430b7530b666c8141018927ce4f9844a96c3026c08049ad87960f1c4d64aa395462d82040c1ef010130a61a68ef897cb15d477a4bc78ad22f1a0c2c37d03092dde1ac8f00898714ac26143b1857a0ec235dc45d0d750c1622883048ddb148437646e5808e2dda153c4f90dc90a8e15182a6978f0fcc68a4ba38aee337a5cdc28319e10be617782f907812e3e2b28e0c96cf36b46904b5d8902137c5ae4b6584f20b1c5ad4b6181ee2d7e2958d0886bb3b14184835c96bb2d446c14b5b841a30d23b6cb510ed92d662c88e2f042e0b4c1344b57814238a25aac48b0c092d4e29582e896a32f1c34e4af98902138426244a5861a0f740538cba850302ac087427b894a323c57c427784ee21ac44b827b109909de13b88b30502235a13bc27304ee25b25a7c59104cd2d362058878961700d4585480990122d945b34b4b851202fa5a4c48b1c412d1e064824e968b053c5a1c0c90bf92ce60d8816e963f00d42058d8101812be6105822a84c703a40a682c71b4e098c0a4480386ca200c2804ad381d20522551c5231a1105562908154934b0fb424d422582ea1b0c3248225094904a61e6856902510da61b4897b0612269250dc0a501521f3a2acc4810afe1562363c4df0d8d27ce222810093e32ca41bf8b2693832dac6264991857e1bd243cc0350f420c8a404c04f16ca30b40e28c368f3319cc19e475b8026005c05e443b802e006c722843b0645097e01a825e8db713dc2c546d38b1a16ea362cebf028a2c4a349c135006204ca33ec30d1c31025604a87988cf7140c5f2829a8cf30a3c74b4671866e0f4a032c03100c917f6052827501ca17f462f46458ce60d02284c5ad0b62142433e823c8c83147468b81de859b0b344f9864109da139c4f8464193e627e424f89f3138118fe00d81b28c630cdc25a462b8a4a06bc15c81de8c3f))) (q (q (ReplayFast.packedGroup 6 0xa76074820d053a199434d8de2853708345c1842b0a46243c48c85830906068c35f86650db20a6c73085028eeb171c45082d70d21176e145820f1a1914fe2b882bd0a56357c29f8a9e8aa317244c6453f8a5615c415e8d5f064f171440542998b021afa0d3c48306ca0f7c18687751722326434e8299034d01d61b283268013377c6ec8dbd00ea002446c850b86ca0c346f4869d0d2a39544e84009801226742e3891880eb25d403a8ed8852b03ac6d7407580ea26842e1891a80eb262c004831d132e0c3403a899306ca0dd42a283d51a7d01d6186807506ca1544193853f198d01d62df899e8013377c004890d130a00262ed81fd1b7a0c340048989130e128c364869f17221f7a004cdbd061a01d400485db03fa039c14a8999123637a434e86970cbe19846d481490a150a566de830d0bb607f414a40758bb607f403a88e48bb733c44ba8ed9059a265c2ed830d13120b744cc480b8b8e244a2edc8ed061a128c2ed898a801327640fe8ddf11b2276400483db1b7a0c344058a99130e325c251480b9b7a276454c89888a2b005c73e407591d601d44734009801207f46ef88d9001236f41868515131226641ef84811bd21a7434b865f1b52136c6c8858b051e22dc6c3886e8a2b00246de830d0a2a31f44c347df92fe10ac2e289828a2b002454c8dbc80eb0c34474851511dd0026678897500123b6427d82cd063a265c1868c891b4e1f7c03a880a8fbf23bc4d080e90fba170422d898c80eb03a42e285bf131e116c3ef4009801201d42b8858506e20bfc2b7820703fa377c4bb88d8930b171c4bd49779bb20f7c6de830d12ee26642408c991bd2160434e88b70cbe3bcc6d44977861a0a5203accf10012369c76c807509f60b3418e83df1b6623bc4d08999132a0da42bc8481191233fc14c8daa91db16fc4cd480b861a145647685db094501d628a8ed909f60b3418e83df1b6626844cc899506d22d742408579151626046d58207160d002600480751bbe32a45d0898512ee26244c3880b18fb128c36485c50d3e260c2158d8312fd2e866548dbd11b22a66186829511de266454c8a9f931a172448d4a9989020f7c2158de913021a7434b857f0cbe173c6d4820d0a17136c2c588b6852b0f7c6c6850b0b8a171c489891708560a52285cd8f0b8e245c16ec5db1b510a5626e8db90b8e082c42c4075801225d46548a98801306840048d2f052a15c42c28d9d1742142c28881b30b6615bc25e804f039a0b041038ddf063a37646de8a9f00ea23641ef830d1bc223bc48d80e905ba31f26f0cde109ba36e26f0c5c7122d36e62408dab0b8e15fc487429592ea00246d382951a5f16346dc4295863a0b3427d89971db20f7c1868d2f191236cc47789a113320a542bc8ee29b6716fc2e3891c8013068416280091b6615c42c28bb50a4a12f43f485b3009e01d46efc9730b8e242a03ac0751bb326246e3c5c7122101d66de807511b325ec2c4c5c7121901d61ef80750b8e23bc4cc886f130215fc240820b0b1101d646c8859122e01d44874dbd932a36de2e389149b6700244ba8db3036605ac6db8a999532369a6dbce2b0b4e1fa254cc31d059a13ec54c4db392ea14943f48da7063a3b6427d82cd132e0c3464480e91b5b23bc6c6c5c711b1002600485a70a4a2ed42c685851ada36344bac9750b7e25ca6c6cd8d1b4f26244c5c5bf13153636166831d1533291442d8a991a8316fc4bd4a99861a265a522cd471a8210f46444997932e16fc4ca4009863a2a640d98eb302d614dc004857114892a660d68a990ae216cc5db8a9f8f9a171c3ee4a99863a36342ae85170a6e291616684fb1532291454f8a8b087a261440589769b1b06b42d98bb705ca170c3e64d7d997205526bbc2bb1a712fa65f48b908c7705d431d497d8286112242dc97d10b6265a6bac3f31d6a00726b7c1431bf934d6063856e84bb14dc12e4c2d886612a62c78c2c88f312a423c81ab07e5349e2c686d30b6e0b14297829b0aaa140a678c53719d104e609d8138988f02cc62349f193e22ac266fc34b19c505e6242817899a7308c11e4cd1816e0b9c2b68ec8999315d4653c4570b6531761a58cb48edb0c2c240876c985310e41b84c238ada0f025e5c5291d9d2f1616080610a5607825d9c0b7057e3b242b68238959b2b341a58c22971b03645784b878ace16ea5b5c4810c29128e24084dd09451fd65b587f48a97152c59f8ea91a992df65da851c96d71714400454b8a9630a459a48f391e623941e488ee91e70f141e588f2948703240be824e93ef051434841658a4e0c5422e8dde813b0274724410782ca37cc15081e0820b0414084810717b904160028105170d23c648484eb11e1264e4c989f7148627f23dcc4eb0f712d4602a800493eb149c63449e1929e2564232894293b3276448d85bf123927662e189c18b8e26824dfc047009a2df24ddc9610b8e27e23bac3650ee924161f0892a91fb15bc1f9c3f507e6007247bc8d712da0b1c4844899829a2eca440c5c30b7e249243dcb6b13822dbc1c18c5c879f0ecc2a183ce90eb101c6b840c38186103a341c4f90b1516e62d782d313ea1a0c2dc4855874601e2428cca7168121166648b8d03823342385c5750e150986130818c908716b428e47e380aa2dca3e3cbc500091efe422884709ba210a3dbc143025d1e8e15e823e8ef7) (ReplayFast.packedGroup 6 0x20d40be80c9065523ee4d4857500aa02946c580e71bfa1634213867b02fa0cac06488fb01d22732521cc3708a926a61048575190a163421386470cf626a43298a4291ab2354407884d113a1f0410581a3014a089c32686470d2a19846934ab7891612c2556c31304261ca22a0caad0a822c941a98b3092eb25d41bc8ab71a822adc277896e956f2adc55a4b83814e00125aec57316b7149c6af4ab78f2e136c4ba84ef1c9e31a42938d810b86268c55b897509b631a429385ad1687055c1c14ab7924a32e43eb80550fae029c002803501792ad62cc89d8953313b427788ec93e30b042f649ed8b8623824d0c5990865244e2df8912933b0dc401049979c7602f2375c48b0dd60bbc71a498f932e25d44c7899c933f067c12b819a933b16446b3499b884e1e5a4ccc539074d12c618a84b0932f25d426d818b06f22656102819a931f136c707498b8a5207824c4c4db096a12dc4c3c48f09221ca24c2c4030add0a662c882989307113c2d9497f87ca109228dceb30a35112e1f3845113e60244225497d9ab615ba488c57507ce15ba394c0b9122109a662280d71639002e10b872904d2002a3dbc05f0f6d25de2e1896492eb242c276800892e7024408049178b86250a48ac5c310d50a0e142828310d5244e2e187d6922302c400e490b8b7e23b62e1895e91d70f7c1fd8dd689b30b0403084610269110622c84d88083110402048e5841a068c47248e9829a17f2473c2090d8d23961b283e101d227b422146ad8d5a110a46cc5230e1520ae2f883729017027c18b801c871b0e3411a8dea87070f5423e437f827e16f21bec87b1032036c405838306fe0df45d243839a3a0e0c5d3481993e22adc1be83831569202e5d48d250702347a3efce9d07220c1209cc5390b7904de09c81368f9b14e4312400993b200242168775864e2a7a3a5c537036d1b460a284248cf7135c71a86199de21e622edc5690c3116e60a1813f099a336c1d08ecc8aa31d6c11e4413829a2d0a12ecbfb1802104c5dc422b85a62c4a004c8d90aa2246c1938551123627640048af50bb621643e680ab122a15c4004825d08b210ac5a9890f103234c40ba869d0d42197c328822d045609c42aa8e6b1b2109762ed80bf10b21f34055891500120c74485830d0b721a7432f84a3122e19ec48c825d0a6e2064602853b1b6919ee2858911089e373a2edcb85001116e675c87cc8aa315442ed89d90ae200242e389950fba16e443780ab0cf611645a9842b105626040ba86bf9a6209fc6e1467b8bb6171c00489d90b7226541b486bf0fba21bc05583dd07fe1a84328874d173a22da2dcc7dd132a16142b882b7029a029c33d8d5f0856148c4c0899d0dee120c34e86a10d2a17fc2dc88b704f2366a33dc7dd132a25cc33d86bf8856260233dc14d0422129433c882a8aa3171c2a845e98932397a2edcaf50011162663085a31885136629584bc88ab3b046ae844888a71a5c10685ce888303b426c428b89061a7c10685830bd104a6588844c821f0fb422a400991b2002454f8327001311044ec800908a61894297842b1b7a0a2c094891b130216243ee814d014e1bdc34e86a10d2a184408780e708920d7c1b689d1133916264ec80090b0a1104229891b1b22136c2dd82c50ae236b455d85db105621bc105827f02ea32cc6e4899d01ce14fe1b68448825327641458d91001236b42208dbd085614fc2c285bb058a18942c484c30b8e216469886970cc235ec02b84f701ce068409485388b1316142dd82c50c4a14bc2e3881905ae0a0445089190537083433d429985ae16ea145c9d90b0a00242dd82c5088210ac6d682710536246c4c0828b0fba1afc2c4428b84e2029c69b86f710de1a5c1458653053222da14dc9d9088236b414d8dbc8cf7120c0d1867a8d7f16142edc5bb08a62e0c0a18cdb0722112214dc42b053614fc13885850b760b142e387cd1a6e029c42c86f705161a5c450865316b50a6e215829b0a7f171c487429b8ae22aec13883dd0b8e206469b885905160a6c450444193b236b46de844112f60da448d855112e616142dd842b058a26041ee8b910d3a1a5c32f8653053222dc29f84db1b2209c414585899a6e21ba29fc1b91b521f7a266c3d519b511066de89d900120c9c2158589089e1a44312852f0b8e242c487830d17221a7432f86950946245c0fe891913a20d7c4be4299841a09e461a428188a60db424d84490aca30da13dc4cd1c9907d632a8c3483db09f4726417789263a0a004c8d913b2161400484db1b5a363c0f6898902ee21ba0f6cd8f1b8e136c2c285c710b205de05481f4801327640048dad053205dc0f68995123620ac4378175041602a413f827b196612043ef41ed9b6e171c40c885902ea02a413d8483090224640fe891682ef37642b88abb053205dc48d886f05021f720bbc2990ae236f41ef852b037a0dec29f80e90b8e0c9c3a588591abe082c055804f121e34c46cf86970d42052c6ca86610c22194422082451af60b2c115846703da05dc368453f8ae22aec2e387cc850309fc0a68280853314fc6ec83df1b7a1dd448d882b0bb622dc10686bf133a148c5c187dd01d2052433281fd1332120414c46bf858e083424181a31ab219ec332852f0d7e0e9c2c189808bb7176c74c87dc8fbf26740fe89988eeb0f7c3ba85c7064e206414d87cd1cb2)) (q (ReplayFast.packedGroup 6 0x1a146d885dd0b4a06a40c28b0d19f2010c10040e387aa2e4206dc0db048e11c4071424799c6313c1238e0881b72dec57840d98e16036c06c4239867608e45f282130ddd2e4618e8b04967710f459d4b15997e0d3c65b4ad59856037406b8bc0908b2b544228ddb01a22e42422c0d3108a2c525c8cda115912b9e77e8ae717f92c565eb834b17b1211606e80d717720d2c5dd415f949a21141aa834f1a1e33e40af8cd6908b293458a81a902be21125c6c019064517e628485f896cf32c459680d718a52b7e7538ade8fc703243f14b0b819220221f4c56d07d21ca411e4ae18992065a56acad515c22d9a06ccddb161603645b3cdd115ad2c260aa8c0f0041265e01a8996960700d41914373871e0dca2a5c54b160502f600c8015017900be017823e960b15040044b0396122c0c1a38b048a97152c1aa834f19c1152e66f8ce68a8315042a540db81b62b8456a4b0b971a2b52570c3550696315a385cb6716162b8458e42ab82ba0aac76d44958a4e1c2a11cc56b092a125c394823886bb0f1c1ae4b838616307c66e4b4393d6274c198898c961736941a38b1695ff00d4585801901792ad66998ab5047d26fe60f84a2930f029c4b1c4dd16d525062c3828f1c61147e19b82190a3d06e640f881d07be06e2196c93512362494196894e9233050c2de48fb8b6216bc75145f99986334c18d8e5c899f25e426743d3890636aa10ec50907a617e4661831b0dc506ae10e81ab16d122c618680749043053c410426d84da1092380c14d0ce109ee49a827b124915f618986e2816b377430280af816a02bc19b402b805607b62e185bf116500ae0f680e5133200aa13ec91f06ca24aa0f6c5c3065615f45cd859d0dfa19240f685bf10d61f1462f41ed8b8600ac0f680e5133107b65cd832b0afa09f437e86990c9200ac380810f03da368c2df80a910d507b60f688608e0300ac3cb84271dbd1bee2cc85ff9b0a222a2a9c8db0346207213ec8ed0b3907b61048e7280570cac01585790b8607b44588cfd12c6250413e859d0e021bec34686530d46246419885ff08320b142a98c9b098907b62df81ed0b7e170c459832b005615e42ce86fb0d46194c380868d0b7e170c2cc89d912ca250c1988485098a2eac2ff487583b6355c0cb47f38c0a261c6ee46718fae054c3f943d3857a330433883d30ad60ec23eac7d5029a2bfc4a943cf810e0f3a037c56900dd086e10d8cd08fe3159c47d46bb84ea3212179c2f310e9190e02489be88770fa435d42ff824a102405f42ab83ca190a151c2ab05450896009843a80df0bfc03741798a4a3bba051c57f02f100ae2e185bf116603945cd832b0b8638fc2ce86fd0c921bec2df84bb10d6082468582270f3a1d7c01589428077170c2df895f044a268a015c02b0ca6082401d80a28fab1f540a987f0922b16fc48a4ab5806a00ba54cc4f51c9d27d627a89f49487351c6a7834b168126a60dd81de8c6715b4118863288970dcc225499b8b3225f66af888a91f715b447d432585ea00d419249698b1a25f2476c5bf03d9101e2b782f5080e0c7a072c58d01ca13d463485af0a4e16b424584b50b3223b4375818908663304189831b003923b63cb87cb070515ee2b6823a81cb0394107859505120a160c5826683db09f414240e58b7e07b44cd857b15ea16fc0f6899b0976170c4b7895f116625a44a187d704fa03922bdc57b065623b44b785c3116625a44a188e104fa120c1ee820d1a59266e3cb81ed0b1a16fc4d485c3116609f4098899a93531e5c2df81ed0b1a09c44cd82b7042209bc66080b90f1f1e3c752499b8af60cac48285c312be22cc4b488e11286253c241820d1c3925f63c7897c83db16fc1958009133621dc4b785c312be22cc66a81ec93130afc7204285850a22ca4bbc4951cbd25d6213888a8daf15b4319c6bb0c650c3e36b830f176524161f388fb986e3b02377c729047d18ce1098729062e1b8a2ffc0c918de30d22e5c2d50da5133e482892889133a741f1c13f0b7502762d6856f1c7602721ddc18911f5028e0518653019230d4127815d03de380c31085cb09120f8c2e7424b8caa0f84377416192be137c4b240e58b1a029c37b80c9099e1a7434b86a10c660eec34a86530bfe33a42dd80e50a5e0b140a5862302c2092a47dc1ab02dd23562978ce88af715ec2be88c49187082444e47ff81e6382a3e4c5690ad6158c04f859b828a16ea2bcc5790b351b5e15f8d0d047e02cc37145518426154233dc4d10335166e2bd857d118513be02a8b8289cf02ac64f432b956a139c2778977156a0cac1bc8a98875714ac385432b86561e5c2778975131e166426d8a9909162adc21386d70cf6170c2cd8969124a250c2c683ab0f9203241ba894f05220d9462180cf012e21a23e4c2bb04223a9236bc4db12ea2a6455b87970656109c245898f09de166433d85c30b3625a449289430b1a032436b894f06ea0d943e48211056e3a923e4c2910f8a310c75f8bf28daf115c521467b8b8622ca195c9750f2e115c27784ed09b623b455b867b16860caa33dc48b09b62624634831b062616bc72e86e30e5206240db816e8657136c4ba898f09da13bc4768ab709161e5c43b859904ee170c43588d50aea082419587ff0f5a1f240d1858d084e19ec3f5817d0192093c32a86630dae349a195c57511f602942c684270cf6) (ReplayFast.packedGroup 6 0xdbe1b787d681cb166444580450bea00ac29282bd01ca08dc3f887a300ca077c0d08213026226bc26d88ed104917ce2f981190c5525760c78ba681cb01142fa85770056149415e86fb008a17d4015895d01ca27b60bc80310c5503963cb80450bea15dc0158525057a260c4ae827101ca01940ef81a102c220924d2cca71115257602282bd047a09bc07285f50f2e15ac138802b0b321fc44ae81a1059a20924aec5251dda147400a837082c3170c0b045ed95722f4c57680d31839039602285f500560af40aa8e0f01ca0c4418c86e31d2e06544c583a30bd91f5e2dd865b828611322e6c5bf0fae173413d40e5808a17d40158155057a03944ae80350a4a196c2cc85770bfe00ba4aec0450bea00ac7078155057a06544c58ba7035a146474d812d825a17b2072c0450bea00ac707852502aa0af42bb87a3032a1bec072427b8b860cb2072c2bd00f2262a022c27b008a2c2c0724045853201123ffc6591c79145e3f98432810b15dc10782890c5e05542468591080d011613d8577005605542908e0f091a021418883190dc61ffc15b813104de064c59c801d012238ec15785b5008a145a3ffc27b010a35243ff48e181d22dd23ffc27b00560554042831106321b8c3f9848d0b3215dc3ff823b132e208e2c784328fff09ec0158155010a0c4418c86e31c1e12342bb827103261ffc58383f1092e0684015827b134a206e70784db10491ffe13d80850fe62682042c27b0056123470781550aee0214108813104de064c01a8b390a32360474d8c9d181e15e60ee85b50ffd14661898728810b09ec015848d02aa16642bb80850a12078e722848d036600840f18d13160e1fc421b45098aee15f4721408584f600ac0aa8509043639146c0808501661dda042c15504363914290848d010a0dae0d98518810b15dc15f823d0ace15b45be82f1010a34e41b5450984f600ac2bc852102aa15dc28482351d3610342d9450984f600ac7078579032609c426d81550b3210cc2be831b0a12206c24b81a1104620966e086fd0cc61f5e2df85c303da13544a787d7041a364a411c3e7086a27cc76085131231206e13d802b0b3205547078579032a35f42198313002e206c0d9899c9037005c5b181b30b7e268c2e181ed101203244a146ef8ada159c5be82f10fe20dc204ac035091a39146c080950ddd1e262c78577047608fc2b680c51a262df22bcc27b005605542bc857d081608ea3bbc1b3161115e6015827b02aa39142d241b98b622c6a0afc15f1036208c0dc882487d312743bb415382a62ee2133c591018e15bc13381871ab509ee14c827b07d204c2180c40b06860c02271c28117b109ee476802b19e209ea26ac5bf13d909ee3cb802b04f6109c2bc82810f1109ee13d84d5121509ee015827b121505860b084e909c62572339c3e50aee08c405880b917650fa63cb82890ce600ac5f283e911c2242a1f4c211056e15dc2c6849317420fa42b748e191c209c42e185bf124a25940b086c39b821bf4361847300112f96339828911c209c42bcc42717b215e44854bd988ae0f9c223813b17af0f5474e4579805633c42bc4bb3818e2c1a470c28911c200ac2cc857712df0adc5dd888a91c31e5c144802b0ce609c42138281056a1e2648585798b8615e42df88e08af315e42df88b3129e25940b08943041a0f842408d2c856b148c2c68537056a03b40bb4673851200ac2cc8673121609c43c4802b04f716fc43b85c304f633c40b0478984e213562df802b09fa25bc2e1878909b6137c0b08cfb0b1a13523c4cdc10dfa3354004467384de242c5ec8577056e222c5dd827117ae02cc05680c7042215dc2c68537176619cc3c4819309a52f665ec826e81ff113c07f8d7497b3222c5ec844f19e230b25ecc90b0aee222c05e827104222f642bb82b717762f5e2e18bd697b3163429b8493074e1dda5ebc5bf10ee058413d4bbb8a46357a5dcc14d0f552b9e156816d036928f6379830490f7031c48848439bb632bc1aa8c5c836b06d41564497891a05bc58443bb892e0eea1b5c36b06e2210a26ac493147a358426a481995ce2064069887a855b0ab40a182b29767311c5d0c49317412ea609f847c974f149477540f1857a03c25d2c80901a629325d0c18916712da610881af16d12e46484880111ae272c14e89e6938f271c4f289070ff63a644b04add98a22b741a58c5895bf379c1c8844495b3313462a834b15b12b5656a8adf15950dae15f836b006604da5b5c45d0c712bfe2058afe923b270448e457d863615f25b1c1411bf92c36611823a961713d47074ae1840a065a566cacd184118fe45a8829161625121b5c13706d6019a24cc5770c71080624c863f040126d60ef812d0979269e570819e91eb23d44d389c6935f06340ce49a7860e0c2c4da48f586120c2c4d346ef82aa14846078b7c8033006437740ff889e03fa464c205033d1f8646b80c913ad1b46102868589f6067a1cec30b0739197630387e08cb72ab411b44a586861292303c8f5117626bc131892686d70844371863f06d5006600c845106de27ca2eec141028a0aba2d2c2051c01152e02a80e916c512961ba8300850f0a1c423436b8ad608043714287936e272c40089f9094a275a123c5670ada1b42100c36b119106a64db89f913f62dac4e54185861a272a021c70b0a960a1c32e865b0c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b415e80350aee329c23481ab055a06340e8819a88d30a242448009051e0b3401a840708d20114050837f1d7e19740d4830908162d9a1bfc53906fd12260968469006a17ac2b18d6688d30a24203812d057a00d414780450aee222c4f680a106d6383c2928ca70df5101e09682bd051e08f420387f10869101e09682bd047a159c6b3828f025a09bc0228289057a08f401a85770a4a222c2b585eb194e101a228c44f0276115202ac0a7000a103402a860687d720a43ec88b5124e2514471895111ca25aa180caab06a22a9a173c5b512d904b60968388850f171c400814d050d098e41487d9124e13bc49b412d851e15dc096823504c6122409680b9016200d4205863084c70a3c44584e30aee0a240968235194e00d470780b9016208c4034828f008a098c15680c7036214343948d5b0601098e050897306d611440d484dd0b8e259a0d4c7fb12c2234c4f28263120d04b628c845705ce0fac1478289025a146417385770a5a329c15b804503520f064fe89b711ae275c423880113ce239448441a98aee146409682e70a5a329c15b8045051e06a42e387d912d6259c493894512a2238c24185310a650b9e271812d051e0b34144803500d20a3c02282e7136e25b43f088471002053402a8b89027a2dca173c12d006a01a4173826f008a0a3c11e8b6108a10b9e1448045051e00d42d782b705ce0f0461b84518b8e20a43ec892712a2238c074805517010f0622b85650ac60f04689851c85cf0b9c2cd85c710521f6445a89270fc62512173c4570aca0f045d881b283530a3c0228ed2825b00d425b857d006a12dc18d8313051e08f42d78e23096615a42b1859b086a06a402dc09f003900d6022828f09b600d402d823108a20b9c2a5403580b6114401a8235032a04b44c54451851e13ec02d8035046a0654032898a86ef1c7c32a403586ee00d44cc437786ee0e26147843286ef0a2402d8ebf006a0a3c02280b706ee28f421a891d060a0d7c1f38ec101ce11443b884690bf220a43ec896b12ce249c1c48cbc8bf31dc42e38469936e27ec3f089d7108e200402a833116d90dde02d828f006a08d42bb8489051e10d402d82350aee329c2578289006a016c11a80b704620114147819501423afc3b88469036a006c1a083770c3e27042e385f88c3f20a43ec88b512d6249c4a2895100aa03241b28b6e8bf327f44db89e70fc20d9456c44898a5a2692234c36b036e122202dc05b057a08f4109826f006a065414781bb1dd614a427d405b851e222c02d8035051e26642198577194e115c29684af19a5016e1378035051e08bc445819300b6266421943eb88d20c1202dc4fb0b6223ec2558cc30636016c0d4857907d6027a2bcc5b1027a0e0a0d4c5b102760e0a02dc1b702de007201ac28f006a0af402d85250aee17fa02dc05b032a00d45d381ad0351087605080f18df60daa02dc035057a08f402d87f1051e03c4147843681e3087427d405b8512065401a8579051e03c402d8045080d15e62bb8035057a14946538519851e222a078c035032a03c403c815487ef2c4c21941a98c7e055428c8e9a81cb138c4454035806a0844072861f05ce06a41fb828f04220b9c02287c904dd06a6022828f09b600d413780a10422039417381930c3e02b40638b39188e1ebc0aa82f10af1039601a826f0142136c147804501ca02f418f81a901421bea18fc31f02a9039601a821101ca09bc15681b10e5217e431fc28f09f517e618981548a9702843d7410188b6222a01ac035051e040427d436b900224241b5896c880f078c2e387d90a9625820f1c8f717210406072857702aa12340808231080d04060aa828f0aee17e40f18432806b0a3c02280e509b6159c11e80a1020202e401a81550f5d12262e3863e820303942b3823d051e01140c98101016e02b424487c98142136c3d7c1a90df7171c2dac96112ce249c4b189368913055424b8e450365040614781010a4213ea206c829102e20443d7826310750dae46b826313cd04060728567047a0a3c2bb85b309f605542068e9a81cb039415b828f002604040d98eb109f5040608080e500220adc15f8577051e16bc2d882350b6a0314009822f03660dac2b483e70a3a01a401b8ad1091210c21b5c56f19ee27ca080c0e5057e0adc00985af0ac60114144828f032a16c42da836b00d204022dac53507c9152e4b38927130e24da1f2c015002606cc135c3710a390396072822f051e09ac1f2853512210f96117828f0a9509ae072859b01ca30dc11a822f0b5e15dc13585e906e20f9428e8569013e031a1f2c26b051e0adc072822f0aee2ed41f2854b89f60fde2bb8c9d02a909ae0728c37046a08bc2d7857707ee152c2b7826b0a39152e3e480c687ef0a3c27d82b70366005c2bb8bb500360fdc2018154888f16c448c844682031594223844502820402072c2bf00d60a242c78565046a0afc15b85b10326065414780451ada05542198cc3086a0394760844516c62464080c58f1c0e18fc08085c7108d040640485c70fc103964ce80e503ba16f46b48ba881cb163c2da81b3002e033c08080e5108e171c41440e5917a03942e3880113ce1f842a5890881cb1f6445a88e312a201544704045808a17d40158cf10aee01142fa802b0a4a0af44cd80450bea00ac29282bd01ca15dc37d40e3884e02f427d833f01c5) (q (ReplayFast.packedGroup 6 0x15dc4cc8b1305022eec1628143046a2e442e382cd09f61f644718951005e1ef204ac069010a0a2400180450862116461681e3138e171c45a896711c624dc4bc802f08a216042408452810b25d40018435010a15dc14083e7060a0dfc3ef8e9d071a329a042c045051201a4004808512c222d44b3894511c625442c0848101920cc410682d0810b171c4fd89d7121227e446b89e709022d942c1820d049501a601a80030fe60a240228043886e116458984a9058a2e442e387d9116a238c49b829d12a100d628b8002805f1f640538936800700d4098802f00060afc01a80430bea3a5c3d18567042606ec0c68197136a075c2dd813f02863b32021c003057e3b1c00182bf006a06d411b402f805e021400182bf006a010c2fa8e970f4614944c48213012a0a9c6c889f707a2002443a84bd136a043c0c681cf024a0e9c3c3831d09b6006c03483690166172406d88b281670df44d940698b8e03c2021c003057e3b1c01780950006010c0878cbb006a02cc2c782bf0aee08dc2b6856b042606343e580690b5a03945be40f18b8a04b4240895480d316cc0348134808700d4021800281cb0dc417b80e3848e1a4204ac085111500be042802f085d021600182bf1d8e000c01a845b0aee0afc6c28043016608dc2b38213186e063403483e3026901a6386819680870afc11f402f800600d44c44003806a04c4001401991ea216a001c0350032000c74b802f0fe2010c034888a808715b42c785bb06de0cfc123402f803226640018525006a3a5c00c87a3005e010c04280e31115021621584630979010e01a8214805f08c421480e48007006401a8577044600bc0018043054e36442148009063a136c1e881b7010a083c0dc84a9012a1dc43ad80bd093a2e8c20f841d171e08740c8815e812b00d431780858086006401a842901e21d6c2d2406993ee01a2021c02f1115000e1198019006a000c0628b1a800700d4119820f003200bc042888b085215dc2f4833f0c5e1d6c0d9831d00120f4412084fd0b1e01141118c37012a0dc4348821d04c2010c0014233846600bc44580f113ee025605e833f005e056401a8019012a0c7400483d101b104b62e2812d124508760ac821d108503c601a80f0812b163c2bb848d0a42055404a8788846700bc6318018846312342848154805f00644cc80191626050c750858f07c600d42158427070616b42d888c90a6a0f94017421d85c21c2a0c2c185136d006e00d85c70b9227a20c3c5c5125a24ec3b689548037254c2e2895e803300643e6888b00362f64219401b806a006c0ac821d041e16441188233054e0d0c5a783d10b760024217840b030e098406c42338036222a118c0350c5e087600d842f043a3afc00d8159006a222c153834307a2002420580d8843b00d43d180f1836a08ea00dc21d0b0a00d400d800904660c741a189f707c603c406c421d8466006c00c80350aee08741078591169e061c11880bd07d108c610e80350c5d08760228233003608740228233003200d43d1823103c508ce01a842d003608cc0728e96846700640228299085a0152118c5c707d5085615e8ab48037006c153843280ab0fac2e383c08037006401a801b016202e419b80550ada2ab425286e280ab02e40588337046e16bc205840e8037115c01a823b0afa2c3200cc01b041e00d402a8215003202f418f85770ad6159c4cb80cf07c60d1400483d501b106d610985a480ab006402a842e83572674178802080ab006c2b38035047e16c40b740198036085410780cf042615b401a80550fe200640ac823301bd015600d820f042600d42bb818d00aa08cc20485b30a4a2b82072c20f042613ec4d74055803615ac2b3856d006a1e8c2bb823f0b5e16c45be8d131619006e00d80e500aa1614217844f02df0f8c1c1405581ca00d40b78055008a028417380351d2e0a1a0b7c1551d3608ea072c01b00aa02c405c887b0b0a039200dc299003504b61ae830916f503c623a83828037006c02a80bd008a00d4050831f01e2161421783e3046e16c41c1401b80aa00d42bb80b10172099c02a80b9016215dc00d8585018f101469a401b80aa04b401a8237016202e4063803509f626bc2d7801b04d6355c0ce412d80aa102c0aa4055847600d601a8999025900d602a8035042209bc2f989ec806b04b42c78577006a0fb40b78231160e0e9c2dd8cf70cb505be02a82bd047a0a3c01a80ad8fe2222a01ac055025a15dc0d582310bd200d411880b3015a311c06381ad12ba05ba01ac045006a0a3c144812d035619cc11880a10aee0dac707858f064a1b141f185c712c2259c4938937061a13745b341ab825a00d41478e0f0b1e166c1f182cd15a901560968055133104a65738e430eb606d202ac045051e00d409680550ce6383c166854a80ab09bc02a40698b1e0fb42dd8425028604a202ac28f111604b42c7857716260f8c0a18055057e333c6c24055851200d40348045051e04b458981ab084e050c750820500aa02843ad840d06d606a40d985c706ce13744b3405584c6171c4008055139506ae7078998825b04b40d580b7071111464a286f7126d06ae14781ab1115101e6a58d64835704b415f845b047a159c61b83e3026504b6147888b035604b42bb82bd130614942288bd683570a3c445828f035610ca0e8c5c706d506ae14484070462) (ReplayFast.packedGroup 6 0x3ec24b405b8006166471b801900561234680817902aa0c4c4ce81a11035006602d80030056055429085730b3200641888319043e0b0c4be40198006166471b801900b602dc2cc8dc10dfa1a642df80ad04f500662b9802b00b612340aa831b0626087c2cc86050032222a02dc5991116000c02d80bd0b322d741618957086502f6015815500b60c0c00180b7005612342b985990b7e09dc6e086fd0d3202f458383ed04f502f62e189431b0624d205cc52102aa12347228d8107ca1dda02dc599111615cc0158521194e123405c85991c1e05543028cb906360c4c00180b70806102c5cd82910af2370437e864900b6267407f8b39032216fc05e8b95174a1f1a05ec8070f5a1d24407405b83620a9402d40b9800616642b982c3005614844d240b789b6383c19540b385a616ea058c1ad0c81019628a816680ab370437e86990b8616fc19640458b7e2592020c4930081010e0d0803586be0082017c457198500662b585210dde0552001c003128200bc108803510d2006201ac577000600bc108805512ee0adc01a82b3177a37dc1d3403580aa15dc017821107da02c40014019805e084402a82b700861774445800301660de42bb802f042225dc1dd8729008a2da415b82ad03420e9c032852f08820f6c0048019006a264c4dd84eb0c4618f44e54035855a06844dd80350d562a12059c02f04220adc2bb800319e204a2058c14100cb163413683a680ab10cc2bb8003005e084402180b9016225a42028e2a808709bc017c0031282010c144820f0006062c68280cd005d010e017804300aa031c06284370006164c11c8b6312fd015602180bd00aa3a5c445800304260af40178577162633c40dd813f088202dc0324055911602f4050802f000601142bb83a71626109c678852f058a04fc0a1805501b20afc05940d983a2038a05ec0430f4600bc00183a71626081411d8247098e13440cc4043808600bc06380bd086d031e58981431d4102f64ba802e8087222c001802f0aee0e9c58984270a5e14dc162813f0286010c11a80b70aa206ec05e844100cb01940ef85ad070502f602280a106d601542e380e2816f2c4c059c5b91b0901560018eb713ea2a646678e9a808700bc589813f058a000c1d385370a5e109c0228043047a091c263833b09a21b8c4ca837908821edc00489bb00322e4427585c70069010e0178b13058a000c1d385370a5e109c02285af057e0af475b80e30b8e2e42017c0031282222c02180030b2a083c0178284808700bc0218055061e10ca02ac4330006010c22082b50b1a241461b81b70b36000c15a802f008a01a405980a106d610342e387d9116a01544a240b3800615dc21d857b0dae031a02ac95112d603a460b4043800600bc022805506f233c402180b3131202f2021c003005e015474b8cf10f4602841bc80450fe202dc4dd80690086171c3ec892712a225ac267893701d2120c33e853b1005010e4eb89cb030a0f7402140b7808a00bc02a8e970fe2000c1bc87a30142081c15e8577194e06a41b58525001213ac32e83090b8e22d44a2895112d6160c1f083d280ab000c2bb8cf10166015415f8d850a5a086c2194055808a000c6788054805f00bc44540758bae2d92017c02f00ea10cc15f85771b0a000c2c680b719a20e941f18dec80eb01d444540bd937602f42e3890911ae275c4fe89cb030a08342c18296817b22d4493894511c625444b589370b06069a017c88b005e08bc1038289000601142bb87f100ea27d45dd8633107a078c4e389cf0b8e1f6445a894512d6160c06d8cac80eb10cc001858d08ae05ba01ac92712a201d44b5402f9116000c2c6802f120a10ca017c045017a000c1448441056a00d406c883d03c6271c4e785c7116a2514471802f12d60a2c22840db8906324206cc0bd01b20a24001858d07c615dc22082b50f3200d400480450b361b4c67482c50a5e036c071c82912c222d4471829b12d5036e2e388010fc2053456640d98006163461b859b0aee0bd42058403018f38ac40540bd8866000c1448045017a0af42c68cc107621e3a05eccf100aa02ce227845502861b4a01ac0030b1a15dc5858eb713ea122c54c85af0ade0bd411e838908960bca001c0350166000c23082bf018d02ce0598b85006902ce01a80b3051e10a406d89f7017a0a9c57f842b02b200246c883a707b237e406c40db806a1f3401a828f0f4602cc001823b04020cfc07140b3806a0a3c09880030166118415f8035018f15dc31c87cc816700d43e68299000600d414782a71b22136c00480b3057a19e41d584c30882081c00d80c7099e061c4a189e1082a2592063c6250a5e171c2e489eb119e270c5a184810b0226c436640b3800615dc0598bbb16d610ba059c003040200d414781b5006a16142bb80db085e02cc05880b9018d036e2d880350b0a000c29182a70aee10b414080b304be35c432c856f0752143c31240b3806a0a3c11d409587da2c1a01ac095006a0b5409c40958aee000c4b78035806a266404a8432806b000c01a8461057e126204ac003006a0afc05b877b08760c5c72e408581920cc46204035800615dc01a82bd0109010e4e588f9008501a63f788e28087200448488f711ae2b4c4f34035853200d403486d0806b000c02287f3008600d2042c52b12f901a6445809500d202141448003008a))) (q (ReplayFast.packedGroup 6 0x3b0448c82bd01ca359c2278565088a000c41540e5857e3a7422780e50aca156c760811b15be0f52170ca9306962a2a072c2bf1d3a359c07283d485a3061c054898f13910b3e0ec82c2858f286c3d842bf827604fc7028ec0857b0a0429c42b7958232da159ccb719620d2c57d42ad8c0a0062153cec31c4d0a962c2882284ab095406742a195e60a760688ad68537133c2e742418662090214bc35117f5010e0748042852b15cc5a4428f8006213211fc4b1062a02ba09ac3531585019e09a869300cd046611f80bb800608c2018c0310122046405d428b866a121c2624187911a061a144cb65175e3712033c3a103d6019a143c2c11c2909b61e2826c850b0bdc588839316460dcc1c88178811f023c131427b800602fa136c3c901ed09ae21c8d12842328c42d941b18ae22a8a0bfc703191e374a082c37904da383c08287cd042209aa082c5730a5209b476582111c1e3a7c0d88379037a127c2d98b5d07320e8c0ef89a9020a1a0c21b4105800602fc0ac818d135e0a4408285ef04662f345ee8bcf157a2f7c1ac817e820b171c05f81590d2235ac15485c5064e04143e9426d89f209b424684ab000615cc13d8b5b0a52123c1bc845904d612442b18299031a0a444828e3d03aa065a13dc4f904f6013c21a427b89f2125421b42778b8e275a137c727112d09b630284f90ae6222c5ad826b809e10ca0d8c2c10361010e74a86471b2a19840d28043048906460c8896682ef029435d814f02ed00d60d080350885099e3e180ab1181027e2b4856b013d098e2058aee8483090406485a304c30d0c126813d1d7e32dc60580dd166909362d18c5a8497107c3224187830e2242123c599131e0a4211bc237048e0d441a68af6848f32d41ac8af2847f09c46c8423d81ee000c11e82990b8e09d4450423d8b8e216207bc0f713b102f63c98dd680f314a42468387035e055405e83cd00f103de11e891b01ee25ec11f88b704e608242c285c91d122634323842b0ca608e40faceaf186903de11f88b703ea23bc004842d0852263411c8b450fba0e545e5852101ed07d654f891b053222dc163800310de09cc105842b085a08e40fa897a847f1a0c004423d800621ba11cc239121d08ee0528d168473171c4c04237962a2bea11ac4bb055507d66a881f4846719c40a7870112b108c614c884e842f085c1a4835715e508be0ba86d4843b186419e421b871e340a10cc13f0d21085e655835115e108560088b8c84272f7457b80d3184d04165538105069e2aaa0d6c1ad0681015602a8211862a3b2a107cddd00a906c62b981b0820b0414636810516fe2f22071c5910ae612ac07142018ae22aea0ccc2830331078e34085d3071607142a641d189ea3a020dcc1c319dd06d625580ae836311846ea41779b1204520afc53702ed002e0af800a835b17c417c41ab81d235ea0d4c5f10875069e2e38862833b1e442514139861604e20cccc49112d06462e389fa830f225c26e889482730cc42bf8d830d3a1a3409c85b682f303b404583a882bf085c169824c80171644169800a827314bc57c413186160c2448f40f5808a03d401585231d9e00ac678804500561e5c07a81570006148c2cc8061058211843848135012205043d08aef059e0cfc219855f1bcd03d6015859919e2000c148849f0da10396230836d01ea1122058cdd716ae35ea022c0031736000c015804509d2137c2e18cf112c901160f6891504120114015852309fa166407289130b7e170c4458459016215d446c82e9134605d4363896519f63b441508e628163170c2df80b1126904b610588c2808b0064022890a8253013c161404581b60112092c30d07fd01062c8853703160102022c003024a2e740224125808a263c072410f887235fa022c0030b3238dc02284bb005613f42e185bf19f633a2022c8810032058408785c30089043e00c86c281ff14dc1d340fb81521afa044c49f011103c6009863081b3012414a40c789d61db2062c1af0c6d02e60ba88e681130c2400440239de2339200cc01900aa008c2ca848b0ae613d40c58a990dd6165c063402380aa006401182710111008e00c80550b2a122c05b8b0b1d6e13d40c58a990b5a1bac26b8b110045022627a818b0339015606d879700320364044800308b627c45ce8591016e370437e86630b760b142df879d0b8613544d18e6d10d5008e01180548113036400c85730b3214840aa848d0b22361415d82c101c61644246857301722e4c21983ed0112031206cc00301b2006400180b7173a03962df85c310ee135443587c50e09038e18d83130432261206dc00301b316fc14140cd8b7e244c2e18935016221aa057c569015e3b22063c31b0626147a061ce3b018503162278cd88033166444584cd003102c6055854f0f061672056c5d50b39025605583fb1d79016e43e80e90f6900660158521091a055402d8eb71ad60c4400c872d0ae602b404a858f009e02c400e83f1084a025c58340bd857206bc32040ad879a06b41f9849a812b016c01581550b320c54219405b8056055400c805b00f305e4019862a80b7016c2b9802b091a01e40aa8e45000636041108095134101e600c802b02aa06ac0d7802b02aa06ac02d81a10b99016e0158e0f09ea00ac00c805b0f2e0f9c2468d010a42383c0aa857313061fc47608305088e381c03c81d90322) (q (ReplayFast.packedGroup 6 0xc003857100020124026804b023e056405f81690f0239ec3a88151018e029411d8bc317a22f6c3a282a3035e39fa0b4cb0f00e301c43c6411f8222000408f412782d21c42088c05f085a017c024804d0222182c304864b1b2a198409381a508860f84215877e824f017c001800700021c543aa87350f02090c05587470e9a0ae439e828d16b10446001800700020124023812702221c5439a82cb0f01049e0008049008e1c4439782cb0ea104460008049008e049c0a68110824f000c38782f30e2501b62e3871a800f001c00180370ed61cba003c04702d6001c0bb800702d610e40248047049a01b4327860f024e044a036c1270e99001e0368037000e02345ce873e800f01b40038b9d0b921ce20b5c001006e047e38b80010b921c42036c00100da047c01b81698b921c5a08fc06d023e012400180370236049c0b482990e7d049e01b8003014a046a08fc5c900d90476001873080db10e40008049049a1c44001872f048619a430781cc8003000402fc7630b8e1e9a000c27f0006000415d857100be117c036405f8006047402f85c902361e341798e7a823b000c00085710239017e000857100be1d54001811d830235da02fc00100061cbc0c0839505e61d42000c0010092012c02f80610d22189408e8c7b027e319c372804900960f5c1028c7918ea11c43ab872503f21e5208ec513036d017e001857102f6017c0008003009201340258c77036e04740c0851a823b0134024804b18ee00040d9816d02d63584639817b0ae2358c3a58127040a31ac63f811d05be320413285850ae20124026824b0b46322c25f8c92823b1d7c2e2875680bf047408f806c8003000402f817b80c2190a02fc00100be1b94030c1430d21017e030805f0f0e1892030c1b100020134023804b00c22e6432182a90d2101b60c085b280c3017c0008375035e03cc372405f85820a3a000c2c10ae2000c13a8001000609e403082c10ae20124026804b00be117c7678e1503a60dd463b405f8092013402f878d011a39ec08d81a51b32090a02fc06d00be01c62e4875480bf0124026805f034901b62e4875080bf017c2e4872e80bf1ad43358243000f17243a1400184f2018416081bd00da001c00080710092013402582b100be0dd463b81cf05ea31c463f849f02f6186c30b42f584f2017c17a801a80bf017c23c42f585820ac4030857100920134025837518ee074c767812705e90ac60d782d505610bd6024804d00960dd463b8c6b039e31fc171874f0eaa1d44285875c84f3047c160857104f216ca13fc2f504fd0c1601b837485eb0b04001830484ff000c216842b060a0aec17a827f0e610bd639b80c701520f0c17a80370e8d09fe024804b0ea21dfc391874504fe090c3b9866502ea195c3c28b650d061cea182c1810de90be617c860b0c961a6c18280ab07fa155c0638226860b32b439942f98092011c053811285eb17dc12142f381520f0a147c5711a7209e6001818084eb060469c424d8eaa00dc3ab41398aea10da063c0c7027209d413c8766818f046409c82750176046c215827909f208f4126886b10ca217c21680c710b9093608c813904ea02ec27b827910cd04e609c80bb051e09fc08c829909ee22ba09cc0bb051e093413f8119053213e4456811904fe13e411e813908560a64453842d018e229209cc42b05322344462859f085a04e445f424d851e09fc14c829104990a3e14c88490b8e0a3a109c40704250ba62148974813328ac2d940978132025c2b7403d807a2afa167c39b07a106a60d487fe857f0f8c23e42b38b92274a148c5c511650a2e2e389ea82a7054c41087a8850b171408d428180060a4203dc48b00f509ee2e28e7a84c3116c4f84217842e0aca12ac57f051501a626a8068849b0a6471c4097812e0952078c01701e1086e48a8896813b16bc04e41f3815603a47578c2e839b029471641c789e6393a0d3c105003102ce2c280b28237069c44441098a4200fa03dc58709e61bac25a405989ca0cc4130402d82ea120c10581a31ba61dcc353864d0c8e00b430986950cc218d40e385030a0e015c03d8109070207cc1dc8058820f30e45b88d108207304c1aa8c0281cb168c5fa408d9206237a01bc0e50da635bc07286d3023600dc1f6843280ef1f9427585ee80bb171c50d403781ca10b42b886d30b1a113c10c8e9d02860f5476084490ad215b47728ad1043601741028abb0882073470f80bf006d017607282191d3a113c369814308922b441ea83910ef200242b8821b1dca3b041fa837b19e20a140a28dcf085a33a42378439020e09ec0818201132206dc060801f134e168c1268217011a2b74404807700ba2db41a88aa480ef179c2f18dcb0d6e11ac236832f18962b5c03b8c3a811b035c526828100ba178c300808d056f2b8c1a48ae485032ac41a48ab2849b0d9c12686b90c06179402e8b81011a2dca126ca4308d611b4428832f056e035c126427b81ca1b4c678842d089e373c0a18ec10892086474e83d507223b942b8821b04f6041e0a2821905d60af45e38003020e0b3a072c0e50d220afc2278e9d05021f32173c5c70bdd00de01b88fc857b168c06f4147857a051c3fb42bd89c213943fc4281828614fc1ea40e58532000c14882bf01ca113c6168b6301bd039615f8e9d01ca0a041ea411b82863b02072cd670aca) (ReplayFast.packedGroup 6 0x16ac2d38577142e294406e80d70422023c52040b78aee031a04cc205053216a42d585710aea169c2bb80b7027e050c0a280f502320a0409c8a4b146e11f41ea80d109b2026207ac0b7028a04fc0ca8571017628dc50480d7149502de36980b70ae215cc27d4099817e026205bc5730ae22c4c16682d7016d036e2ba807081732a6c50b8009111e35ac1aa8a8a8013000c4ec800901ee171c11e877510b21a0c450842b085a082411c8bf7016502b60bb89c481570aec07982b080e316644458299015601c422d89f10b3200ac6788287015a13ec05bc0bb05022a02056c45b005633c44f8816080e316fc056803700e102b62df80ad053202ac4b88003122a00ac07f83df016e036c05c40b7800616640cc8915025a301a056c299005616fc4b880b701ea000c2cc819910ee055418180ac81eb25c414c80f5121502de0018915053200ac67880b7017103d62cc8003122a066448b80f50b86268c0f6892517d21c6206dc5730a4233b2066c5bf00e102ae055898f01b60332055c0db000600dc2df85c3122a07b448989710156253a066c0030199016e425885f10a6016c0a440b9921616fc2e189a303da0a0c05c896482f71a8c3298209155e032412784c1083105de2e380b280cb01940c640c5818a15020b4c52716aa117410783150351029e3d980a710e1054670b8e7a826324fc2e389d4815702ac73a405580aa06d415640b3816624c409886db1dc102ce059892f026224d42df8683126d02ce7708e550006217449a84dd090204c42e28e7b006e24342158929099e0cc42bf86cd041602cc46d413182d21f3c442813112620544497848112e224dc4528581000600dc42e82090d7610ac14d864682d322940a8892f12e224dc0b48af511b60834098893102da24d4001820110ba18ec40e4169910a04c44988151125e12044b88937121a229448f84730d82000c215803710ba24a4557892a82a325c449b8935121a04c449884e5114a13e46c8816902ee24a2098cee1126a09ec0a88587126a13dc09882d882a324d41bc800310ba161c0a88177885609ea0a8c8a5126a24a42178151143605aa0b6c003018d05462c2859b12520324001885d0412207401b80c7121a05ac0b686470d0e1c6449784f91c1e24cc0a88e33123e0dd413e85891cde139418181c71261054627c8e0f0b0a0f8c0a881b718360374567416d8006031c3298e59186905ae1048003018e317c323865303e905a62088240826305a44978003018e16142158929051a22942cd80c9121a13ac486800310ba24bc2d18c3302ea2074100831d026220fa0b4c003125e21742e280bf143639ec48684eb02d210ac14689290b0a22942cd80c9178105a649780030b8a39ec42e8037010a1f3c14684f7114a24c435d84810c8e2abc215892882a3154c499414f84262b5411b8359069a0a74562412786a20d24595403b80762452061c8170b7e205201ec57301850006000803c805b000401640838002020a08fc001155104760008d0682270004306411180021b3a086c0010dd10236479808c806b19846ca80e9006a0912062c5a30e15025e0c1851503750216005894880b3171c02c80971196000c441842b085a27340e489bc80b3002c34189e2801702140628003110604346ec8059137a0c2c08882291cca05d4105883911fe0a340054111818a02140018883021a376402c89bd0616399c465410d853209cc46540c58b8e021602c80c5129e376427580031256218440f830b02ea36d43658651053222a46858271010903164a7805900c60314105820911ba02cc45440c59bb224ac18584eb010a09c405484e70fa217145c189470fb62532042cdd912560c2c6c884f71296128c6b986c880c7000c4304059818a016421680030509016600180c71bb201646c88429053227dc27b834300c624e445480851295018e2e380c480b310a406280631bb210b414680c509d601642d1810d0192171c454410d9bb20f2c2c2859b07b2319202ccdd9085a0a342c2859b018a13ac4a388c7019223a42d187ed00b204340d88201056a023441b828913b904364d683d118c9016646380c900b2276a031c42900c503162168097929e17244ef40718b86253a036c2b90189018e2e3893880bf0aec37a404d83820714662404b898e13ea013c02700c5012637f8096808f000c1fc888b105e37a41ef869d0d421a7c34086950ca20e141df8047043627f40cc80490a0214bc1d385b713ae16441cf88d68093000c10d8555044e336c1374047905e37a434e8681070a0efc34a888b0006171c436896b008e155466d87d90176139a023ccbd0a0223540c84007973a0a02000c0010b8600042df875e8003013400180c7000e1c74397804b008e000405281cb0eb2017c024860b0c961aec341873880930134001872f008e000405280490225013602680070b8e1caa026c5c7009a17243ca404d809a000c000805f0092011c025814d018e02942e381cb021a182c32586bb0e821a0c3cd404d8006000402f842b05f210b43984001800201b43884007800204440938111000e01c4088805f023a10a40248047009a1d5c3a9846507c2053c675404d8222017c08e84290092013402385c90f160f840a686ac823b04440018007000201240268047023e1cd4397870f023604741ef81510d59047e088805f0b0a)))) (q (q (ReplayFast.packedGroup 6 0x19da0b5c003085a02fc56a413182da000c42f894302d602cc054813102ed05ae0b58943085a05de2e2893a82d7250c2df894482630fe401b84cf001601c44a280091cea229c36d8683026224f44a1830b0339059e01b800a804b00942ff4065804a0192090c0251bf5008e0128022812f009404b411f804a0a9a08ec0250439045e0128e148227009431c409d804a027207ec0251abd03de0128b5281eb00945af40db804a1e62069c02504bd0346012841e819b009476140b9804a2ed205bc0251939028e0128e3a813300946f34063804a059a02cc0250add012e2c18b46808b00942d9403b804a2a8a015c5c300e2000c012800912161e5c022802b1bf613b43cb84271c7e166405d859d00761bf2018c0251575002e02c809900b2012c005894f0012028c1e389210a4e00c401f894a806301640258009006222a421589390192160c21684cf01660cc420c86a50c923a2403140a380120164025800b129e02dc4a584e5006222a42c0842b085a24e426780c90662106435486750d1a0d6c051830302aa253205bc04b00b2002c01888a909e6000c08c842d0856218405984cf10e5002e02c800b129100c602580590061026648089468017002c025408789ca0022042c0a902d5016602c804a80e70f1c004404b819a20ba018c683010900a673d80a9023500960048031004a012c04c85730ae215d40148a13140a01cc506819b140613ec0ae84bb1db60aac31489ff0cfe35e41cb8a0f14220ebc17680b6810710442194073809600a45098347141e0d4c50b85730ae213ec2638a19076612ec0188087004a281408f8a02805300c4012804b0ae615c42ba8577005229a40418a89069603dc5488a9b09f612ec0c08a5d147e0aac51180d301ae01cc5174083809600a40418a9106a215cc2b8804b153613ec25d80831522009453480310aea297476e82ab0c52288c33f8397152e0bb41da80b78866104419c408380960094534803105de35e419f8a23046a2972014c031004a15cc2ba8355069e0d640148a6b14c6299418e8d7901fa0dec50f8a5314da07a42a18856805300c41aa8025009602642b985710aea066c27d8029034a29641778181160628cc0698a26805312ec0f2834f06aa02647738edd0c42373431385e5005236ec2638181151a28e41d9811c805315cc2ba8577063a21e41bd8029010628b451080d3072e28ec5478145075a044c54140838aea15dc2b98879063a16a42d38d7902f2001421080d3143900c6012804b013215cc2b88a77140e298477380310bb236c40048355069e0d645398a7514f203f427d8a5514f61ff2018c09900620ccc52a40318132092453985a90ae615d42d3834f063a29d41778d79160605e4514842101a628d2012c04b01a215cc2b8802500620b3454d4073817e04845274031832602da012c099010603442b085ab0aee03d40c98025037a01cc6ab8d61133e096c15780b914f2297c0e28a25006204ec56a40b9813215cc2b885750aee036c16880b9146a28a406b80bf022e292205cc5730ae215d42bb854913f225b44438a57144e0b6c05f8117148d01ce0c98177013229e452f81bf14e1009607a81930132012c0418ee701a215cc2d585710aea169c2bb81871aae267c12d80b901b6060c16881e100e61524012896d144e295c16d8b4b0242291a039c0990aea28a451a8b4b0242035c524402596ee178431685df0ba200941ac854903fe080c03985c91df502e602580b8830f03d40c98099009603442d585a703b602e40c1c5730ae2036c3df40f5813203442b985710d09020e06880f5142e036c2b885730132281c0258a130a9227e43d28577030e021c2d585a71406020c443817503c2076c1cb8d571422267c1d68a0b03ce0432068c0d1030603d450b41838306012c2bb818b099613240c98009033e15c42bb834f152a29f42a181988317012c0c180d1153606a455084d1031506a62ae855b0a5e134c52f854303d215cc2ba81a906aa2a2c18e8d7906f6215c51241a9804a15c42bb8543043607a42b981ff1d5a05d42f089f90c5a17041e741a594b629720cfc0c714fd062e447800883070344025809914f229dc50384cb14ea04b61a7800881a304b404c80d1140e012c53b835909b612ec52a8b770bbe067c30e8182825b0264068804b0a8a29da068c04b025a034429e8549153a13440b08a9081a304b402580d0830713c42bb824681a315cc2ba800901ee0d441ac8a911512134418e8d79153a0dec51180d114b904b602585730aea284c2a4800901ee0d345068a0f063a35e4268837b13fe286450180d183d2215a025c04b09b602640cf819b0ae615c4166818b0dfd020e50184a11419012e0c180990ae6156c2b885b70106267c27d804b134e09640d240838ab616dc04181a9013215cc2b880d109f61bfc4d340d1801202640cd81b501a204b20dac4d103e2299a041c1a9142e280450a808301eb064c07a40838ae615c450b84fb0976280c04c8a07140a0aac04189ff076e3b9450841a98ae215d476b41a58ae215d42af8432830715c42ba83f6830315c42ba8421086505de2b88573059905861a8800882930d5c00441438696002209cc30b0011012e2b98571009502de05b8a7e825b0b840968a87141d04b61a48351141903de1ab8353142503d605b8a088133026444940d18b52) (q (ReplayFast.packedGroup 6 0x31474380c083cb026405c8e8503c907ae15d8b87055d079672381e483cf0aec31b40ab81562b1a0f2c0b305d204c201fc03f1a49078615d85290049063667481688313019c200417b87c205ea04dcb4116762baa02cc059196a32fc0b08af680b3016409681d315f5016657981cd196d01360e681d3054100fe694843d1905004600884030916161c18a831306360de465c842900b20de42c384db0dd6087c6b08189003a026c24580a31946063c19e815903b601340c6401186f2004418984290679004622f8587062a0c4c18d84db0df2007420580110136395c2d7803e8023122c2c38011007d013652681610099077e3ea81b90465076e553816115550766031819a83af025c647822e83ab04b469540238fd2008c6144009868e00220e9c34d0011073e1aa8008839b0d6400441cb86a600220e4c3490011071e1e5800883770cc400441b989d600220d8c43906e9002e224800a8353113400540f981f2002a0d3c44f0015027600981b08023004404e415f8b1a057a0d2c21b0317171c679404d831601345cb81bf173d013602681b8833f168c650419d842e00220cbc003019a0c8a0c6c7ab0b921ea2031c0630319041e0ba8dd30c9a191c34a86610416041a0c9c20b041201c20c5ccc51716070466640758b0601d201bc0091116062c4ba80ff006e0604563839d001506466128e51094e1a842aa8c308317062c07fc88b0012127c4ba803701fe06040058169059a0c2c16e418b911600245638975000600dc589818100160c2c1ef8047030a3a440a78031030d011e004897503020c2c445803700162b1c1b2804681fb14ac07e4187911600dc00583df0006086c0cc816b014e23ac04a806905a601520c2c0ad0b8e02e200cc0191375060600c883c82f300643fa40478032011a0bbc01904ed05be00c826682d700641374169803206420a7c019110d053600c8726828f00640c24135803223c2095c01905c9038600c80e0824f0064734411980321e9208ac0190ec1040e00c89d681f7006447140df8032256a069c01912d9031600c88ba818300644d540b98032249a056c019136d029e00c88008133006445a40918032211a042c019105101de00c89ee80e3006444f406f8032204202ac01911ad00ae3ec801980de0064038831516aa117403b8055000616640aa8169006e12a421a4019805600644854077834e01ba02ac07100aa01be015890a80ab00645aa805480570a6424f802a80d737f40054067860e002202fc2230461017603889ca80b70b3c02240159606098c24680a28027017c27c80671d96017c27c80670dda046421589f700260024216805b00060c14062833d002a1e8466d810300d617bc02e8819014d019e02f84f9085627dc00980090006019c2d6845908ee00fc58f8343029d019e2c28013057d017e2c28013085a017c18e8459057d017e00182990b0a16ec215805f05aa047202fc077160a004e02f82990025017e2c28a6e802700dc02f842b085a000c3d08d710c4a161402d80b9002615ac03380d31ad212b401f80210f99019e00180bf08ea11ec056809100de02142d78066810b11d404c812b010902b600180bf186e39c4766806f010b0ea41ea40138146016406080130441017e04285850b7611ec004842b00b600dc005800307aa0bac2118ee507420a640a2805f00c2047406f85a315aa085c056835701ba0a5a056c0ad01f610f415b40fb824e2cca056cb2706922cba04bc1750459021602d85850b76081423d842b085a00dc00180770232051404b8ad50bda02b40a3858b0a8e021407d89b9117e104c3f340fb80160f7c3378e75026a1a84462814d0c2203ec0e28114810b250c45980851269051e2c58547109a21ac43f87bb01922262056c5470bdd025e02d842d000610ac2c285bb00ee36440a28119040a11ec0a380ad1c1e1f3403d825715aa17b42a38096828f000c216805b085616142dd8077028a11ec004858b15aa13ac04b40ad800620cc0568805039234dc4068b9d1025025e4188835100e0724407407780b608142c2842d0b4610ac27b803700ed0196571843d164d016e02d8065006e10b4215845908b611dc23a85850b76189400180bf0b5a16c4004858505ae051416a811d028e077c04b851119960c74422414780122154422406580ca075c0ea804480cb10ac2c283e3053211f403085bb00ca07ac1ea82d5058205e40828003085a02fc21589f7001205bc08c816b0602051c6788181026a05dc27587e4830302b427587e682ef00242158003026a06043dc416f800610b405f82bc828f051c00440658b0a16ec022813f03d611f202dc05b0b0a0764215842d0b7600dc16b82d5012e07f40328707032d04d63dd87eb03921f0202dc00900b6189423a842b08b2115c01b8135063a05dc1a184c70cf5016e2c2805b02dd04d601b858509f21a0c1bc80650335040e0818be1026a2b22081c103159505de2c280c50a8209c40bb41838b0a000c1a186db0239016e07b8bc5020a0864216842b006e161402d85a302ef13dc03bc1970532019202dc003085a02fc004842b006e161408c819b0b160194312859b0a6e0624533847d0972085c0b58ab902ee01dc01b800b0006368c34b81810cc2016c12e82e30a8e0c2c4af4181806e002c1ef8e7515fa13fc44e8e91113505de05680b309d6) (ReplayFast.packedGroup 6 0xb409380f4805b000c01684370106008c07a8129006e2d7400c402d886e2bd40b3816d00d20bf40c0402582ea0062011c0790046000c01280ad043601dc0b3802d05d201740cc80a9009d00b601281030082024403b81670006086c0568023007a034c0cc802d158e00bc0d0829900aa2d9432a86490e3200640aa826b004100be01280d30046011c1bb8b64805b02a402e80d30142040c1f0820b02320d940d1802d0512037c00c805502d200bc0e8403d804a040c020809100ee059c01180030436082c05681991bae193432386950cc200f45638365034634445d58504807b00f401281030006009410d80230332375c323865301a6012c5b28054809f019c475404b804a008c7078003043606641058bf700ba038c0aa403d804a040c020809100ee059c1f080230006086c10580ad0032017c04b864d0ca21a542ac803d02d1010601280770082048456382610032120c069816707c2008c001821b041601d4023c29900a9010601280030332034c03b81670046086c053803581c23452012c035004a222c0208019030a171c02580470261012e0118ac70082006400181850b8e33cc0b383650906012c742850101321b6436f85910b76192c335804f0a6600aa027c2c500460b04080805f027e02c2025cac70a5e0252020c18504c22b1c0b7802302ce0d9465e86df0cd6121429880030b8e069401581ab0a660b1458980f4806b009444580e7004600d41058ac7034602ec020818117ee02a407a88cd017901065638023006a0a4c0b3818506ca02ec0d1820b05d203d41f080df02d216340db81070362006467a84f50502176c3cf8253172500d6001818a804b000c118888b19e2000c0d28169004a059c011820b00960104095803500322c042e3848102ce02e4098857f07c202246d540358b8e04c41f080350c8e02946eb40418a4a06f408b8cc90081012e0de82e9009e010408b40258006062c44580251c1e136c011804b1ba619342e985c7010a0454012818500da059c10580730a9a07ec0fb805106060552028c6470cc219343408521091a0a4c1c583850382014c1af836106c60a7c28e80d902b606ca025c02319e205a42e38085022a00940c2806d02ce082c0b9817102aa383c18184db00e6078c33382990132012c2a686e70d120e2c1c2805103860d841b1829f00ae0b2406c404b83c61ac4333817102e6059c011820b03f607dc0df81c5053e015c1c580eb058a1a2c5bc8b130d7a03d412a843f08ce0362012c0230416006467881690c76039a011c0c101e601a402580a70046009406240f380d2012c06280230b8e00ac012c0f30049031657a8178809701a45ce804a80f311bc445404b800606940a68069024e010e104816d0d76191c07a86530d460f842c18c350192012c2e781ef02c617f420b817b0296119c0884023834e01a4563802300862e741748003034a0ae4445818501ea059c66483e106ca14a400c84830156171c04c82091d0a01e4297818c8157015406985831b2d010e00180ab0086171c07040438006069405580a50055008e060888b01562b1c0118529003206141b284830006010c297850103021b6436e83df061a22c434d868f114604942a2816a80472e7415c8ac7008a031401186dd031214bc021418986ca274461e801902df0de40b44023800606940558b9d0572011401180c503021a7c0c44023800605ac011816e818b02b401180c4834f06f4001852500d2069415c81a7111611bc0208044834f149415c8cc9111506460968de517e105de0bb80fe830f061c0b081d31639061e0ea8b2082ef05dc58b812d1a3505de00481cf1631053602a85c70131049e57a822b024e055c174814d00aa222c111819905d2017473a8166824f08ac0ab822305d2171c4458181024e02640b380bb1ce9008e22c802282eb041c563415f992a355421e8d52828f2b2460981611811043e59b843d167903fe68f8b1d0286348206fc57f0edd01b6297806d158e0256298818c80db0dec0b3852f05260774290810f02be05a42e3837b0a5e14c456381dd0bf601cc1d3813102ce043c05d81bb05020f546904043854a16da01ec16719e230645634023800606940d382090046006401e8043158e02e4059836507be01e4036816880f312143908cbc80db16b475b4023830a069c0c083df0006040418685c70046049c56381b91c31010e2e38003020202b4053805d0332086c0b5888b034e34541ef8069173a0154033809480830a940118003007a006408085c7014e017403b81990122051c0d381f300d2061c0364023800600f400c81010b5a02e4069804301be115c0d382a5024e02cc1ef830d024a1a7432f84a301fe06440b481751da2010404281af0045010e2e280d2807b222c22b804302ee16b4001848d02020a9401e802b024e02e407d80791afa2d440424177808605dc03c806882ef055c2d68003091a040422b82a5007a35f42e380ad014e05345a8809082af000c0d240438006069405d81a708ae04040ab80430b8e00aa021c1a708ae010c0c04157814e010c02e40f98152075a079c15701e6333a07ac1770261039e2e38084804b0aec01240ab973a0b5407a80ab0b7903060b3888a8157079c0d081e1003202ac2418003034a14bc28186d90dba1acc0f580e701f2079401b80c11006171c1f081028183))) (q (q (ReplayFast.packedGroup 6 0xba41a1800500a600c41e880090062117c14c8003002e047c06684030642018c0cd803300be0812018c299002e00ec018840300c62652029c00505d200e41a180130076102c1ec8159005500ee174834300760022028c23f07a101360b283d0805701340158212809b0164203804d15a9013e1b38152807f011c707400b807e002a025c16d193d00f60b684e6800b00140054001800200ae01581d3039a2b12015cacb025a302a004c00b000a002401540358b920b1a005c2990015008e0ed8052801700e4005401b838e09b4492400b80a2004c00d800b0046171c17480348047006c009816d0b8e1724011403b80260f62011c0030236233c4f482090095002e01e84110686008c0dd803b09b6004c00180c7085e3104005805501ae2c62005c003018e37bc58c800b02ee102c0c84023803600f400985c90515006e01e801300ca04c403482e90036000c3b480b30272120401d84db0006031c05480f9009e1854413802300622492034c9550b8a2592032c01300ca019e14888aa80cb000c0638411007a004c0648343188206ec03283d90015008e063802280cb25940e38954806f00dc729882c8083011c0204035856604c2015c065005600d2032cb291a8a058469d4049863a01240cb40078306001a030c061000d012604e8006808b1f3400340438432001a01cc9f7000d009e3128006803f1a4400340178b0a001a002c5a3000d0006003800117de2b2403f8039002e009c022814718260ba4005828d02922ffc60886e1063a3bdc00f803303360dec5338be3000a30540e281e90cd9009e003800b04e2039200bc0070016005c2d18c12802f009c60480171591009e26d8329028d004e00980068003001c0058195000210ac5648c13028e005e0a4808b17fd00060058195031e2f9c5f1815d004e17646d8800100ca010a007c2fb01a10006003800b031e2f9c5f181951826009c2ec8db11a323054033815d051a01a40678145002e30445fc800103de0edc70185a1001e012460684bb0a1e2eb2034c00b031e2f9c5f180270bb236c40ae8043977e02045fc813f0425009e033800b1592065460980270086051c5ff82e90115019e0038ac900fa08645ee40438016063c5f38be302ba2b240ca8c13004e051c2178bff084210441778bbf042604fc09d833f17f22f2425d81ef0195003e003800b0b46051c0038ac90016168c0218bef00fe304c2d0814901da2ffc6068c3f0dd60de426881091be630545f18beb0a7a003a032c421028d01160a3800700160a345f78c13159201fc01c8c11008a2f9c0da8be31c1e30540f4853d077a04340de81bf1be62faa022c17d0335010e02183790409010e6098ac9028e05246b58bfe807f001c0c7807a804b098c5a680930529002e00180c7163a01a406a8043001603b407f8263169a0094003859f0956028a005c003018e019c652806901aa0bfc09d803f0015010e003842b05d2396c0038003018e019c652806901aa10ac174806502461e8417f804500d6328c257804280d7001c1748003018e01a406a87a1169a09440bb40698006031c033813d1949019e00180c7163a03741348bf5011e05dc21080ed028200fc03587a10679019600180c7163a056405f8ca501ba2fd202fc2c1026d012e73d81391cf6012c08d4055800e0d0c0dd805480bb001c009876880af10b40034055833e32da011c5ef0045014e077810a80a31abc003404f827226fa025c029193d011e27c800680870cfc0bb4041844a03c2008c011000d00f6708800680773644003403784da01cc420402b829207245984009801207340e581d3164900260158b2d00122cd201acd4d02862cfa017c03b07a100b6016802f006a00dc0a4810f15d100de69f843d190d00d60e681cb00c900be01781cd03962caa017cb3d0292350a016c09b148a073c0af402b839e04b469e4025830e348c0e68d208047000c0ac8233017e2f5200cc4f7000f001c00c8105004500660018019000e00b401780b9062a00940578604804b006401780b9005600b41748019026203041f0802f0172034c012800719e62b1c24a82c30b9605a42bf81bb0a6212143668209173a0262017c37b00450066445801902cd00ae003802d062a055200cc0230032171c10d802d05d2040c1f08af5000e0384302847f173a02aa012c02d000e136c0438ab702d10066003802d0046149c22e8045016a0b0a003c02d05d200940b48007037603d2003c023005e00c401682e901ea001c00c8003034a009401684fb059a02ec174834302d200ac2e380a70006222c01a8166805715fc10584810056222c0b383e101d21b34646852f1231001e0038068805f001c0348157004a0b340b48003003200bc0a7819902fd00be0ab802502d20064073820b017618ea012c02f004a00dc0188022806f222c00c8007005a0ba401182b5158e120c0ab858d02ce017c1f08299032600dc0838135196500de04280c300ea01ba012c003000e0064678803705862b1c05d858d004a01a42e381a5020e0242012c02d004611740018cf3010a009407d40378006069405d802d00460ba4445816701fa04ac0528043053201c468a8098800f02ec0118af5005a117400182e90b9605a427d82cd035a00bc0dd80071a4500be01682e901e900b6001802d0349009601180450226149c012402d8106) (ReplayFast.packedGroup 4 0xa6400b80cd00820c6400e400b800e004c217800900c2010c7468299002e0124020800d0016118405b8bed0b3636fa006c3ef07e20072005c0070532005c0048061002610bc0218e8d0092002c00f80030082003409985af176e008475b8044801b001c57787a1004a0cfc3be400b800e004c2178003002e1bc41788b23002a04ba004c01307b2001c009842f0012106c030800b05ee1bcc678800c801700b40d440078016172c003400b80ae0ba41a180170b36001400580090816010c015400b802e002c002800707a2117407b820505320762005c043001615942b682e901b5002e00285650b36101402b8403000e00240ce804d005e077c56a40078032005c001829905d2001c08e801300360564018802716aa0de4005874b07a2393c02c80111972013a018c01b000e383c022401b808e001a00cc0070532004c1748bcb008e08fc00d8031003202342e48037007639dc144803f0ec900ee45c8073119d00c600d829900260ba40188d09019239da018c5c900370a6400980670026001c023823f0036006417480c90261006e00d892300e6256200cc00700060a64023801300a20ba400b859b023a315c632816115b5001e00983d90062006400380430076102c00b859b005500ee01880130032001c1ec8b04800f0ba400340318026)) (q (ReplayFast.packedGroup 2 0x24181800f040e017401e804b05ce0b1a000c00105aa007a000c007002610bc001800b017e002401c812900220004293800d013e12ca000c00700060a6400b80090016004c0ac80bf085e065c10a8ef700660884007802300010046009839900b5000600380130016000c05f8001006a00a2006c0070006) (ReplayFast.packedGroup 1 0xa001c0098151000e002c001801300c2000400b859b07a2056405f802b000e002c0018013085e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24277 : (runProg 6 (evenMask 217) (s24277,get4 s24277 0) p24277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h79 h82 h84 h96 h100 h108 h111 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24277 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5054 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1207 u20 20),(R Z5970 u68 68),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7149 u111 111),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨(R u7 Z341 7),Z5390,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1407,Z6562,Z1407,Z1407⟩,⟨(R u57 Z2509 57),Z7356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩,⟨⟨(R Z650 u69 69),Z5564,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1706,(R (R Z6800 u68 68) u82 82),Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),Z7667,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3862⟩,⟨⟨(R Z940 u20 20),(R (R Z5677 u100 100) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,Z6930,Z1931,Z1931⟩,(R u57 Z3033 57),Z4559⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5240 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,Z6074,Z1282,Z1282⟩,⟨(R u108 Z2224 108),Z7194,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3500⟩,⟨⟨Z440,(R (R Z5431 u96 96) u100 100),Z440,Z440⟩,⟨Z1475,Z6710,Z1475,Z1475⟩,⟨Z2576,Z7446,Z2576,Z2576⟩,Z3715⟩,⟨⟨Z689,(R Z5600 u96 96),Z689,Z689⟩,⟨(R Z1761 u100 100),(R Z6846 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2803 126),Z7749,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4211⟩,⟨⟨Z1023,(R (R Z5705 u100 100) u120 120),Z1023,Z1023⟩,⟨Z1966,Z6986,Z1966,Z1966⟩,(R u108 Z3107 108),(R Z4711 u120 120)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z5295 u120 120),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1341,Z6226,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z7250,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R Z490 u76 76),Z5471,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1546 126),(R Z6738 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2629,(R Z7495 u82 82),Z2629,Z2629⟩,Z3775⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5621 u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z6881 u68 68) u111 111),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u64 Z2887 64),Z7806,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4359 u120 120)⟩,⟨⟨Z1079,Z5770,Z1079,Z1079⟩,⟨Z2031,Z7051,Z2031,Z2031⟩,(R u64 (R u62 Z3276 62) 64),(R Z4963 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z5344 u96 96),Z293,Z293⟩,⟨Z1384,Z6406,Z1384,Z1384⟩,⟨(R u126 Z2394 126),Z7281,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3589⟩,⟨⟨(R u12 Z560 12),(R (R Z5518 u96 96) u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u64 Z1625 64),(R Z6764 u68 68),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2669,Z7605,Z2669,Z2669⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R Z5641 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,Z6900,Z1873,Z1873⟩,(R u121 Z2953 121),(R Z4461 u96 96)⟩,⟨⟨(R Z1128 u82 82),Z5821,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u57 Z2095 57),(R Z7084 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5214,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1239 57),(R Z5990 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2175 108),Z7153,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3451⟩,⟨⟨Z387,(R Z5400 u120 120),Z387,Z387⟩,⟨(R u84 Z1422 84),Z6610,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2524 57),Z7375,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3672⟩,⟨⟨Z657,(R Z5584 u120 120),Z657,Z657⟩,⟨Z1724,(R Z6813 u68 68),Z1724,Z1724⟩,⟨Z2748,Z7676,Z2748,Z2748⟩,Z3868⟩,⟨⟨(R u84 Z947 84),(R (R Z5684 u100 100) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6944,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3047 121),(R Z4579 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5245 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1312 u58 58),Z6126,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u108 Z2271 108),(R Z7199 u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3506⟩,⟨⟨(R u12 Z456 12),(R Z5435 u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1487,(R Z6716 u68 68),Z1487,Z1487⟩,⟨(R (R Z2586 u54 54) u58 58),Z7455,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3721⟩,⟨⟨Z693,(R Z5608 u96 96),Z693,Z693⟩,⟨Z1765,(R Z6858 u68 68),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z7760 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4239⟩,⟨⟨Z1049,(R Z5722 u120 120),Z1049,Z1049⟩,⟨Z1975,Z6996,Z1975,Z1975⟩,(R u126 Z3205 126),(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5314 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,Z6306,Z1358,Z1358⟩,⟨(R (R Z2345 u111 111) u125 125),Z7259,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3564⟩,⟨⟨(R u12 Z503 12),Z5484,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1564,(R Z6743 u68 68),Z1564,Z1564⟩,⟨Z2646,(R Z7507 u82 82),Z2646,Z2646⟩,Z3782⟩,⟨⟨Z758,(R Z5626 u96 96),Z758,Z758⟩,⟨Z1821,(R Z6887 u82 82),Z1821,Z1821⟩,⟨Z2897,Z7818,Z2897,Z2897⟩,(R Z4411 u120 120)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5781,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2044,Z7063,Z2044,Z2044⟩,(R u64 (R u62 Z3280 62) 64),(R Z4976 u120 120)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5348 u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1390,Z6430,Z1390,Z1390⟩,⟨(R Z2423 u15 15),Z7300,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3595⟩,⟨⟨Z609,(R Z5524 u100 100),Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z6774 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z7618,Z2677,Z2677⟩,Z3829⟩,⟨⟨(R u65 Z853 65),(R (R Z5647 u96 96) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,Z6906,Z1902,Z1902⟩,(R u121 Z2961 121),(R Z4487 u100 100)⟩,⟨⟨(R u7 Z1139 7),(R Z5840 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z7112,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1268 121),(R Z6006 u68 68),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,(R Z7164 u111 111),Z2189,Z2189⟩,Z3458⟩,⟨⟨(R u65 Z418 65),Z5406,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6634,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u121 Z2542 121),(R Z7385 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3679⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5590 u96 96) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1744,(R Z6824 u68 68),Z1744,Z1744⟩,⟨Z2758,Z7707,Z2758,Z2758⟩,(R Z4071 u96 96)⟩,⟨⟨(R u84 Z1003 84),(R Z5693 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1953,Z6959,Z1953,Z1953⟩,(R u127 (R u121 Z3057 121) 127),Z4651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5274 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,Z6162,Z1317,Z1317⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z7209 u82 82),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3522⟩,⟨⟨Z476,(R Z5439 u96 96),Z476,Z476⟩,⟨(R Z1497 u125 125),(R Z6723 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2607,Z7466,Z2607,Z2607⟩,Z3738⟩,⟨⟨Z700,(R Z5612 u96 96),Z700,Z700⟩,⟨Z1773,(R Z6864 u68 68),Z1773,Z1773⟩,⟨Z2826,Z7776,Z2826,Z2826⟩,Z4275⟩,⟨⟨Z1067,Z5734,Z1067,Z1067⟩,⟨(R u7 Z1986 7),(R Z7024 u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3209 126),(R Z4939 u96 96)⟩⟩,⟨⟨⟨Z263,(R Z5327 u96 96),Z263,Z263⟩,⟨Z1366,Z6342,Z1366,Z1366⟩,⟨(R u126 Z2380 126),(R Z7269 u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨(R u12 Z547 12),(R Z5496 u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1579 u15 15) u63 63),(R Z6753 u68 68),(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨Z2658,(R Z7517 u82 82),Z2658,Z2658⟩,Z3789⟩,⟨⟨Z774,(R Z5630 u96 96),Z774,Z774⟩,⟨Z1828,Z6891,Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z7834 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4431 u96 96)⟩,⟨⟨Z1106,Z5798,Z1106,Z1106⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z7070,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,Z3326,(R Z4983 u96 96)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5363,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1394,Z6486,Z1394,Z1394⟩,⟨Z2463,(R Z7314 u82 82),Z2463,Z2463⟩,Z3610⟩,⟨⟨(R Z625 u15 15),(R Z5530 u100 100),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1692 65),(R Z6785 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2691 u20 20),Z7637,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3837⟩,⟨⟨Z869,(R Z5656 u100 100),Z869,Z869⟩,⟨(R (R Z1919 u69 69) u103 103),Z6912,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4507 u100 100)⟩,⟨⟨(R u7 Z1148 7),(R Z5854 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z7130,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5235 u96 96) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),(R Z6026 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2213 u44 44),Z7182,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3489⟩,⟨⟨(R u65 Z428 65),Z5424,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,Z6666,Z1464,Z1464⟩,⟨(R u121 Z2550 121),Z7417,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨Z683,(R (R Z5594 u96 96) u100 100),Z683,Z683⟩,⟨Z1757,(R Z6841 u68 68),Z1757,Z1757⟩,⟨(R Z2767 u125 125),Z7735,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4107⟩,⟨⟨(R u84 (R Z1018 u82 82) 84),(R (R Z5699 u100 100) u120 120),(R u84 (R Z1018 u82 82) 84),(R u84 (R Z1018 u82 82) 84)⟩,⟨Z1961,Z6976,Z1961,Z1961⟩,Z3071,Z4679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5289 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1337,Z6202,Z1337,Z1337⟩,⟨Z2295,Z7232,Z2295,Z2295⟩,Z3531⟩,⟨⟨Z486,Z5457,Z486,Z486⟩,⟨(R u126 Z1535 126),(R Z6731 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2612 u82 82),Z7474,(R Z2612 u82 82),(R Z2612 u82 82)⟩,Z3752⟩,⟨⟨Z704,(R Z5617 u96 96),Z704,Z704⟩,⟨Z1791,(R (R Z6871 u68 68) u111 111),Z1791,Z1791⟩,⟨(R (R (R Z2874 u87 87) u103 103) u120 120),Z7786,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R (R Z2874 u87 87) u103 103) u120 120)⟩,(R Z4319 u96 96)⟩,⟨⟨(R Z1074 u69 69),(R Z5758 u120 120),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1993 7),Z7045,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4946⟩⟩,⟨⟨⟨Z269,(R (R Z5340 u96 96) u100 100),Z269,Z269⟩,⟨Z1373,(R Z6370 u82 82),Z1373,Z1373⟩,⟨(R u126 Z2388 126),(R Z7275 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3579⟩,⟨⟨(R u12 Z552 12),(R (R Z5509 u96 96) u100 100),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1611,(R Z6758 u68 68),Z1611,Z1611⟩,⟨Z2665,Z7572,Z2665,Z2665⟩,Z3805⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z5635 u96 96) u120 120),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1837,Z6895,Z1837,Z1837⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4447 u96 96)⟩,⟨⟨(R Z1123 u82 82),Z5817,(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),Z7075,(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,Z3351,(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5379 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u12 Z1400 12),Z6526,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2495,Z7338,Z2495,Z2495⟩,Z3620⟩,⟨⟨Z635,Z5549,Z635,Z635⟩,⟨(R u65 Z1700 65),(R (R Z6790 u68 68) u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2707 84),Z7660,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3854⟩,⟨⟨(R Z885 u20 20),(R Z5665 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6923,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u57 Z3020 57),Z4539⟩,⟨⟨Z1197,(R Z5860 u120 120),Z1197,Z1197⟩,⟨Z2136,Z7140,Z2136,Z2136⟩,Z3427,(R Z5044 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5201,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1208 u20 20),(R (R Z5974 u68 68) u82 82),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2164 108),Z7150,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3443⟩,⟨⟨(R u7 Z342 7),(R Z5394 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u12 Z1410 12),Z6574,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u57 Z2512 57),Z7357,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3658⟩,⟨⟨Z652,(R Z5569 u120 120),Z652,Z652⟩,⟨Z1712,(R Z6810 u68 68),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z7668,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3863⟩,⟨⟨(R Z942 u20 20),(R Z5680 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,Z6939,Z1937,Z1937⟩,(R u57 Z3034 57),Z4563⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5241 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1288,Z6082,Z1288,Z1288⟩,⟨(R u108 Z2225 108),Z7195,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3501⟩,⟨⟨(R u12 Z443 12),(R Z5432 u96 96),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1479,(R Z6713 u68 68),Z1479,Z1479⟩,⟨(R (R Z2581 u54 54) u58 58),Z7447,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3716⟩,⟨⟨Z690,(R Z5601 u96 96),Z690,Z690⟩,⟨(R Z1762 u100 100),(R Z6850 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2806 126),Z7752,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4215⟩,⟨⟨Z1032,Z5710,Z1032,Z1032⟩,⟨Z1968,Z6990,Z1968,Z1968⟩,(R u108 Z3117 108),Z4715⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5301,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1346,Z6270,Z1346,Z1346⟩,⟨(R (R Z2320 u46 46) u61 61),Z7251,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z491,Z5476,Z491,Z491⟩,⟨(R Z1547 u96 96),(R Z6740 u68 68),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2632,(R Z7502 u82 82),Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5622 u96 96) u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z6884,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2888,(R Z7809 u111 111),Z2888,Z2888⟩,(R Z4371 u96 96)⟩,⟨⟨Z1082,(R Z5771 u120 120),Z1082,Z1082⟩,⟨Z2036,Z7053,Z2036,Z2036⟩,(R u64 (R u62 Z3277 62) 64),Z4964⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5345 u96 96),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1386,Z6418,Z1386,Z1386⟩,⟨Z2396,(R Z7284 u111 111),Z2396,Z2396⟩,Z3591⟩,⟨⟨(R u12 Z563 12),(R Z5519 u96 96),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u64 Z1626 64),(R Z6771 u68 68),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2671,Z7607,Z2671,Z2671⟩,Z3824⟩,⟨⟨(R u1 Z827 1),(R Z5643 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1876,Z6901,Z1876,Z1876⟩,(R u121 Z2955 121),(R Z4463 u96 96)⟩,⟨⟨(R u7 Z1132 7),(R Z5825 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R Z7090 u82 82),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5215,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1242 57),(R Z5994 u68 68),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2177 108),Z7156,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3454⟩,⟨⟨(R u1 Z392 1),Z5401,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1424,Z6622,Z1424,Z1424⟩,⟨(R u121 Z2535 121),Z7377,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3674⟩,⟨⟨Z663,(R (R Z5587 u96 96) u100 100),Z663,Z663⟩,⟨Z1726,(R Z6818 u68 68),Z1726,Z1726⟩,⟨Z2749,Z7691,Z2749,Z2749⟩,Z3875⟩,⟨⟨(R u84 Z952 84),(R Z5685 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6952 u82 82),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3048 121),Z4595⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5255 u100 100) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6130,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2274 108),Z7200,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3517⟩,⟨⟨Z459,(R Z5436 u96 96),Z459,Z459⟩,⟨Z1490,(R (R Z6717 u68 68) u82 82),Z1490,Z1490⟩,⟨Z2589,Z7461,Z2589,Z2589⟩,Z3722⟩,⟨⟨Z695,(R Z5609 u96 96),Z695,Z695⟩,⟨Z1766,(R (R Z6860 u68 68) u111 111),Z1766,Z1766⟩,⟨(R u126 Z2818 126),Z7761,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4243 u120 120)⟩,⟨⟨Z1054,Z5723,Z1054,Z1054⟩,⟨Z1976,Z7003,Z1976,Z1976⟩,(R u126 Z3206 126),Z4930⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5318,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1362,Z6310,Z1362,Z1362⟩,⟨(R Z2346 u125 125),Z7265,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3566⟩,⟨⟨(R Z519 u15 15),(R Z5485 u120 120),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1574 u15 15),(R Z6746 u68 68),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2649,(R Z7510 u82 82),Z2649,Z2649⟩,Z3783⟩,⟨⟨(R u12 Z769 12),(R Z5627 u96 96),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1822,Z6888,Z1822,Z1822⟩,⟨(R u64 Z2898 64),(R Z7820 u111 111),(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R (R Z4421 u96 96) u100 100)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5786 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2047,Z7066,Z2047,Z2047⟩,Z3319,Z4977⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5349 u96 96) u120 120),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1391,Z6442,Z1391,Z1391⟩,⟨(R (R Z2424 u15 15) u63 63),Z7301,(R (R Z2424 u15 15) u63 63),(R (R Z2424 u15 15) u63 63)⟩,Z3596⟩,⟨⟨Z618,(R Z5526 u100 100),Z618,Z618⟩,⟨(R u1 Z1666 1),(R Z6777 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R Z7620 u111 111),Z2678,Z2678⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5648 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z6909,Z1903,Z1903⟩,(R u121 Z2962 121),(R Z4491 u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z5844 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z7113,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382,(R Z5026 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5229,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1270 121),(R Z6010 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z7165,Z2207,Z2207⟩,Z3469⟩,⟨⟨(R u65 Z421 65),(R Z5409 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z6646,Z1447,Z1447⟩,⟨(R u121 Z2544 121),Z7386,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5591 u96 96) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,(R Z6833 u68 68),Z1746,Z1746⟩,⟨Z2761,Z7712,Z2761,Z2761⟩,Z4083⟩,⟨⟨(R u84 Z1005 84),(R Z5694 u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1954,Z6965,Z1954,Z1954⟩,(R u121 Z3058 121),Z4659⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5279,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1320,(R Z6178 u82 82),Z1320,Z1320⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7213 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3524⟩,⟨⟨Z483,(R (R Z5440 u96 96) u120 120),Z483,Z483⟩,⟨(R Z1498 u125 125),(R Z6724 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2608 u82 82),Z7468,(R Z2608 u82 82),(R Z2608 u82 82)⟩,Z3739⟩,⟨⟨Z701,(R Z5613 u96 96),Z701,Z701⟩,⟨Z1777,(R (R Z6866 u68 68) u111 111),Z1777,Z1777⟩,⟨(R Z2850 u63 63),Z7782,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4279⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5735 u120 120),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1987 7),Z7038,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),Z4941⟩⟩,⟨⟨⟨Z266,Z5331,Z266,Z266⟩,⟨Z1368,(R Z6350 u82 82),Z1368,Z1368⟩,⟨(R u126 Z2382 126),Z7270,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩,⟨⟨(R u12 Z548 12),Z5497,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u127 Z1592 127),(R Z6754 u68 68),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2660,(R Z7520 u82 82),Z2660,Z2660⟩,Z3799⟩,⟨⟨(R u12 Z777 12),(R Z5632 u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1830,Z6892,Z1830,Z1830⟩,⟨(R u57 Z2945 57),Z7835,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4435 u96 96)⟩,⟨⟨Z1112,(R Z5799 u120 120),Z1112,Z1112⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z7071,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3335,(R Z4984 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5366,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1395,Z6502,Z1395,Z1395⟩,⟨(R u64 Z2464 64),Z7326,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3611⟩,⟨⟨(R u79 Z628 79),(R Z5539 u120 120),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1694 65),(R Z6786 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2694,Z7641,Z2694,Z2694⟩,Z3839⟩,⟨⟨Z881,(R (R Z5660 u100 100) u120 120),Z881,Z881⟩,⟨(R (R Z1920 u69 69) u103 103),Z6915,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 (R u121 Z2996 121) 126),Z4515⟩,⟨⟨(R u7 Z1149 7),Z5855,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z7131,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388,(R Z5039 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5236 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1277 121),Z6030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),Z7190,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3491⟩,⟨⟨(R u65 Z430 65),Z5425,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6682,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z7428,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩,⟨⟨Z684,(R (R (R Z5595 u96 96) u100 100) u120 120),Z684,Z684⟩,⟨Z1758,(R Z6842 u68 68),Z1758,Z1758⟩,⟨(R Z2769 u125 125),Z7741,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4111 u120 120)⟩,⟨⟨(R u84 (R (R Z1019 u68 68) u82 82) 84),(R Z5700 u100 100),(R u84 (R (R Z1019 u68 68) u82 82) 84),(R u84 (R (R Z1019 u68 68) u82 82) 84)⟩,⟨Z1962,Z6980,Z1962,Z1962⟩,(R u64 Z3089 64),(R Z4683 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5290,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1338 u82 82),Z6206,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2308,Z7241,Z2308,Z2308⟩,Z3533⟩,⟨⟨(R Z487 u76 76),Z5462,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1536 126),(R Z6732 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2613,(R Z7476 u111 111),Z2613,Z2613⟩,Z3754⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5618 u96 96),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1805,(R Z6872 u68 68),Z1805,Z1805⟩,⟨(R u64 Z2883 64),Z7798,(R u64 Z2883 64),(R u64 Z2883 64)⟩,Z4331⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5761,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),Z7046,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z4949 u120 120)⟩⟩,⟨⟨⟨Z270,(R Z5341 u96 96),Z270,Z270⟩,⟨Z1375,(R Z6374 u82 82),Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z7276,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3581⟩,⟨⟨(R u12 Z554 12),(R Z5511 u96 96),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1614,(R Z6759 u68 68),Z1614,Z1614⟩,⟨Z2666,Z7582,Z2666,Z2666⟩,Z3806⟩,⟨⟨Z811,(R Z5636 u96 96),Z811,Z811⟩,⟨(R Z1839 u44 44),Z6896,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u121 Z2949 121),(R Z4451 u96 96)⟩,⟨⟨(R Z1124 u82 82),Z5818,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2083,Z7076,Z2083,Z2083⟩,Z3353,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5380,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1401,Z6530,Z1401,Z1401⟩,⟨(R u108 Z2498 108),(R Z7340 u111 111),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3645⟩,⟨⟨(R u79 Z638 79),(R Z5556 u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1701 65),(R Z6791 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7661,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3858⟩,⟨⟨(R Z887 u20 20),(R (R Z5669 u100 100) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z6925,Z1924,Z1924⟩,(R u57 Z3021 57),(R Z4543 u120 120)⟩,⟨⟨Z1198,(R Z5866 u120 120),Z1198,Z1198⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7145,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3428,Z5045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5202,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R Z5978 u68 68),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u72 72) u87 87) u96 96) u120 120)⟩,⟨(R u108 Z2166 108),Z7151,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3446⟩,⟨⟨(R u7 Z343 7),Z5395,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u12 Z1413 12),Z6578,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u57 Z2518 57),Z7364,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨Z653,Z5570,Z653,Z653⟩,⟨Z1713,(R Z6811 u68 68),Z1713,Z1713⟩,⟨(R (R Z2743 u54 54) u61 61),Z7673,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3864⟩,⟨⟨Z943,(R Z5681 u100 100),Z943,Z943⟩,⟨(R (R Z1945 u46 46) u54 54),Z6940,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 (R u121 Z3045 121) 127),Z4567⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5243 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6094,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2241 u111 111),Z7196,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3503⟩,⟨⟨(R u12 Z452 12),(R Z5433 u96 96),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1481,(R Z6714 u68 68),Z1481,Z1481⟩,⟨(R (R Z2582 u54 54) u58 58),Z7448,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3718⟩,⟨⟨Z691,(R (R Z5605 u96 96) u120 120),Z691,Z691⟩,⟨Z1763,(R Z6856 u68 68),Z1763,Z1763⟩,⟨(R u126 Z2807 126),Z7754,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4227⟩,⟨⟨Z1046,(R Z5714 u120 120),Z1046,Z1046⟩,⟨Z1969,Z6993,Z1969,Z1969⟩,(R Z3119 u128 128),(R Z4721 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5305,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1347,Z6286,Z1347,Z1347⟩,⟨(R (R Z2342 u111 111) u125 125),Z7252,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3550⟩,⟨⟨(R Z492 u76 76),(R Z5478 u120 120),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1553,(R Z6741 u68 68),Z1553,Z1553⟩,⟨Z2634,(R Z7505 u82 82),Z2634,Z2634⟩,Z3778⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5623 u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6885,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u64 Z2895 64),Z7810,(R u64 Z2895 64),(R u64 Z2895 64)⟩,Z4383⟩,⟨⟨Z1088,(R Z5776 u120 120),Z1088,Z1088⟩,⟨Z2041,Z7061,Z2041,Z2041⟩,(R u64 (R u62 Z3278 62) 64),(R Z4966 u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5346 u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1388,Z6422,Z1388,Z1388⟩,⟨Z2402,Z7285,Z2402,Z2402⟩,Z3593⟩,⟨⟨(R (R u12 Z569 12) u44 44),(R Z5521 u100 100),(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨(R Z1627 u30 30),(R Z6772 u68 68),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2672,Z7612,Z2672,Z2672⟩,Z3825⟩,⟨⟨(R u65 Z849 65),(R (R Z5644 u96 96) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z6903 u82 82),Z1879,Z1879⟩,(R u121 Z2956 121),(R Z4471 u100 100)⟩,⟨⟨(R u7 Z1135 7),Z5826,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z7101,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373,Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5216,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),(R Z5998 u68 68),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z7158,Z2180,Z2180⟩,Z3455⟩,⟨⟨(R u1 Z398 1),Z5403,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1429 84),Z6626,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2538 121),Z7381,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3675⟩,⟨⟨(R Z673 u30 30),(R (R Z5588 u96 96) u100 100),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1729,(R Z6821 u68 68),Z1729,Z1729⟩,⟨Z2755,Z7699,Z2755,Z2755⟩,Z3881⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5690 u100 100) u120 120),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1951,(R Z6954 u82 82),Z1951,Z1951⟩,(R u127 (R u121 Z3055 121) 127),Z4623⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5261,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6142,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2280 108),(R Z7203 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3519⟩,⟨⟨Z472,(R Z5437 u96 96),Z472,Z472⟩,⟨(R Z1495 u125 125),(R Z6719 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2592,Z7462,Z2592,Z2592⟩,Z3733⟩,⟨⟨Z696,(R Z5610 u96 96),Z696,Z696⟩,⟨Z1768,(R Z6861 u68 68),Z1768,Z1768⟩,⟨(R Z2821 u120 120),Z7770,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4247⟩,⟨⟨Z1056,Z5725,Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z7016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3207 126),(R Z4934 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5324 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1364,Z6326,Z1364,Z1364⟩,⟨(R (R Z2347 u111 111) u125 125),Z7266,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3568⟩,⟨⟨(R u79 Z538 79),Z5490,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1577 u15 15) u63 63),(R Z6749 u68 68),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨Z2651,(R Z7515 u82 82),Z2651,Z2651⟩,Z3786⟩,⟨⟨(R u12 Z770 12),(R Z5628 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1824,Z6889,Z1824,Z1824⟩,⟨(R Z2901 u54 54),Z7825,(R Z2901 u54 54),(R Z2901 u54 54)⟩,(R (R Z4423 u96 96) u100 100)⟩,⟨⟨Z1104,(R Z5793 u120 120),Z1104,Z1104⟩,⟨Z2052,(R Z7068 u82 82),Z2052,Z2052⟩,Z3321,(R (R Z4979 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5350 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1392,Z6446,Z1392,Z1392⟩,⟨(R (R Z2425 u15 15) u63 63),Z7302,(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,Z3608⟩,⟨⟨(R Z620 u15 15),(R Z5527 u100 100),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),(R Z6782 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z7633,Z2680,Z2680⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R (R Z5650 u96 96) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z6910,Z1905,Z1905⟩,(R u121 Z2963 121),(R Z4499 u100 100)⟩,⟨⟨(R u7 Z1143 7),(R Z5847 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z7122,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3384,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5232 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1271 121),(R (R Z6018 u68 68) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2210 u44 44),Z7166,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3472⟩,⟨⟨(R u65 Z422 65),Z5410,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1459,Z6650,Z1459,Z1459⟩,⟨(R u121 Z2547 121),Z7390,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5592 u96 96) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1755,(R Z6834 u68 68),Z1755,Z1755⟩,⟨Z2764,Z7713,Z2764,Z2764⟩,Z4091⟩,⟨⟨(R u84 Z1014 84),(R (R Z5695 u100 100) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1955,Z6972,Z1955,Z1955⟩,(R u121 Z3059 121),(R Z4663 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5282 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1326,Z6190,Z1326,Z1326⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7221,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3527⟩,⟨⟨Z484,(R Z5441 u96 96),Z484,Z484⟩,⟨(R Z1499 u125 125),(R Z6725 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2610 u82 82),Z7469,(R Z2610 u82 82),(R Z2610 u82 82)⟩,Z3741⟩,⟨⟨Z702,(R (R Z5614 u96 96) u120 120),Z702,Z702⟩,⟨Z1779,(R Z6867 u68 68),Z1779,Z1779⟩,⟨(R Z2851 u63 63),(R Z7784 u111 111),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4283⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5741,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u7 Z1990 7),Z7042,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 Z3255 127),Z4943⟩⟩,⟨⟨⟨Z267,Z5333,Z267,Z267⟩,⟨Z1370,(R Z6358 u82 82),Z1370,Z1370⟩,⟨(R u126 Z2384 126),Z7272,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3574⟩,⟨⟨(R u12 Z549 12),(R Z5503 u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6756 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2661,(R Z7533 u82 82),Z2661,Z2661⟩,Z3801⟩,⟨⟨(R Z782 u15 15),(R Z5633 u96 96),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1831,Z6893,Z1831,Z1831⟩,⟨(R u57 Z2946 57),(R Z7846 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4439 u96 96)⟩,⟨⟨Z1116,(R Z5808 u120 120),Z1116,Z1116⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),Z7072,(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,Z3337,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5375,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u12 Z1397 12),Z6506,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u108 Z2491 108),Z7332,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3613⟩,⟨⟨(R u79 Z629 79),Z5540,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1695 65),(R Z6787 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2696 84),Z7646,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3840⟩,⟨⟨Z882,(R Z5661 u100 100),Z882,Z882⟩,⟨(R (R Z1921 u69 69) u103 103),Z6919,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u126 (R u121 Z2997 121) 126),Z4527⟩,⟨⟨Z1182,(R Z5857 u120 120),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z7132,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390,Z5040⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5237 u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1279 121),Z6034,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2219 108),Z7191,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3495⟩,⟨⟨(R u65 Z431 65),(R Z5428 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6686,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2556,Z7438,Z2556,Z2556⟩,Z3712⟩,⟨⟨Z686,(R (R Z5596 u96 96) u100 100),Z686,Z686⟩,⟨(R Z1759 u100 100),(R Z6843 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2770 u125 125),Z7742,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4203 u96 96)⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z5702 u100 100) u120 120),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z1963,Z6981,Z1963,Z1963⟩,(R (R Z3095 u44 44) u58 58),Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5292,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1339 u82 82),Z6210,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2310,Z7242,Z2310,Z2310⟩,Z3534⟩,⟨⟨(R Z488 u76 76),Z5466,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1544 126),(R Z6733 u68 68),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2620,Z7477,Z2620,Z2620⟩,Z3756⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5619 u96 96),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z6875 u68 68) u111 111),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2885,Z7801,Z2885,Z2885⟩,Z4339⟩,⟨⟨Z1076,(R Z5765 u120 120),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z7047,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z4950⟩⟩,⟨⟨⟨Z272,(R Z5342 u96 96),Z272,Z272⟩,⟨Z1377,(R Z6382 u82 82),Z1377,Z1377⟩,⟨(R u126 Z2391 126),Z7278,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3582⟩,⟨⟨(R u12 Z557 12),(R Z5513 u96 96),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u64 Z1615 64),(R (R Z6761 u68 68) u111 111),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2667,Z7591,Z2667,Z2667⟩,Z3808⟩,⟨⟨(R u1 Z814 1),(R Z5638 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u44 44),(R Z6898 u111 111),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z2951 121),(R Z4455 u96 96)⟩,⟨⟨(R Z1125 u82 82),Z5819,(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨(R u57 Z2086 57),Z7077,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355,(R (R Z4999 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5382,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u12 Z1404 12),Z6542,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2504 u111 111) u128 128),Z7345,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3649⟩,⟨⟨(R u79 Z641 79),Z5559,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u65 Z1703 65),(R (R Z6794 u68 68) u82 82),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z7662,Z2719,Z2719⟩,Z3859⟩,⟨⟨Z917,(R Z5670 u100 100),Z917,Z917⟩,⟨Z1925,Z6926,Z1925,Z1925⟩,(R u57 Z3022 57),Z4547⟩,⟨⟨(R Z1203 u20 20),(R Z5869 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7146,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3433,(R Z5048 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5205 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1235,(R Z5986 u68 68),Z1235,Z1235⟩,⟨Z2171,Z7152,Z2171,Z2171⟩,Z3447⟩,⟨⟨(R u7 Z344 7),Z5399,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1416 u20 20),Z6602,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u57 Z2521 57),Z7372,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3671⟩,⟨⟨Z654,Z5575,Z654,Z654⟩,⟨Z1723,(R Z6812 u68 68),Z1723,Z1723⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7675 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3866⟩,⟨⟨(R u84 Z945 84),(R Z5682 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6941,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3046 121),Z4575⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5244 u96 96) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6114 u82 82),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2269 108),Z7197,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3505⟩,⟨⟨(R u12 Z453 12),(R Z5434 u96 96),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1485,(R Z6715 u68 68),Z1485,Z1485⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7450 u111 111),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3719⟩,⟨⟨Z692,(R Z5606 u96 96),Z692,Z692⟩,⟨(R Z1764 u100 100),(R Z6857 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2815 126),(R Z7756 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4231⟩,⟨⟨Z1047,Z5715,Z1047,Z1047⟩,⟨Z1971,Z6995,Z1971,Z1971⟩,(R u126 Z3204 126),(R Z4723 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5310 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1349,(R Z6294 u82 82),Z1349,Z1349⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7254 u111 111),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3563⟩,⟨⟨Z493,Z5481,Z493,Z493⟩,⟨Z1554,(R Z6742 u68 68),Z1554,Z1554⟩,⟨Z2645,(R Z7506 u82 82),Z2645,Z2645⟩,Z3780⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z5625 u96 96),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1819,Z6886,Z1819,Z1819⟩,⟨(R u64 Z2896 64),(R Z7815 u111 111),(R u64 Z2896 64),(R u64 Z2896 64)⟩,Z4391⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5777,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2042,Z7062,Z2042,Z2042⟩,(R u64 (R u62 Z3279 62) 64),Z4972⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5347 u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1389,Z6426,Z1389,Z1389⟩,⟨Z2412,Z7295,Z2412,Z2412⟩,Z3594⟩,⟨⟨Z599,(R Z5522 u100 100),Z599,Z599⟩,⟨Z1659,(R Z6773 u68 68),Z1659,Z1659⟩,⟨Z2674,Z7613,Z2674,Z2674⟩,Z3827⟩,⟨⟨(R u65 Z851 65),(R Z5645 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z6905,Z1894,Z1894⟩,(R u121 Z2957 121),(R Z4475 u100 100)⟩,⟨⟨(R u7 Z1137 7),(R Z5835 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z7102,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3375,(R Z5018 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5219 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1265 121),(R Z6002 u68 68),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R Z7160 u111 111),Z2187,Z2187⟩,Z3456⟩,⟨⟨(R u65 Z415 65),(R Z5405 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1435 84),Z6630,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2541 121),Z7383,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5589 u96 96) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1743,(R Z6823 u68 68),Z1743,Z1743⟩,⟨Z2757,Z7705,Z2757,Z2757⟩,Z4059⟩,⟨⟨(R u84 Z1001 84),(R Z5691 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1952,(R Z6957 u82 82),Z1952,Z1952⟩,(R u127 (R u121 Z3056 121) 127),(R Z4639 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5270,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1315,Z6150,Z1315,Z1315⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7204 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3521⟩,⟨⟨Z473,(R Z5438 u96 96),Z473,Z473⟩,⟨(R Z1496 u125 125),(R Z6720 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2598,Z7463,Z2598,Z2598⟩,Z3737⟩,⟨⟨Z699,(R Z5611 u96 96),Z699,Z699⟩,⟨Z1770,(R Z6863 u68 68),Z1770,Z1770⟩,⟨Z2825,Z7774,Z2825,Z2825⟩,(R Z4263 u96 96)⟩,⟨⟨Z1058,Z5730,Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z7022,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3208 126),Z4935⟩⟩,⟨⟨⟨Z247,Z5325,Z247,Z247⟩,⟨Z1365,Z6330,Z1365,Z1365⟩,⟨(R u126 Z2377 126),Z7267,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3569⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5491 u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z6752 u68 68),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨Z2656,(R Z7516 u82 82),Z2656,Z2656⟩,Z3787⟩,⟨⟨(R u12 Z771 12),(R (R Z5629 u96 96) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1825,Z6890,Z1825,Z1825⟩,⟨(R u57 Z2940 57),(R Z7830 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4427 u96 96)⟩,⟨⟨Z1105,Z5794,Z1105,Z1105⟩,⟨Z2055,Z7069,Z2055,Z2055⟩,Z3325,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5360 u100 100) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1393,Z6470,Z1393,Z1393⟩,⟨Z2454,Z7305,Z2454,Z2454⟩,Z3609⟩,⟨⟨(R Z621 u15 15),(R (R Z5529 u100 100) u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1689 65),(R Z6783 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2683,Z7636,Z2683,Z2683⟩,Z3835⟩,⟨⟨(R Z859 u82 82),(R Z5655 u100 100),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1914,Z6911,Z1914,Z1914⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4503 u100 100) u120 120)⟩,⟨⟨(R u7 Z1146 7),(R Z5850 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z7123,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5233,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1274 121),(R Z6022 u68 68),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2212 u44 44),Z7176,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3488⟩,⟨⟨(R u65 Z427 65),(R Z5415 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z6654,Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z7405 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨Z679,(R (R Z5593 u96 96) u100 100),Z679,Z679⟩,⟨Z1756,(R Z6840 u68 68),Z1756,Z1756⟩,⟨(R Z2766 u125 125),(R Z7720 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4095⟩,⟨⟨(R u84 (R (R Z1017 u68 68) u82 82) 84),(R Z5696 u100 100),(R u84 (R (R Z1017 u68 68) u82 82) 84),(R u84 (R (R Z1017 u68 68) u82 82) 84)⟩,⟨Z1957,Z6975,Z1957,Z1957⟩,(R u121 Z3060 121),Z4667⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5285,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1336 u82 82),Z6194,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7227,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3530⟩,⟨⟨Z485,(R (R Z5451 u100 100) u120 120),Z485,Z485⟩,⟨(R u126 Z1533 126),(R Z6726 u68 68),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2611 u82 82),Z7472,(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3750⟩,⟨⟨Z703,(R Z5615 u96 96),Z703,Z703⟩,⟨Z1788,(R Z6869 u68 68),Z1788,Z1788⟩,⟨(R u127 Z2862 127),Z7785,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4303 u120 120)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5750 u120 120),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u7 Z1992 7),Z7043,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z4945⟩⟩,⟨⟨⟨Z268,Z5338,Z268,Z268⟩,⟨Z1372,(R Z6366 u82 82),Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z7273,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3575⟩,⟨⟨(R u12 Z551 12),(R Z5506 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6757 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2663,(R Z7539 u82 82),Z2663,Z2663⟩,Z3803⟩,⟨⟨(R u79 Z788 79),(R Z5634 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1834,Z6894,Z1834,Z1834⟩,(R u57 Z2947 57),(R Z4443 u96 96)⟩,⟨⟨Z1118,(R Z5814 u120 120),Z1118,Z1118⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7074,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3339,(R (R Z4988 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5376,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1398,Z6514,Z1398,Z1398⟩,⟨(R u108 Z2493 108),Z7337,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3615⟩,⟨⟨Z631,Z5544,Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z6788 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2701 84),Z7654,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3841⟩,⟨⟨Z884,(R Z5664 u100 100),Z884,Z884⟩,⟨(R Z1922 u69 69),Z6920,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u126 (R u121 Z2998 121) 126),Z4531⟩,⟨⟨Z1186,Z5858,Z1186,Z1186⟩,⟨Z2131,Z7139,Z2131,Z2131⟩,Z3425,Z5042⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5239 u96 96),Z35,Z35⟩,⟨(R u121 Z1280 121),Z6050,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2223 108),Z7192,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3498⟩,⟨⟨Z436,Z5429,Z436,Z436⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6702 u111 111),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,Z7445,Z2560,Z2560⟩,Z3713⟩,⟨⟨Z687,(R Z5598 u96 96),Z687,Z687⟩,⟨(R Z1760 u100 100),(R (R Z6845 u68 68) u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2771 u125 125),Z7743,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4207 u100 100)⟩,⟨⟨(R u84 (R (R Z1022 u68 68) u82 82) 84),(R Z5703 u100 100),(R u84 (R (R Z1022 u68 68) u82 82) 84),(R u84 (R (R Z1022 u68 68) u82 82) 84)⟩,⟨Z1965,Z6985,Z1965,Z1965⟩,(R u108 Z3105 108),(R Z4699 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5294,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1340 u82 82),Z6214,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7249,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R Z489 u76 76),(R Z5470 u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1545 126),(R Z6737 u68 68),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2623,Z7481,Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5620 u96 96),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6876 u68 68),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u64 Z2886 64),Z7803,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4343⟩,⟨⟨Z1077,Z5766,Z1077,Z1077⟩,⟨Z2030,Z7048,Z2030,Z2030⟩,(R u64 (R u62 Z3275 62) 64),(R Z4953 u96 96)⟩⟩,⟨⟨⟨Z290,(R Z5343 u96 96),Z290,Z290⟩,⟨Z1379,(R Z6394 u82 82),Z1379,Z1379⟩,⟨(R u126 Z2393 126),(R Z7280 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3585⟩,⟨⟨(R u12 Z558 12),(R Z5514 u96 96),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1623,(R Z6762 u68 68),Z1623,Z1623⟩,⟨Z2668,Z7599,Z2668,Z2668⟩,Z3809⟩,⟨⟨(R u1 Z817 1),(R (R Z5640 u96 96) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6899,Z1871,Z1871⟩,(R u121 Z2952 121),(R (R Z4459 u96 96) u120 120)⟩,⟨⟨(R Z1127 u82 82),(R Z5820 u120 120),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u57 Z2089 57),Z7080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5387 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u12 Z1406 12),Z6550,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2507,Z7347,Z2507,Z2507⟩,Z3651⟩,⟨⟨Z644,(R Z5563 u120 120),Z644,Z644⟩,⟨(R u65 Z1704 65),(R (R Z6795 u68 68) u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z7665,Z2735,Z2735⟩,Z3861⟩,⟨⟨(R Z938 u20 20),(R Z5672 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z6927,Z1928,Z1928⟩,(R u57 Z3032 57),Z4555⟩,⟨⟨(R Z1205 u20 20),(R Z5954 u68 68),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7147,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3439,(R Z5051 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24277 ok24277)
