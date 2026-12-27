import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s42265 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 828755800259641370) (lf 90117)) (node (lf 1368103) (lf 7896044218846057807900) (lf 1368103) (lf 1368103)) (node (lf 126458200121478) (lf 1053958868151468104) (lf 126458200121478) (lf 126458200121478)) (node (lf 1126030764498567338) (lf 6272613635771236352008) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 221195) (lf 1053928084040663068) (lf 7453367401470543560740) (lf 221195)) (node (lf 90673421238059478307602444) (lf 1053944574500093992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960776315090) (lf 1130514566271811592) (lf 120960776315090) (lf 120960776315090)) (node (lf 7986667575) (lf 7969903241739952013320) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965446) (lf 1035927979182309430) (lf 972881984928546864) (lf 10256777044239291965446)) (node (lf 1396146124410372118) (lf 963864884029227052) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9224371956382669815962) (lf 1130500274231050272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 104465953816588) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084556) (lf 1035945571099918422) (lf 8560289168072744091736) (lf 990879889489084556)) (node (lf 1441187618913386528) (lf 7896071256936496496698) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 107598678076773038304034852) (lf 1130512371275055172) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3359035) (lf 909834881834975252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597573) (lf 3408249) (lf 7453376403172240179226) (lf 1597573)) (node (lf 26940786663461) (lf 1026906483658915868) (lf 26940786663461) (lf 26940786663461)) (node (lf 12175328513094792527882) (lf 1117021358502264904) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 6494001586253917896712) (lf 16040943791) (lf 16040943791))) (node (node (lf 11610988677) (lf 117656804573224) (lf 104465954029606) (lf 11610988677)) (node (lf 7449468967) (lf 136347495497768) (lf 7449468967) (lf 7449468967)) (node (lf 135804653084887) (lf 1130511268005314572) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153058410315186392) (lf 882782497342128140) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563942537) (lf 1035930175722176523) (lf 122058542874718) (lf 14563942537)) (node (lf 9076653869361651826838) (lf 8412697176895033917484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087631) (lf 1130531060825522212) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 7969903243938975268876) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 1035953267681312868) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8486457139288823463994) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 5903588682303826657288) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 7453178242589612261398) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 7453250305681208459296) (lf 4630585349)) (node (lf 58827831894059) (lf 9150566931048665137180) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 8634058128869695373398) (lf 5302214727) (lf 5302214727)) (node (lf 958547) (lf 828759097586614280) (lf 958547) (lf 958547))) (node (node (lf 1302663) (lf 819749699509993516) (lf 8781532975879558823974) (lf 1302663)) (node (lf 35737416605737) (lf 1035953265466703912) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014640652382) (lf 7305604284502109274124) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85231410240267290920763402) (lf 1053947875249963072) (lf 999917876880851032) (lf 85231410240267290920763402)) (node (lf 1414163272302936090) (lf 7822284278442500816950) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6376103969) (lf 1130511270018580522) (lf 6376103969) (lf 6376103969)) (node (lf 3391779) (lf 104464342319124) (lf 3391779) (lf 3391779))) (node (node (lf 1335331) (lf 85766739132444) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 954868679756546112) (lf 55531042021443) (lf 55531042021443)) (node (lf 1908841) (lf 792708304429285384) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 104465953898518) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 864776899690758172) (lf 8560181050895361425440) (lf 581639)) (node (lf 8633913990596238000266) (lf 1053936877918584872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14295916691) (lf 9150639029324633423974) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 909831587460890632) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1053936877918584843) (lf 1044936280029069354) (lf 10403111059)) (node (lf 1532083) (lf 837764093523214380) (lf 1532083) (lf 1532083)) (node (lf 52232909905995) (lf 1130494776270176282) (lf 52232909905995) (lf 52232909905995)) (node (lf 3318163) (lf 828753600296828940) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 136348770959432) (lf 1071975471321563224) (lf 8043618172539877081226)) (node (lf 4094009373) (lf 8634031089679745056822) (lf 4094009373) (lf 4094009373)) (node (lf 15369789603) (lf 16845881528) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 882798990016725012) (lf 3309867) (lf 3309867))) (node (node (lf 12013887651) (lf 8486276978811053899804) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 8634040102376557953088) (lf 47833655337027) (lf 47833655337027)) (node (lf 1925227) (lf 7305586267904576503816) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3244399) (lf 8191120065332397817882) (lf 286727)) (node (lf 56628540153895) (lf 9150422815860589019164) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 1035945568885194824) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 7305631303900850290696) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269899) (lf 94560953106443) (lf 828755801064947750) (lf 1269899)) (node (lf 97318390243469) (lf 963875879145439272) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 1130534357481406472) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781975) (lf 8560262102494514708488) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429708439) (lf 1116992772475125814) (lf 7453376415266868084784) (lf 14429708439)) (node (lf 1396180759362191382) (lf 1053936877918814252) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6241869853) (lf 1130512368859136032) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 1044936278015803404) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 1117010363385823243) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744825) (lf 8633941019886220738618) (lf 141300197744825) (lf 141300197744825)) (node (lf 1044961022799544484) (lf 1130525565549002822) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506491) (lf 909835981346619412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3506553) (lf 6125057710773940551712) (lf 1597575)) (node (lf 57727649128487) (lf 7896161312436369653788) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246211) (lf 9150548947436481200212) (lf 15772246211) (lf 15772246211)) (node (lf 17248936169) (lf 7305658325498614562824) (lf 17248936169) (lf 17248936169))) (node (node (lf 253969) (lf 125351036780551) (lf 972878685722574886) (lf 253969)) (node (lf 16040468655) (lf 1035944469373550632) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 1130522263121756172) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 999876089398591500) (lf 2056427) (lf 2056427))) (node (node (lf 118757994446984) (lf 1116994971498381370) (lf 972885284000301124) (lf 118757994446984)) (node (lf 16711622839) (lf 8634103141776224976940) (lf 16711622839) (lf 16711622839)) (node (lf 778271) (lf 138001058676774) (lf 778271) (lf 778271)) (node (lf 3195163) (lf 8560289126291302236172) (lf 3195163) (lf 3195163))) (node (node (lf 8191210140627843104918) (lf 1117018061242564708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5570650179) (lf 8486466146488078221370) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 855760904141242376) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 8560009908611962896406) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 7453277327278972731424) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 8634112140179386712092) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 9150611998930776129622) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 7453277314084833198088) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 7969903258232626429990) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 1117019159478976552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 1130496975025029142) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105593) (lf 6125039685380314759180) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 116557292929096) (lf 909834889619652676) (lf 102815008792731)) (node (lf 105015911276699) (lf 8486367065097252634678) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585318752055656480) (lf 1130525563669954602) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3211559) (lf 1044923081459761172) (lf 3211559) (lf 3211559))) (node (node (lf 3422871587) (lf 1026906483658653724) (lf 3422871587) (lf 3422871587)) (node (lf 11953868501719538221060) (lf 1035933474257174592) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500755017) (lf 909801896485748744) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 999900282413105174) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 963856091224653852) (lf 828753601907441700) (lf 1630343)) (node (lf 33538393350187) (lf 100060390408232) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569923) (lf 137997836255240) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 1071961174046523400) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 837769590141796363) (lf 8781541985277836836906) (lf 14161240211)) (node (lf 12282388643) (lf 8412553061706957799468) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625000986) (lf 138001058578458) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3547567) (lf 7453232280287582666764) (lf 3547567) (lf 3547567))) (node (node (lf 33537319477275) (lf 981901276328181844) (lf 8560181070686570725444) (lf 33537319477275)) (node (lf 105015911309471) (lf 8486466144289054965814) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 138003608961118) (lf 15772442819) (lf 15772442819)) (node (lf 3440941) (lf 882802288551657492) (lf 3440941) (lf 3440941))) (node (node (lf 55528088969251) (lf 7084369465202851627036) (lf 55528088969251) (lf 55528088969251)) (node (lf 56630687899719) (lf 8634058116775067467840) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930565173291) (lf 8559964864919107715080) (lf 59930565173291) (lf 59930565173291)) (node (lf 3457381) (lf 7969714100451206758426) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 891813891624452122) (lf 286739)) (node (lf 88859811120682653817520134) (lf 8043645193033766928412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 1035947767908483144) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960551) (lf 8781370829800298774536) (lf 7449960551) (lf 7449960551))) (node (node (lf 15944059559941) (lf 102258474024971) (lf 8191120071929467584550) (lf 15944059559941)) (node (lf 95119165653132) (lf 1053947873035026472) (lf 95119165653132) (lf 95119165653132)) (node (lf 47834326425623) (lf 1130491476795719692) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 693631310173995020) (lf 2039929) (lf 2039929))) (node (node (lf 7896026205551422750854) (lf 102263910105146) (lf 8191264192615101841456) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 8412670155297269645356) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 1130534359092019232) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 999903580276899852) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 1026940571136852058) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 981886979388538938) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 1130525565817438282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 972888576092618772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3375485) (lf 7453223284083444187168) (lf 1335443)) (node (lf 57727112224777) (lf 9150539909450900865052) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663173) (lf 9150566961834990714964) (lf 1663173) (lf 1663173)) (node (lf 17248936113) (lf 8560036922513145774088) (lf 17248936113) (lf 17248936113))) (node (node (lf 385035) (lf 126452897726504) (lf 891817190964641830) (lf 385035)) (node (lf 12819226791) (lf 1026938369496236072) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571270) (lf 137999044263956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 893021) (lf 7231799293808627335180) (lf 893021) (lf 893021))) (node (node (lf 118759605141640) (lf 105562444988480) (lf 909835988728627270) (lf 118759605141640)) (node (lf 1581241) (lf 7084387493895012302902) (lf 1581241) (lf 1581241)) (node (lf 6376087583) (lf 909818392046288934) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 909809593067159572) (lf 3375389) (lf 3375389))) (node (node (lf 35736342732817) (lf 1117019159478976523) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 8486484160886587736122) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 7969624018563054534664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 7231871356900223533078) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 85770966990876) (lf 1044936279357980704) (lf 13221568645)) (node (lf 129204227498147) (lf 837764092583575592) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107603027) (lf 8486529214475047567450) (lf 6107603027) (lf 6107603027)) (node (lf 13651122103079349665842) (lf 882806691161735176) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3288473609) (lf 954857684640038923) (lf 8560262118987189125158) (lf 3288473609)) (node (lf 12953460911) (lf 819749695013699628) (lf 12953460911) (lf 12953460911)) (node (lf 8120901705) (lf 1130511268676403222) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 7305631306099873546252) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 125353386082376) (lf 999907981678854214) (lf 120409073885339)) (node (lf 1126004372998013082) (lf 963870381587365942) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859683) (lf 138001461411888) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 101166210138132) (lf 3326247) (lf 3326247))) (node (node (lf 87650737709102135901454371) (lf 6715389547731715719196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377182403) (lf 8043735284817523802176) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738601) (lf 1071931485487005704) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473755) (lf 7305793441184017317910) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 981870490002604060) (lf 828759099465662500) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 1035927976698888232) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 1130493675550572552) (lf 46734814781461) (lf 46734814781461)) (node (lf 991351) (lf 8191237149027105013768) (lf 991351) (lf 991351))) (node (node (lf 1243008891726479364) (lf 100064618414134) (lf 104465954111536) (lf 1243008891726479364)) (node (lf 12416606373) (lf 7822284272944942678060) (lf 12416606373) (lf 12416606373)) (node (lf 122610379350171) (lf 1130514567479771162) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 855777397084340236) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477269) (lf 1035944469373550603) (lf 8191264204709729747014) (lf 33537319477269)) (node (lf 864796144299262110) (lf 8634058111277509328950) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139264581) (lf 138001998397510) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211569) (lf 12752191508) (lf 3211569) (lf 3211569))) (node (node (lf 11611185315) (lf 8043600157037493141532) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 9150611986836148224064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535475786) (lf 828747002958528520) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408231) (lf 6272640667264605274138) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 909831588668850202) (lf 1106053)) (node (lf 1035923583015338118) (lf 9150449837458353291292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101532535098123534404) (lf 1053967664244621384) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7449927759) (lf 7305649318299359805448) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652997286160605194) (lf 9060286504) (lf 7231916401692590342182) (lf 9887652997286160605194)) (node (lf 3288719399) (lf 119852807815208) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 1130496974353940492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988130267224) (lf 765688905285664780) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416376969) (lf 981886979388424203) (lf 107764891713604) (lf 12416376969)) (node (lf 135802505322647) (lf 8043744281021662281772) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832803997) (lf 138001058660388) (lf 14832803997) (lf 14832803997)) (node (lf 3326229) (lf 7453376395475658784780) (lf 3326229) (lf 3326229))) (node (node (lf 12819112095) (lf 1053962168901124186) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119008) (lf 1116994970222919738) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118798886) (lf 1130534363252768862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 1044957166320730132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3473789) (lf 7305658338692754096160) (lf 1089541)) (node (lf 1400875) (lf 9150548916650155622428) (lf 1400875) (lf 1400875)) (node (lf 1810629) (lf 9150621005030519259220) (lf 1810629) (lf 1810629)) (node (lf 1908913) (lf 855777396815904776) (lf 1908913) (lf 1908913))) (node (node (lf 647215) (lf 128652189450280) (lf 1044939578295517222) (lf 647215)) (node (lf 1450033) (lf 1026940568519524392) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 138001997414420) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105595) (lf 6125012663782550487052) (lf 2105595) (lf 2105595))) (node (node (lf 50029725442067) (lf 1026926277485690944) (lf 1071965575314260038) (lf 50029725442067)) (node (lf 1531963) (lf 8412553067204515938358) (lf 1531963) (lf 1531963)) (node (lf 14967062686) (lf 1130534359494672422) (lf 14967062686) (lf 14967062686)) (node (lf 3178785) (lf 882790193923571732) (lf 3178785) (lf 3178785))) (node (node (lf 106113677910173) (lf 774704900767809564) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235342531) (lf 9150611983537613340730) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 675614712372822024) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293515) (lf 7453250300183650320406) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 819740903416971292) (lf 7305793446681575456800) (lf 1105927)) (node (lf 129205167022243) (lf 963864884028997672) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107586627) (lf 9150621008329054142554) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 999900281473581064) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 981879286095626284) (lf 882806693443436586) (lf 1812111379)) (node (lf 3959873587) (lf 8486322023603420708908) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 1130531059885998102) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 6493992581253686394892) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 126453166161992) (lf 1044946176975896650) (lf 6862900449933387776138)) (node (lf 4094124077) (lf 1053942375476953142) (lf 4094124077) (lf 4094124077)) (node (lf 6913024067) (lf 1130525564072607792) (lf 6913024067) (lf 6913024067)) (node (lf 3162411) (lf 999890383049900052) (lf 3162411) (lf 3162411))) (node (node (lf 15235063971) (lf 7822194192156302082076) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 9150539929242110165056) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 6272568599774962565128) (lf 15638257893) (lf 15638257893)) (node (lf 3375457) (lf 8560181045397803286550) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205152083120300038) (lf 1035913685262712860) (lf 882806693040783396) (lf 9740205152083120300038)) (node (lf 59926672416781) (lf 102259413696552) (lf 59926672416781) (lf 59926672416781)) (node (lf 102762974726248130400632852) (lf 138001058430984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974951) (lf 7969885227341442498568) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 963870385144250422) (lf 972878686393663536) (lf 1237015)) (node (lf 1507492) (lf 8486367059599694495788) (lf 1507492) (lf 1507492)) (node (lf 9224371956933029675210) (lf 1130534358689366042) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 7305703363693911605260) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1117009265149542484) (lf 8781695123058330501190) (lf 121506572230797)) (node (lf 35738221944865) (lf 9150620988537844842550) (lf 35738221944865) (lf 35738221944865)) (node (lf 107598678076773038304280644) (lf 122058542325854) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359031) (lf 127555697704980) (lf 3359031) (lf 3359031))) (node (node (lf 15369347237) (lf 9150404801462079504412) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 963886874261880904) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 7453178234893030866952) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342697) (lf 7305658335394219212826) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 855777398023864346) (lf 155653)) (node (lf 25841275035683) (lf 8043618171436002656284) (lf 25841275035683) (lf 25841275035683)) (node (lf 1035945575395639430) (lf 1117009263874179144) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126029114627145898) (lf 6493974564656153624584) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 352267) (lf 1116978478555529244) (lf 7453376408669798318116) (lf 352267)) (node (lf 97318390292645) (lf 1116994970222805032) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960574963908) (lf 1130522262853320712) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130791) (lf 8191264170624869285896) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 1053942375476805643) (lf 1044939578966605872) (lf 84023517546408279781031942)) (node (lf 1396180759362289702) (lf 981879282807144492) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1810525) (lf 138001058627616) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 891813890684928012) (lf 3162383) (lf 3162383))) (node (node (lf 120956816408716) (lf 1035945568885194763) (lf 8781695132953935151192) (lf 120956816408716)) (node (lf 1441187618913386528) (lf 8043645209526441345082) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 128108474179749) (lf 1130522266879852612) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 972885277557686292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138823) (lf 3424633) (lf 8191264180520473935898) (lf 1138823)) (node (lf 22542605918217) (lf 1035913683047874588) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063694858) (lf 8412679184486756958292) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040911023) (lf 828753600028393480) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 117657073008680) (lf 882806693175001126) (lf 11611119757)) (node (lf 11879702699) (lf 963886874261880872) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 1130512367516958732) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153058410315186360) (lf 891789696731086860) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14564139169) (lf 1035930178205564986) (lf 127556101013608) (lf 14564139169)) (node (lf 9076653868811560468630) (lf 8486484153190006341676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1130534359360454692) (lf 778331) (lf 778331)) (node (lf 3293463) (lf 8191264172823892541452) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 1035953265466703883) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 8634031091878768312378) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 6124949611188743929864) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 7231844335302459260950) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 8560054950105794822176) (lf 1409392645)) (node (lf 58827831861283) (lf 8486529180390187106332) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989323) (lf 9150566962934502342742) (lf 6375989323) (lf 6375989323)) (node (lf 958515) (lf 855780695350837256) (lf 958515) (lf 958515))) (node (node (lf 1433735) (lf 837764092583575559) (lf 7453376409769309945894) (lf 1433735)) (node (lf 26941055115281) (lf 1053967664244621352) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426882133) (lf 1130491477466808342) (lf 66526426882133) (lf 66526426882133)) (node (lf 25636552814) (lf 7453178237092054122508) (lf 25636552814) (lf 25636552814))) (node (node (lf 85232590831888008332066826) (lf 1116998268757737479) (lf 1071978769453793374) (lf 85232590831888008332066826)) (node (lf 11584825526706189451290) (lf 7896071254737473241142) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376071201) (lf 1130512369530224682) (lf 6376071201) (lf 6376071201)) (node (lf 3195173) (lf 891800691847462932) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 954848888546983964) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 963875879145504832) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 101164196724744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 891813891356016662) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 85771235688476) (lf 7969903254934091546656) (lf 1122439)) (node (lf 8633913991695749628042) (lf 1116987273641295912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698602707) (lf 137998776573974) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 972881982244192264) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1053936880133685292) (lf 909831589742592042) (lf 12013723795)) (node (lf 1466531) (lf 7822257251347178405932) (lf 1466531) (lf 1466531)) (node (lf 52232909905947) (lf 765696606900404250) (lf 52232909905947) (lf 52232909905947)) (node (lf 3350935) (lf 855775198061051916) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 963886877550231636) (lf 1071978769856446558) (lf 1286173)) (node (lf 106115691405487) (lf 9150539923744552026166) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772475619) (lf 138001998348358) (lf 15772475619) (lf 15772475619)) (node (lf 3326251) (lf 909820588183601172) (lf 3326251) (lf 3326251))) (node (node (lf 15235113123) (lf 8633850931400998748188) (lf 15235113123) (lf 15235113123)) (node (lf 56629748359235) (lf 9150548936441364922432) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084363) (lf 7453160220494521352200) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 855771900465643546) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 7453277323980437848090) (lf 155659)) (node (lf 30239724199971) (lf 864776895194464284) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745223) (lf 1053959967663112264) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693613) (lf 7453205256490795139080) (lf 7315693613) (lf 7315693613))) (node (node (lf 1400971) (lf 94567328481320) (lf 855777398829170726) (lf 1400971)) (node (lf 792728653582860428) (lf 981890277923356712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 137998104690700) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 8560289124092278980616) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 864793387331960843) (lf 7969885249331675054128) (lf 14429905047)) (node (lf 105015777091751) (lf 1116987273641525292) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 1130514567882424352) (lf 761941) (lf 761941)) (node (lf 3293455) (lf 891817189219811340) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 1117010364661170262) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 9150449853951027707962) (lf 106115691323553) (lf 106115691323553)) (node (lf 125909249589412) (lf 1130531063107223622) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522875) (lf 972886377069330452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3539321) (lf 6272631663363885400096) (lf 1204363)) (node (lf 57727112241161) (lf 8043735265026314502172) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772377291) (lf 8412697198885266473044) (lf 15772377291) (lf 15772377291)) (node (lf 1958121) (lf 7453232278088559411208) (lf 1958121) (lf 1958121))) (node (node (lf 385041) (lf 125353386082344) (lf 999900283486847014) (lf 385041)) (node (lf 11745452199) (lf 1053958868151468072) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 1130525561656688652) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056411) (lf 1044912086343385100) (lf 2056411) (lf 2056411))) (node (node (lf 118759605141654) (lf 105557948628999) (lf 999906881764573252) (lf 118759605141654)) (node (lf 12953526455) (lf 9150611975841031946284) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 138001461329958) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 101165136265236) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 1053968763756265483) (lf 1318945) (lf 1318945)) (node (lf 6644392003) (lf 8634040099078023069754) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526599) (lf 7231754255613330292744) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 7453223278585886048278) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 8560081971703559094304) (lf 4630683653)) (node (lf 102816082665643) (lf 9150620974244193681436) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 8634112172065223917654) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 7969786148149640167432) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 864785695783780396) (lf 8191264187117543702566) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 1117021358502264872) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973385289) (lf 1130500273559961622) (lf 5973385289) (lf 5973385289)) (node (lf 17249018049) (lf 6493974566855176880140) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194837147) (lf 117656804573256) (lf 972885284402954308) (lf 120407194837147)) (node (lf 105015911211163) (lf 8633941017687197483062) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520355475488) (lf 1130531061228175402) (lf 193520355475488) (lf 193520355475488)) (node (lf 3227943) (lf 909817289648668692) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 1035913683047612444) (lf 6644097059) (lf 6644097059)) (node (lf 11953940565910645915652) (lf 1053947873035092032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500754985) (lf 972852292208459784) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 1044936278686892054) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 963856091493089308) (lf 7453232293481722200100) (lf 1122313)) (node (lf 26941055131661) (lf 954863182198259752) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1130485978969063432) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 7305793433487435923464) (lf 958565) (lf 958565))) (node (node (lf 945853788618670227) (lf 837769595577647158) (lf 8191264189316566958122) (lf 945853788618670227)) (node (lf 12282388627) (lf 8633913990591875072044) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955624935450) (lf 138001461231642) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3383707) (lf 8191102043237306908684) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521691) (lf 1026937269984591883) (lf 8781541999571487998020) (lf 51129505521691)) (node (lf 7084410014100092207262) (lf 8634040096878999814198) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15772442787) (lf 138004280049768) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 891809487940616212) (lf 3457325) (lf 3457325))) (node (node (lf 55528357437477) (lf 819740898920677404) (lf 55528357437477) (lf 55528357437477)) (node (lf 47834057990211) (lf 9150566950839874437184) (lf 47834057990211) (lf 47834057990211)) (node (lf 59930564976683) (lf 5903651732698609958920) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 8560009910810986151962) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 909828290133966874) (lf 548883)) (node (lf 88859811120685952419553286) (lf 8412580074508629049372) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 1053962166686400584) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 6125057697579801018376) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 80999653353768227677749252) (lf 102263909990440) (lf 8781415882289246978086) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 1116998268757737512) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641372183) (lf 1130493675819008012) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 720652908340871180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805764233) (lf 954865381221548043) (lf 8560199074089963962416) (lf 10805764233)) (node (lf 105015642841255) (lf 8486457131592242069548) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810651) (lf 1130494776941264932) (lf 1810651) (lf 1810651)) (node (lf 3227925) (lf 7305793435686459179020) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 1035947770123173978) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695649) (lf 1026922976333332538) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029942616103) (lf 1130531063375659082) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 999910174259494932) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3391869) (lf 6494001599448057430048) (lf 1597587)) (node (lf 57727649128457) (lf 8412679153700431380508) (lf 57727649128457) (lf 57727649128457)) (node (lf 1810635) (lf 8634103163766457532500) (lf 1810635) (lf 1810635)) (node (lf 1958065) (lf 8781397851398063046664) (lf 1958065) (lf 1958065))) (node (node (lf 647179) (lf 126453166161960) (lf 909831589474156582) (lf 647179)) (node (lf 16040452263) (lf 1035945568885194792) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 137999446966292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 892989) (lf 7305586270103599759372) (lf 892989) (lf 892989))) (node (node (lf 1269787) (lf 981890277923356679) (lf 972886383511928902) (lf 1269787)) (node (lf 16711688377) (lf 837769591081353270) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 1130514568285077542) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391773) (lf 1044917583901540372) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 1117019160754192486) (lf 4362346525) (lf 4362346525)) (node (lf 15235326147) (lf 8634058113476532584506) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 8190984947447971807240) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 7305658333195195957270) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 774704900767711243) (lf 891817190561988640) (lf 11074117765)) (node (lf 129205167038635) (lf 864785690750451752) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704933443) (lf 8634103167064992415834) (lf 5704933443) (lf 5704933443)) (node (lf 2056439) (lf 891813890416492552) (lf 2056439) (lf 2056439))) (node (node (lf 3288604689) (lf 954857688331354156) (lf 828759099868315690) (lf 3288604689)) (node (lf 12953460909) (lf 7822239236948668891180) (lf 12953460909) (lf 12953460909)) (node (lf 136903762043093) (lf 1130512368188047382) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 7453205258689818394636) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776339) (lf 125353654517832) (lf 1044943977952641094) (lf 102815008776339)) (node (lf 1126002723126591642) (lf 981884780365283382) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6913040483) (lf 1130511270421233712) (lf 6913040483) (lf 6913040483)) (node (lf 3424553) (lf 882796790993436692) (lf 3424553) (lf 3424553))) (node (node (lf 11208532131) (lf 6862963500321660567580) (lf 11208532131) (lf 11208532131)) (node (lf 15369674949) (lf 8412670166292385923136) (lf 15369674949) (lf 15369674949)) (node (lf 57731139051561) (lf 5682272789415183171592) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 7453367393773962166294) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 1026906486007955484) (lf 7453277329477995986980) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 1053942375476805672) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133264076869) (lf 1130494775062216712) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147495) (lf 8560172030501967134728) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 100064886849590) (lf 882806693846089776) (lf 10182981046450943836164)) (node (lf 12349489316) (lf 7896071249239915102252) (lf 12349489316) (lf 12349489316)) (node (lf 122610245066907) (lf 999883787524096026) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280084) (lf 1053958870097805396) (lf 8560199086184591867974) (lf 85837127663781805736280084)) (node (lf 864796144030826654) (lf 9150566945342316298294) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 59930162520133) (lf 111063426048074) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244337) (lf 108863999754260) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565667) (lf 8412535038512355262492) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 8634112159970596012096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535475754) (lf 855768600722751496) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424615) (lf 828753601236353050) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 972881983452151834) (lf 1138821)) (node (lf 1035927981061849222) (lf 954848888547246108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 1117018059967332424) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7453223270889304653832) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997285959254020) (lf 9328721960) (lf 7453277330577507614758) (lf 9887652997285959254020)) (node (lf 7449485359) (lf 125351037042728) (lf 7449485359) (lf 7449485359)) (node (lf 103367511405016791359471638) (lf 1130500272888872972) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303956185305) (lf 792710503452540940) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563860617) (lf 981886982677020730) (lf 108864403341382) (lf 14563860617)) (node (lf 7010591510958326464662) (lf 8412679162496524402732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 138001461313572) (lf 1810589) (lf 1810589)) (node (lf 3162391) (lf 7969885229540465754124) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 1117012563415990362) (lf 14966595743) (lf 14966595743)) (node (lf 1153027620231053472) (lf 7896161328929044070458) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 108203214755541699262988326) (lf 630578715964833800) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178821) (lf 1071984262045827092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3506557) (lf 7453232291282698944544) (lf 872488965)) (node (lf 32438613270563) (lf 8412697168098940895260) (lf 32438613270563) (lf 32438613270563)) (node (lf 1613965) (lf 9150639019429028773972) (lf 1613965) (lf 1613965)) (node (lf 2105521) (lf 7305676339897124077576) (lf 2105521) (lf 2105521))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 7305793449980110340134) (lf 81605370723245044590002182)) (node (lf 26941189365801) (lf 1035947767908483112) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 138002265882644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056413) (lf 6272586616372495335436) (lf 2056413) (lf 2056413))) (node (node (lf 50031738724379) (lf 1035933474257109003) (lf 972888582535184458) (lf 50031738724379)) (node (lf 32439015923739) (lf 8633913996089433210934) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967029918) (lf 1130500274902138922) (lf 14967029918) (lf 14967029918)) (node (lf 3211553) (lf 909811792090447892) (lf 3211553) (lf 3211553))) (node (node (lf 12953329823) (lf 819740897712603164) (lf 12953329823) (lf 12953329823)) (node (lf 8338874188302428700867) (lf 8634112156672061128762) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 693629111150739464) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342667) (lf 7231916392896497319958) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 837755296490422283) (lf 7453367399271520305184) (lf 73735)) (node (lf 6862972516324592599178) (lf 981879282806915112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430150867) (lf 9150639022727563657306) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 1044936277747367944) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 1035922479140667399) (lf 909828291207708714) (lf 1812127763)) (node (lf 3691405331) (lf 8633895976193365557292) (lf 3691405331) (lf 3691405331)) (node (lf 136354006221012) (lf 1130534358420930582) (lf 136354006221012) (lf 136354006221012)) (node (lf 3260675) (lf 7453223273088327909388) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 128651921014856) (lf 1071967774740168778) (lf 8043492070650799079562)) (node (lf 4094124061) (lf 1116992771199664182) (lf 4094124061) (lf 4094124061)) (node (lf 15504023779) (lf 1130531061630828592) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 1044926379994693652) (lf 3195179) (lf 3195179))) (node (node (lf 11476983971) (lf 7895981168451274506268) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 8043744292016778559552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 828744803935240200) (lf 16712016103) (lf 16712016103)) (node (lf 3408225) (lf 8560262110191096102934) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9195012228) (lf 1035913683047514123) (lf 909828290805055524) (lf 9195012228)) (node (lf 90671650296583557193433100) (lf 954865381221548072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 102762974726248130400518164) (lf 138001461084168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974935) (lf 8191246156226359771144) (lf 974935) (lf 974935))) (node (node (lf 10256632915856606773254) (lf 981884783653765174) (lf 1044936280431722544) (lf 10256632915856606773254)) (node (lf 1499191) (lf 8633941012189639344172) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1130493677161185312) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 7453277316283856453644) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 981902375571374166) (lf 8191327257303536304202) (lf 121506840682637)) (node (lf 1441187618913386528) (lf 9150639002936354357302) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 107598678076773038304280612) (lf 138003609010270) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 111063425695764) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565637) (lf 7084387479601361141788) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044291) (lf 981901273039798344) (lf 127008023044291) (lf 127008023044291)) (node (lf 129207851638955) (lf 8191047997842755108872) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 7453232287984164061210) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 7453250302382673575962) (lf 286725)) (node (lf 30239321546787) (lf 8412553052910864777244) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166964805) (lf 981902372551442504) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444022773874507946) (lf 855771899257683976) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 614411) (lf 1116978477548142603) (lf 8191264186018032074788) (lf 614411)) (node (lf 97318390292621) (lf 105557948629032) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960776315076) (lf 1130525561388253192) (lf 120960776315076) (lf 120960776315076)) (node (lf 16712130775) (lf 8560199052099731406856) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671546515) (lf 1053942377691824182) (lf 7453367408067613327408) (lf 10671546515)) (node (lf 1396180759362289686) (lf 1026915279751938092) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 761947) (lf 138001461280800) (lf 761947) (lf 761947)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))) (node (node (lf 120957017759884) (lf 1035945571368353878) (lf 120957017759884) (lf 120957017759884)) (node (lf 106115691389105) (lf 8412580091001303466042) (lf 106115691389105) (lf 106115691389105)) (node (lf 127558718603460) (lf 1130525565414785092) (lf 127558718603460) (lf 127558718603460)) (node (lf 3440955) (lf 1044942872669356052) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204359) (lf 3449251) (lf 8560199061995336056858) (lf 1204359)) (node (lf 57727112241189) (lf 1053928081825792028) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 8486466160781729382484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 855775197792616456) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907278172292) (lf 119852807553035) (lf 891813892429758502) (lf 774704907278172292)) (node (lf 11879702695) (lf 981901273039798312) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 909804098395127820) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315055288) (lf 909804095509004300) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139145) (lf 1053944576715079738) (lf 130854635896942) (lf 14564139145)) (node (lf 12953526455) (lf 8634058105779951190060) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 1130496976098770982) (lf 778327) (lf 778327)) (node (lf 3326231) (lf 8560199054298754662412) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 1035953267949748324) (lf 14966579351) (lf 14966579351)) (node (lf 5570601027) (lf 9150539925943575281722) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 6493884492663606050824) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 7305631311597431685142) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 7231916398394055458848) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 8634103132980131954716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731147) (lf 8486529212276024311894) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 7231916385199915925512) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 837764092583575563) (lf 7969885243834116915238) (lf 1433759)) (node (lf 35737416605713) (lf 1117018059967332392) (lf 35737416605713) (lf 35737416605713)) (node (lf 5973401673) (lf 1130493676490096662) (lf 5973401673) (lf 5973401673)) (node (lf 25636552798) (lf 7969687071156861091852) (lf 25636552798) (lf 25636552798))) (node (node (lf 85232590957989897410068490) (lf 1116998268757737483) (lf 1071984267011932264) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 8043645207327418089526) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6241853473) (lf 1130514568553513002) (lf 6241853473) (lf 6241853473)) (node (lf 3227941) (lf 909815090625380372) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 963856087935942684) (lf 2885984291) (lf 2885984291)) (node (lf 46734143692805) (lf 981890277923422272) (lf 46734143692805) (lf 46734143692805)) (node (lf 57731273498697) (lf 882780298318872584) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 909828289865531414) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 954848891969896476) (lf 8560199065293870940192) (lf 1237127)) (node (lf 1417261) (lf 837769590141796392) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 16845881461) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 999903580008464392) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1116987273641295883) (lf 972881984525893674) (lf 14161207443)) (node (lf 1466515) (lf 7896044227642150830124) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7231871351402665394188) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 963886877818667092) (lf 7453376426261984362564) (lf 18143888236565)) (node (lf 106115691405471) (lf 8043744286519220420662) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 111063023394890) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 1044928579017981972) (lf 3375405) (lf 3375405))) (node (node (lf 8338730055520019054755) (lf 9150359765465805717532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 8412697187890150195264) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030211084331) (lf 7969669054559328321544) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 7305631313796454940698) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 7969786158045244817434) (lf 286731)) (node (lf 88858040197222780681601030) (lf 7822284264148849655836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1117010363385823304) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639370194860933164) (lf 8191075019440519381000) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1663115) (lf 100059182333963) (lf 7305676356389798494246) (lf 1663115)) (node (lf 96768634470564) (lf 1026926274868150312) (lf 96768634470564) (lf 96768634470564)) (node (lf 48934106488855) (lf 1130485979237498892) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 8781695088973470040072) (lf 16577650871) (lf 16577650871))) (node (node (lf 118208171532435) (lf 864793392365174842) (lf 8560181059691454447664) (lf 118208171532435)) (node (lf 105015777091735) (lf 7896161321232462676012) (lf 105015777091735) (lf 105015777091735)) (node (lf 761885) (lf 1130525562998865952) (lf 761885) (lf 761885)) (node (lf 3326223) (lf 909831587729326092) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 1026940570868416602) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744817) (lf 954865381221662778) (lf 141300197744817) (lf 141300197744817)) (node (lf 127558718357668) (lf 1130534361642156102) (lf 127558718357668) (lf 127558718357668)) (node (lf 3350935) (lf 1044943972181000212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3187075) (lf 6493992592248802672672) (lf 1335435)) (node (lf 26940786647049) (lf 8412670146501176623132) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8486484175180238897236) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040927409) (lf 7969741112153366380552) (lf 16040927409) (lf 16040927409))) (node (node (lf 647185) (lf 125351036780555) (lf 1044936279760633894) (lf 647185)) (node (lf 12819226795) (lf 1117009263874179112) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 1130531059214909452) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056379) (lf 1071933684510261260) (lf 2056379) (lf 2056379))) (node (node (lf 118759605059720) (lf 105562176553024) (lf 1044942878038360132) (lf 118759605059720)) (node (lf 136902151184567) (lf 9150620983040286703660) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376087639) (lf 1130511269750145062) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 882787994900283412) (lf 3277083) (lf 3277083))) (node (node (lf 35736342749213) (lf 1053968765970890854) (lf 35736342749213) (lf 35736342749213)) (node (lf 13356277955) (lf 9150548933142830039098) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 7305541231908302716936) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 828753600967917590) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 85771235328007) (lf 891813892027105312) (lf 9463472261)) (node (lf 129204361732267) (lf 9150638988642703196188) (lf 129204361732267) (lf 129204361732267)) (node (lf 1728595) (lf 9150621006130030886998) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 8560081958509419560968) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 94567060275244) (lf 8560199068592405823526) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 6863008545114027376684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120901717) (lf 138001058545686) (lf 8120901717) (lf 8120901717)) (node (lf 2105537) (lf 828750301761896460) (lf 2105537) (lf 2105537))) (node (node (lf 102814874558611) (lf 119855827861576) (lf 909835989131280454) (lf 102814874558611)) (node (lf 1126004372998078634) (lf 9150449851752004452406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520355442720) (lf 1130534359763107882) (lf 193520355442720) (lf 193520355442720)) (node (lf 3260711) (lf 765703198936973332) (lf 3260711) (lf 3260711))) (node (node (lf 3422904355) (lf 1053928081825529884) (lf 3422904355) (lf 3422904355)) (node (lf 14295802051) (lf 1116998268757803072) (lf 14295802051) (lf 14295802051)) (node (lf 57731273269289) (lf 999873890375335944) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391835) (lf 891817189890899990) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134925950981) (lf 981870489734168604) (lf 8560036937906308562980) (lf 40134925950981)) (node (lf 59926672416811) (lf 981884780365135912) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 1130488177992351752) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 7453367386077380771848) (lf 958549) (lf 958549))) (node (node (lf 46731190509587) (lf 864791188308672523) (lf 8560199070791429079082) (lf 46731190509587)) (node (lf 12550824099) (lf 9150422824656682041388) (lf 12550824099) (lf 12550824099)) (node (lf 12765561280206010400794) (lf 1130511268944838682) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178761) (lf 8560036924712169029644) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1026937272601968724) (lf 8560262135479863541828) (lf 15944730714125)) (node (lf 864796144299327662) (lf 9150548930943806783542) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1876069) (lf 138004682702958) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 909823886718533652) (lf 3522861) (lf 3522861))) (node (node (lf 10773096719422698307588) (lf 7822239228152575868956) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630151012419) (lf 8486529200181396406336) (lf 56630151012419) (lf 56630151012419)) (node (lf 61030076801099) (lf 6125012661583527231496) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539301) (lf 7453223280784909303834) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 972878684917268506) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8486367050803601473564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1117012562409111624) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960527) (lf 6493992579054663139336) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887580933094851559428) (lf 105557411561483) (lf 828759099599880230) (lf 9887580933094851559428)) (node (lf 1433647) (lf 116553870278696) (lf 1433647) (lf 1433647)) (node (lf 65427317907479) (lf 747674511809495052) (lf 65427317907479) (lf 65427317907479)) (node (lf 1693419988264583272) (lf 738667307118788620) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416458903) (lf 954865384912748602) (lf 8781560002974881234992) (lf 12416458903)) (node (lf 105015642841239) (lf 8634031084182186917932) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 1130496975964553252) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 7453367388276404027404) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 1035947767908483083) (lf 10805829787) (lf 10805829787)) (node (lf 141300197630113) (lf 1035930175722291258) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 1130534361910591562) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 1044946171204288532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3416479) (lf 828753601639006240) (lf 1597603)) (node (lf 10920940892388331929636) (lf 8486466129995403804700) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1663117) (lf 9150611997831264501844) (lf 1663117) (lf 1663117)) (node (lf 2105577) (lf 6494019600652427411464) (lf 2105577) (lf 2105577))) (node (node (lf 385055) (lf 128649974317063) (lf 972881984257458214) (lf 385055)) (node (lf 16040583343) (lf 1053959967663112232) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571222) (lf 137999849668628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 761917) (lf 7453160222693544607756) (lf 761917) (lf 761917))) (node (node (lf 32437673631771) (lf 981890277923356683) (lf 999907981276201030) (lf 32437673631771)) (node (lf 2039993) (lf 7822257256844736544822) (lf 2039993) (lf 2039993)) (node (lf 14967062742) (lf 1130525563401519142) (lf 14967062742) (lf 14967062742)) (node (lf 3490077) (lf 101165404733460) (lf 3490077) (lf 3490077))) (node (node (lf 10625612834976808796176) (lf 1117021359509012586) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 9150566947541339553850) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 8559919828922833928200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 7453232285785140805654) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221601413) (lf 774704907143184412) (lf 909831589071503392) (lf 13221601413)) (node (lf 102816082649251) (lf 94562832187432) (lf 102816082649251) (lf 102816082649251)) (node (lf 5704933395) (lf 9150612001129799385178) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 909828288926007304) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 981879285827190828) (lf 7453277332776530870314) (lf 1204243)) (node (lf 105564995961004) (lf 8043600165833586163756) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564384981) (lf 1130514567211335702) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 7969714092754625363980) (lf 3219847) (lf 3219847))) (node (node (lf 120409073901723) (lf 126452897726536) (lf 972888582937837642) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 1026920777310076982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181475939) (lf 1130512369932877872) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 891803990382395412) (lf 3457321) (lf 3457321))) (node (node (lf 11476967587) (lf 7084324429206577840156) (lf 11476967587) (lf 11476967587)) (node (lf 14295801989) (lf 8486457142587358347328) (lf 14295801989) (lf 14295801989)) (node (lf 66527500509225) (lf 5903633718300100444168) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539291) (lf 7969876227838769135638) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 1026906483658555403) (lf 8560081973902582349860) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 1116992771199516712) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 1130496974085505032) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 8781532959386884407304) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039678052057092) (lf 954863185889493046) (lf 891813893100847152) (lf 1243039678052057092)) (node (lf 1507506) (lf 8043645201829859950636) (lf 1507506) (lf 1507506)) (node (lf 122610245001371) (lf 1130525562596212762) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 828759097855049740) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280076) (lf 1053958870366240852) (lf 8781560015069509140550) (lf 85837127663781805736280076)) (node (lf 860289795624386718) (lf 8634103147273783115830) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930430971973) (lf 138002266832970) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260721) (lf 111063023042580) (lf 3260721) (lf 3260721))) (node (node (lf 15369281699) (lf 8486322014807327686684) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 9150620994035402981440) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355929156955920744490) (lf 7231817306008113594376) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457383) (lf 855775199000576026) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 7305793443383040573466) (lf 1204357)) (node (lf 1035927981531652230) (lf 963856087936204828) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979639883) (lf 1053968763756265544) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 8560027915313891016712) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293049477) (lf 116557292929064) (lf 8191147093527231856678) (lf 95118293049477)) (node (lf 3154468903) (lf 126450682888232) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 138001058463756) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956054201) (lf 101164465160204) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139159) (lf 1026922976333217803) (lf 111063426596938) (lf 14564139159)) (node (lf 9076653869361651925142) (lf 8486466138791496826924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1130514568150859812) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 8560181039900245147660) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 1117012562409111563) (lf 10671579287) (lf 10671579287)) (node (lf 1153027619828400288) (lf 8043735281518988918842) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608643271) (lf 5534653800828964536328) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 7231817313704694988822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 8560036935707285307424) (lf 1409359877)) (node (lf 58827831877675) (lf 8486484144393913319452) (lf 58827831877675) (lf 58827831877675)) (node (lf 1810573) (lf 8412697199984778100822) (lf 1810573) (lf 1810573)) (node (lf 140753462165680) (lf 7453250292487068925960) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 1302667) (lf 136347495235595) (lf 7453367402570055188518) (lf 1302667)) (node (lf 35737416622125) (lf 1053962166686400552) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 138003608223764) (lf 1777753) (lf 1777753)) (node (lf 2105565) (lf 828747003226963980) (lf 2105565) (lf 2105565))) (node (node (lf 50031738740763) (lf 1035933476740448320) (lf 999910180299456586) (lf 50031738740763)) (node (lf 1414163272303001642) (lf 9150422830154240180278) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610177982622) (lf 138001058709546) (lf 122610177982622) (lf 122610177982622)) (node (lf 3244321) (lf 972862187813158932) (lf 3244321) (lf 3244321))) (node (node (lf 12953329821) (lf 837755296490520604) (lf 12953329821) (lf 12953329821)) (node (lf 1613893) (lf 9150620990736868098106) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 720650709317615624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 7305703369191469744150) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 837755301926486044) (lf 8560172043696106668064) (lf 188423)) (node (lf 8633859947400709554314) (lf 1026915279751708712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 1071957875511640072) (lf 2056403) (lf 2056403))) (node (node (lf 5570224147) (lf 1035922479140667403) (lf 972878685991010346) (lf 5570224147)) (node (lf 3959840787) (lf 9150404810258172526636) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 1130491477735243802) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 6272640659568023879692) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539944263818) (lf 128652189450312) (lf 999917877283504216) (lf 8043618172539944263818)) (node (lf 4362575917) (lf 8043735279319965663286) (lf 4362575917) (lf 4362575917)) (node (lf 15772459235) (lf 1071953476190060592) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 1071947978161569812) (lf 3244331) (lf 3244331))) (node (node (lf 12013854883) (lf 8043555121041219354652) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8412679173491640680512) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 855766401699463176) (lf 16712016101) (lf 16712016101)) (node (lf 3440993) (lf 8781695096670051434518) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 1053928081825431559) (lf 1044936279626416164) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 981886979388424232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530437) (lf 1130512367248523272) (lf 119311307530437) (lf 119311307530437)) (node (lf 974903) (lf 8560181037701221892104) (lf 974903) (lf 974903))) (node (node (lf 10256777031044682629126) (lf 1026920777309929479) (lf 1071957878195994672) (lf 10256777031044682629126)) (node (lf 30239992635415) (lf 9150449846254446313516) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 1130494776672829472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 8191147079233580695564) (lf 3244301) (lf 3244301))) (node (node (lf 87971467575436) (lf 981902372551442443) (lf 8560262138778398425162) (lf 87971467575436)) (node (lf 175926223011888) (lf 864793387868880954) (lf 175926223011888) (lf 175926223011888)) (node (lf 107598678058756990325784612) (lf 138004280098920) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424567) (lf 118760007204884) (lf 3424567) (lf 3424567))) (node (node (lf 15369281669) (lf 837755297430192156) (lf 15369281669) (lf 15369281669)) (node (lf 117661100425350) (lf 1026937269984591944) (lf 117661100425350) (lf 117661100425350)) (node (lf 1126030764498763978) (lf 8559982879317617229832) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3391851) (lf 8191102050933888303130) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 7969759136447480545306) (lf 548869)) (node (lf 30239724216359) (lf 8633913981795782049820) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 1026938369496236104) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742821) (lf 7231844327605877866504) (lf 7315742821) (lf 7315742821))) (node (node (lf 1155211) (lf 1116978478823964700) (lf 8560199067492894195748) (lf 1155211)) (node (lf 95119232770189) (lf 954868679756480552) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 8191327221019652587528) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 1116992771199516683) (lf 8560172052492199690288) (lf 14429642899)) (node (lf 11437512780695877238806) (lf 1035922479140896812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 1130511269347491872) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 972878683977744396) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 1117010364392734806) (lf 1302559) (lf 1302559)) (node (lf 106115691389089) (lf 8486367067296275890234) (lf 106115691389089) (lf 106115691389089)) (node (lf 127558718603428) (lf 1130514570432561222) (lf 127558718603428) (lf 127558718603428)) (node (lf 3473723) (lf 1071964470836232212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335431) (lf 3473785) (lf 8781559990880253329434) (lf 1335431)) (node (lf 26940786663433) (lf 1116978477548503068) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 8634040113371674230868) (lf 14698504387) (lf 14698504387)) (node (lf 131407344877742) (lf 7231871349203642138632) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 139275) (lf 119856096297000) (lf 909828290939273254) (lf 139275)) (node (lf 12819243183) (lf 1026937269984591912) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 1130514566540247052) (lf 122609976631495) (lf 122609976631495)) (node (lf 1121531562716496056) (lf 972854491231715340) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 101165808402568) (lf 1116994970222805003) (lf 891820490707484740) (lf 101165808402568)) (node (lf 1515703) (lf 9150566939844758159404) (lf 1515703) (lf 1515703)) (node (lf 778319) (lf 1130500274633703462) (lf 778319) (lf 778319)) (node (lf 3162395) (lf 8781559983183671934988) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 1053967666459263076) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 8412679170193105797178) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 828739306377019400) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 7453205264187376533526) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 3473791) (lf 7305703374689027883040) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150611967044938924060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8634103164865969160278) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 7305703361494888349704) (lf 974931) (lf 974931))) (node (node (lf 95668115947654) (lf 837764098019508268) (lf 8560181054193896308774) (lf 95668115947654)) (node (lf 35737416572945) (lf 1053968763756265512) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901719) (lf 1130494776001740822) (lf 8120901719) (lf 8120901719)) (node (lf 25636487262) (lf 6051252709085342334988) (lf 25636487262) (lf 25636487262))) (node (node (lf 87421711769747) (lf 1116998270033264704) (lf 891820491110137924) (lf 87421711769747)) (node (lf 105015911276715) (lf 8412580088802280210486) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520355475544) (lf 1130522265135022122) (lf 193520355475544) (lf 193520355475544)) (node (lf 3162407) (lf 972865486348091412) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 981870486713860124) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021381) (lf 1026926274868215872) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273498665) (lf 891787497707831304) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359063) (lf 972878684648833046) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 6494001601647080685604) (lf 1368199)) (node (lf 26941055131685) (lf 864791188308672552) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1130480481410842632) (lf 14430134419) (lf 14430134419)) (node (lf 1126035161941164210) (lf 1044939576282251272) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 7453376411968333201450) (lf 12013756563)) (node (lf 12550856883) (lf 8043618180232095678508) (lf 12550856883) (lf 12550856883)) (node (lf 12765570287955625001034) (lf 1130500273828397082) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 7969885260326791331908) (lf 18143888236557)) (node (lf 105015911309487) (lf 8412679167994082541622) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 138002266783818) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 101166881308692) (lf 3391789) (lf 3391789))) (node (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 8486484164185122619456) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930565173323) (lf 8191029983444245594120) (lf 59930565173323) (lf 59930565173323)) (node (lf 3424613) (lf 7453205266386399789082) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3342703) (lf 104465953931290) (lf 548875)) (node (lf 88859811084653856798556166) (lf 7896071240443822080028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1026940568519524424) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 8560009900915381501960) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 100064886702120) (lf 7453250308979743342630) (lf 1155085)) (node (lf 96768634470540) (lf 1035933474257109032) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232641470487) (lf 1130488178260787212) (lf 52232641470487) (lf 52232641470487)) (node (lf 1117028512710705334) (lf 675616911396077580) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782145171) (lf 102263641669690) (lf 7969903263730184568880) (lf 118209782145171)) (node (lf 135802505339063) (lf 8043735273822407524396) (lf 135802505339063) (lf 135802505339063)) (node (lf 6241820701) (lf 1130531060557086752) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 972881982512627724) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 1026940568519524363) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 963872580610621498) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1130522267282505802) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 1071965570347876372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3219847) (lf 855774099891585056) (lf 1597579)) (node (lf 57727649128485) (lf 8634031075386093895708) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173196812426) (lf 8634058127770183745620) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2105583) (lf 8191102041038283653128) (lf 2105583) (lf 2105583))) (node (node (lf 253963) (lf 125353654517800) (lf 1071957877524906022) (lf 253963)) (node (lf 16040452267) (lf 981902372551442472) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 137998775795732) (lf 135804116066455) (lf 135804116066455)) (node (lf 958573) (lf 855766401967898636) (lf 958573) (lf 958573))) (node (node (lf 972878685320429704) (lf 105557948629003) (lf 1071964475802632260) (lf 972878685320429704)) (node (lf 16711622839) (lf 9150638997438796218412) (lf 16711622839) (lf 16711622839)) (node (lf 6376087631) (lf 1130512369261789222) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 891795194289242132) (lf 3293467) (lf 3293467))) (node (node (lf 2214846493) (lf 1117019160485757030) (lf 2214846493) (lf 2214846493)) (node (lf 13624713411) (lf 8412697184591615311930) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 7453115184498247565320) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490121) (lf 855775198732140566) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074084997) (lf 85770966892555) (lf 909828290536620064) (lf 11074084997)) (node (lf 102815948431523) (lf 819749693805658152) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 9150639020528540401750) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 104465953783816) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 94567328710700) (lf 8781559997477323096102) (lf 2214731785)) (node (lf 11879702701) (lf 7084369473998944649260) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865737) (lf 138001461198870) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 855771899526119436) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 119856096297032) (lf 972886383914582086) (lf 120407060603027)) (node (lf 1126004372998078618) (lf 954863182198407222) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520221224992) (lf 138001058758704) (lf 193520221224992) (lf 193520221224992)) (node (lf 3309863) (lf 792724797103849492) (lf 3309863) (lf 3309863))) (node (node (lf 6644129827) (lf 1116978477548240924) (lf 6644129827) (lf 6644129827)) (node (lf 15369543875) (lf 7896161332227578953792) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738633) (lf 1044909887320129544) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 909831588400414742) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926016521) (lf 981870486713761803) (lf 7453250307880231714852) (lf 40134926016521)) (node (lf 24741897609229) (lf 1026920777309929512) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 1130491476527284232) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 7969876220142187741192) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 864791193341919286) (lf 8781559999676346351658) (lf 46731190509573)) (node (lf 12550824083) (lf 864785691287486508) (lf 12550824083) (lf 12550824083)) (node (lf 12765570287405265141786) (lf 1130512368456482842) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211529) (lf 6494019602851450667020) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1035944471588290644) (lf 8781695121958818873412) (lf 18143888187405)) (node (lf 864796144299327646) (lf 8412697182392592056374) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 59930430972003) (lf 138001864179780) (lf 59930430972003) (lf 59930430972003)) (node (lf 3178801) (lf 1044931877552914452) (lf 3178801) (lf 3178801))) (node (node (lf 88255274378863047984037892) (lf 7896026204447548293148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687883331) (lf 8634103152771341254720) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076604459) (lf 6272586614173472079880) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 7969732114849716273178) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 999900282681540634) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 8633941003393546321948) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745161) (lf 1035953265466703944) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960495) (lf 828752500516749320) (lf 7449960495) (lf 7449960495))) (node (node (lf 9887652990688889487364) (lf 105562444922920) (lf 855780697364103206) (lf 9887652990688889487364)) (node (lf 3288719403) (lf 117653516124200) (lf 3288719403) (lf 3288719403)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693419988264583256) (lf 747674506507747340) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563942551) (lf 963872584167505978) (lf 8560262124484747264048) (lf 14563942551)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810645) (lf 1130500274499485732) (lf 1810645) (lf 1810645)) (node (lf 3293461) (lf 8560172032700990390284) (lf 3293461) (lf 3293461))) (node (node (lf 10805829783) (lf 1035947770391609434) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119024) (lf 1053944574500208698) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808136231) (lf 1130531064717836382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 1071967769371164692) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7231871362397781671968) (lf 7158066364012550996100)) (node (lf 10920940888539839889416) (lf 8634040082585348653084) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13624713357) (lf 8634112170965712289876) (lf 13624713357) (lf 13624713357)) (node (lf 17248886961) (lf 828755799051681800) (lf 17248886961) (lf 17248886961))) (node (node (lf 647199) (lf 128649974317067) (lf 999903582021730342) (lf 647199)) (node (lf 8781505959783715651750) (lf 1117010363385823272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 16845881364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711431637323710524) (lf 8559964867118130970636) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 32437539397651) (lf 1026926274868150283) (lf 1044943977549987910) (lf 32437539397651)) (node (lf 16711688377) (lf 8043618185729653817398) (lf 16711688377) (lf 16711688377)) (node (lf 122610177982622) (lf 1130531060959739942) (lf 122610177982622) (lf 122610177982622)) (node (lf 3522845) (lf 104463939616788) (lf 3522845) (lf 3522845))) (node (node (lf 10805829789) (lf 1117021359777448042) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 8634103149472806371386) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 8781280757807751200776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260747) (lf 8560036930209727168534) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 819740897712504843) (lf 1044939577892864032) (lf 13221798021)) (node (lf 129205167055019) (lf 954857684640038952) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107619411) (lf 8634112174264247173210) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 972878683709308936) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 981879282806915083) (lf 104465954062378) (lf 1543675923)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1130525562327777302) (lf 16711885015) (lf 16711885015)) (node (lf 3227907) (lf 8560009903114404757516) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 126450682888203) (lf 999910180702109770) (lf 120409073868947)) (node (lf 4362575931) (lf 1035927976699035702) (lf 4362575931) (lf 4362575931)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 909818389160312852) (lf 3522857) (lf 3522857))) (node (node (lf 12013838499) (lf 774704902646890524) (lf 12013838499) (lf 12013838499)) (node (lf 15369543813) (lf 8634031095177303195712) (lf 15369543813) (lf 15369543813)) (node (lf 13282128667113555558440) (lf 6124994647185017716744) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3318163) (lf 8560172038198548529174) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 1026906486276390940) (lf 104465954013220) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 864793387331960872) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 1130500272620437512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678521843716) (lf 963870384875814966) (lf 909828291610361904) (lf 1243039678521843716)) (node (lf 1458340) (lf 8412580083304722071596) (lf 1458340) (lf 1458340)) (node (lf 120410684874907) (lf 1130531060154433562) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 7231916387398939181068) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397517) (lf 1117009264881107028) (lf 8560262136579375169606) (lf 88521223397517)) (node (lf 1581121) (lf 9150611981338590085174) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 138003206357080) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 118759604551700) (lf 3309873) (lf 3309873))) (node (node (lf 11611185285) (lf 8633895967397272535068) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768226848774) (lf 9150639008433912496192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 7305604282303086018568) (lf 131407411962027) (lf 131407411962027)) (node (lf 3309929) (lf 7231871359099246788634) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 7453367395972985421850) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981870486714122268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 1117019159478976584) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943847) (lf 6272640657369000624136) (lf 16040943847) (lf 16040943847))) (node (node (lf 10537246853) (lf 116553870016523) (lf 8560081975002093977638) (lf 10537246853)) (node (lf 7449468971) (lf 128649974579240) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 138001461116940) (lf 122610110881991) (lf 122610110881991)) (node (lf 136904835801273) (lf 104463000043532) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458889) (lf 1026922978950807610) (lf 118760007991384) (lf 12416458889)) (node (lf 9076626847213796245654) (lf 9150548925446248644652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 1130525563267301412) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 8781541968785162420236) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 8412670162993851039802) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 5682227753418909384712) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260741) (lf 7305604289999667413014) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 7305676353091263610912) (lf 2483101701)) (node (lf 32438747488291) (lf 8634058096983858167836) (lf 32438747488291) (lf 32438747488291)) (node (lf 120959836651660) (lf 8486484176279750525014) (lf 120959836651660) (lf 120959836651660)) (node (lf 974965) (lf 8191120055436793167880) (lf 974965) (lf 974965))) (node (node (lf 1433739) (lf 136348770959400) (lf 8560172046994641551398) (lf 1433739)) (node (lf 35737416622121) (lf 1117012562409111592) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973401685) (lf 138004682096660) (lf 5973401685) (lf 5973401685)) (node (lf 17181917404) (lf 855768600991186956) (lf 17181917404) (lf 17181917404))) (node (node (lf 50031738707987) (lf 1053947873035026443) (lf 1044946176573243466) (lf 50031738707987)) (node (lf 1414163272303001626) (lf 864791188845625398) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6376104025) (lf 138001461362730) (lf 6376104025) (lf 6376104025)) (node (lf 3277089) (lf 101165807435796) (lf 3277089) (lf 3277089))) (node (node (lf 105563922088092) (lf 864776894657396764) (lf 105563922088092) (lf 105563922088092)) (node (lf 46734143692867) (lf 9150639005135377612858) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870067985174806694) (lf 747672307484491784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 7453277321781414592534) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 864776894657298443) (lf 7453376406470775062560) (lf 319495)) (node (lf 8633913991695816810634) (lf 1035922479140667432) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14295916739) (lf 9150639028225121796196) (lf 14295916739) (lf 14295916739)) (node (lf 2056371) (lf 891817188951375880) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 1053936877918584839) (lf 999900283755282474) (lf 5570256915)) (node (lf 1499315) (lf 7084387488397454164012) (lf 1499315) (lf 1499315)) (node (lf 51133398212635) (lf 1130493676758532122) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293443) (lf 6494001588452941152268) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 136348502523976) (lf 1044953873557291096) (lf 8043618171440365453450)) (node (lf 4362575901) (lf 8412670160794827784246) (lf 4362575901) (lf 4362575901)) (node (lf 15369789635) (lf 1130534360165761072) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 792726996127137812) (lf 3260715) (lf 3260715))) (node (node (lf 15235080355) (lf 8412490002516081475612) (lf 15235080355) (lf 15235080355)) (node (lf 43435608825923) (lf 8486466149786613104704) (lf 43435608825923) (lf 43435608825923)) (node (lf 136355080093924) (lf 7231799291609604079624) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490145) (lf 6051252716781923729434) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 1053928081825431563) (lf 909831589339938852) (lf 106507)) (node (lf 90673421238057828838834188) (lf 1026922976333217832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573217476) (lf 909801899371872264) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7986798647) (lf 8781541966586139164680) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777044238822162438) (lf 1026920779927552054) (lf 909831590145245232) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 954857684640268332) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224362949183415074970) (lf 1130496975696117792) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 8560081960708442816524) (lf 3260685) (lf 3260685))) (node (node (lf 120957017759898) (lf 981902375839809622) (lf 8781695125257353756746) (lf 120957017759898)) (node (lf 175926223011872) (lf 7822284280641524072506) (lf 175926223011872) (lf 175926223011872)) (node (lf 107598678076771388835266596) (lf 138004682752110) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 891820483057057812) (lf 3522871) (lf 3522871))) (node (node (lf 1026915284114751620) (lf 7822257242551085383708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 126457193447558) (lf 1035944469373550664) (lf 126457193447558) (lf 126457193447558)) (node (lf 1126030764498763946) (lf 6125039683181291503624) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3441003) (lf 6494019610548032061466) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p42265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3402960c6ab0d5211142248d5723d6355295cc5ef074e1394212525d81124972004c08304d6033400452b3a3d63622649d2b32536499c6b68c93257234f295ec0d501b649fc67252b99ada4acc64982b10d721ab404192b9257a0e741b6837105f60c5c0c381a7033e4b02971ccef23d633c2970c0db0db94af695c8d6d2566324c94d82b103324af464e52db80e2000c07d52d5809e470295ec06704d6031c354808d11c617bc6b34771905e1dc295ccd6d2566324c6a752b5811a031a649d29b24ce0ac403386bb0d5a1aac354830b250a0dd410b80bd030e069c0cf80350382074c0c0842f256a324c6808ce71936345c69d8d591aae059c272826f13b9324e02e92c7257a4b5495c826704d6324a96ac29b1a16329c6788d9101a6059c2259282a57b1aec0c086ab193234546728cff1a8a352413b816709ca277295ac1a3017a499c95a8cc8a5670ac403392b303a64af41588d6d0d721ab496a8187034e068c0cf8199073a0db417d92daa5bf4b6405d46dd8dba02ea96ec81d0e3d4b6e04392b1258e353c960c29b199a340c674805d01b6034c07d92c125b31c7c96bc81d0e0d1b7636e8708a5a74b4c63c52d58562021c03380c6a5a708cc6b552d18dc21dda967d2cd19ea064c66052cd831e064466b52cb800e0fca004c29b0d561aa4164925b0ede002402e80610da23324669875923d6091c964c5ef19a94b1e040808319c94b16672818f19914ade416871aa5674adc15880670cbe4acc10b528380ba4a0a92bc0710176495c37652c38926040a960cccd1ad2017422580baa57f0ac403392bd8616085a95bc2b1010e4ac414686bb003e00c493f92b7033205fc05252bb90161cb295cc29f01061aac35484450bde2c94123875b0daa1c1405d80d319ba139468652b78562021c958828d0d721ab41b8837506160e740de80a4a56b00c493f80350d561aa40d381a3085e332c6628cc119aa335c13385ef09ca2c92959c30b05e54ac635686a903b6098a957c58f07f14ab6356838525570c2c1b646dd8dba1c8407d52a98532017c35680bb24b61c1c1bb86d906da1d2c17d820ca54f0ddc952c2fb06d949de93b8746a547063c07d52a182ee4a2a94fc82d0e8d4a764178728a5371ab4354828f0526022c1569296a5330a4c94bc1d504c54a5641687a2a52720bc382529183321ab4153928f87160dc2940c0db00ba4a02946c1b50176495c39c528b8d5a1aac944c08902b94a1e32f865300ca019c18f9252a50b1ab40cc838706e14a0e06d80bb25031c1438386d50db21ca438f81430a3e03f293fc19f249149f6390880b0e9949ee07d807124f31c6c93bc82d0dd949d6198836ca4e720bc3884d6da4e60cc46b652738d5a0db41938d6ca4cf1ab4354808b24cd49c6046842ea4df1b843a7526d86ae1ada935c8350ff949a63a780bb0dc21c2a92ec6ad0d564972933c2ad04bd4996356830d070e0db2931c6fd0db21c4c07852618112497292fc1c7041949760708160a4b70b2492cc0bb0ede495e4168702997f059465f52558d561aa422384431b1a47ac6ca52538d5a03040618374a4a3019c158924f83a6085a926c6710d864674349524b80a24702924c6ad0d564686044816086df19c48d0436d86de03141b652478d521dfe15a86268dd31ba43bf524589a61a92921c1dd03be199a373c6e7105149063c7837ea47f042c18f523d8ce61724349523b8ce21b12902d2050f011b9641186e524731e4c1be523785be0bd291ac1a70a7548ce34383290d4948c63ef86e7245f1e541bf52038d92480a916c6eb0f1d48ae0ea805303fd48a633e86c4a44f0dfc18292258f1e1de64208778a4470b84910c33505e9487e2a387bf106a1f6a90ec45b09aa486e28c8480a4331b943c9521788c613542888480a42b0b84909c33105e9484617082f4a41f19a434b520d8a261afa905c68509ae1b2c19986a4902f205c32847c1904a1f02904c7d30fc21e223e5c8410f95481e3e592059082207a901c5db0d414806372877d06091f1e42087c6a3ff1ab41a7835105da09728fec2d1018d47ee156825aa3f30aac12e51f78a8e47d641188250fb947ce33e8302a3e319b4260844f08ed075e0eb81d506a547be1a7835323db022c0ea82ad04b947ae04683b5085d47a616591e78e8e20b43b743538d5a0d4a8f2c1a523c712b429b51e180d20ffc34483fca3bf1ea48eec80b0e41476e1ff859d8b3a169433351d98d6e1f9c4128836a3af075c0ec866689671a2425991d580d20ffa8e9c06907f947463428534a39f195433084b4a39b066c29b454b8a46152a8e5c0c1037d472606281be897312e432b84b2a38f32042728c84a38b12d42598689238701a41d683fea383018c03d51bf833614e28dec06307fd46ee35b837d106620d43c851b983fa07d401b51b78a361afa8dac4e723671adc3e591b1908220c28d7c2af04bd46b60ed825aa35719a434a857b235320843f2c8350fc9469e35b876b102220e28d2c50509d1468e074817ea3431a548cfc6c3233b207c8cdc841107d4666074815aa32f198432b85bb0b6a0acc10b51958cd217542688698a32719a433b8696a323117c2308036a31f0b648b1c357067942de8b191510b2e42da8c6c5050a3e115c273518b898e13445e15189898e13445a8518797c613145e65185841208d2349c6690d25) (ReplayFast.packedGroup 6 0xaa46958209177617642db53818d761aa4356865d024635dc24084cd17454de635d80c5032a4de416a537f8d5a0e141b6483f8d561aa435682dd17660c8c32f82f7268e31946a88331066a2e245df82c115d607e45db85d126fa208e40f8841107e148c91d42dd8d520b74411852f16954df6338869490470b7435688230a5e0db46b08c650cfa0c8c354833517ee4df428e923b107e210c4208835103e1e0c34a93610ba20d645f781f915f54df635586a917d2148c6bd537985120612481ccb51a4d208e32f82f68f9b210c3c0c8350f9914be198849485bb0c8c356837706ae0db46328d6105ba0b6419f87810f0a1e2c42088250f321e3c40f877d109614bc19a92290d521aac34bc52318b514be33b8695060608a41be42dd8d521aac5b8890306461ab41bb836d253603e463283570ca619742978b7b0ce24de419f8341039a0b749be87930f2e20943cc882310961a5c91d84bd0a3a14b425a8b6aa6fb01741be837f05820afc0c5824701f64dee96e875ca6f319c4356837706da319435c87810f1621043cc878f103e212c1be86950d860ae42e092418c1e18f2297c6ad06ee0db419a8d6086471aa43568a81064606ac9bc8a9106ae14bc53988b5a6c21e0442092408a5f1ab4354832315024de45488357116a03e40d5865f0ca64dec297831ca6f71ab4354832326f60654540937915220d5c45a80f90356197c329837105620c7c297c37f0f2220d43c1852ea6f74d74675537986464de4675838719d14de619186ab0d5222e43568195037a0572958c825104522d695888b4a6ef1c2c05d52b1a68e4a6e675926da4ba333a45bd291253522d6666925d19d11efe41a87be86474d7419144958cbe0bd2191c6a90d720c8c15c849515220cc41cc449599d6497435486ad1502197c3298357092a4d84539852f0639125635486ad15020d5c9b843239a0a33ac63286a90d5a2a043558abd0d720e6c6a88a9106f23584191826526d234fc136852f0f022104418850524d90c8e6a88d6106f2034c675925d199e062c35586a9157a22dc1918d3f052e32dc06b852f0f1622d43cc884b092914be35486ad15024d841938a72892b1b0c363867d092a14bc99b432399d6497435486ad150222e432f865304720d043c58799109622d46bf86c3055e19f4958832314e522d63c5879910961f5435586a9157a22d422584450d8a191c27748b585361aa445b88b524b14dd62178d74a6e7098c69f537186fa48b69168780a6df19ec29286c4a6db35d42228d7ea6d3022435486ad26d14dae0cf8374a6d3098412f8031018a49229b3c415008201d29b2c5c3235549760ce925ca6c700f465b536185b20cfa9afc711105e1bba9aec65f268e0bd29adcce50bde33c28e3d1c718d94d6609e853119e94d5e00d91c0a6ab1aac8df5353852e0a6469252c380ba35246a192bd03264b0a9a8c05d18ea352c6a1840f00f14ce6223844326714d3e35681a3061a0dd2659ccb3269e322c0b28c8ea69f05bc0b38cb0996732cc66e816d19214d16356934506e94cb69968cc10312330a9a6c05f0e121d3405d861904294d2e12380bb25261d6a9a4c82d0eb14d1e3569275864e49d29a2c32506e14d0e1bb836c8db31aac3548d4523d6350a368c05f053602ec38386d90e961c0c368876f0d5a497c17d934306d94aa604582ad0d5a1aa412f826304ca0704954534386ee0b329a0d331267f00ec04a5335903a1d2a995c73d251b2074378526580be089c9954cb59ada0a6c64986ad26764cd4974933f03464974186926519c20db467e8377031204646398cb500b60594946533f99264ba499a86ab198e4cfc0c5819319fa46fc69a52e98d5a1aa403e808101063384692819f25d14cd6069933519f94cfe6498cc700ba35b499d829b01761c1c36c871f24fe017435580fd090e14d42928d34a67b058c0da533b8d561aa42228449267334cc8f58d2ea66f017405d92d902054cd6068811f18e549fe06a80db24fd4cce4208780a4ff49fc67053318d561aa48f5843519454cbe06980d118dd4cb60c5818f19b91dc63ad877105954cae01e8070a6531ab432f865303324a1418f8374a64f34cc2cb8d86a64b20bc37d5259a4b20b2a991c6ab0d523384678859723d633ba8d8c6510d6e46c440953218e061d6405d813d04914c7e98d86c4a63b19a491d931b8d6e46c441f46eb8dd620fc362531980a60292982c0852632017c0d191e31a921ab40c893050176496c38383770db20db43a582fb04254c6606980d119fe044c63a53058346478c6a484e50322021402f925d04ca1b5405d80d1019a31d464c9305260d1b56042805f0e0a1c1c36a86d90f661d2c1079317802a107a98ac08300be071c97782470e924c4e417875aa5af4b5c3a5531180be4bba987cd3319024bbc06891e8a61b06240b380bb012a4c2e381882d0df14c26066827705954c1e043804d01494c1635d811302fd4c0e35d804d03054c0622284491b0d1b8e3d680bb0dc61c32370c7470e9e1b4437086ed0f564b2a97fc6d925fb1c1c05d52fb81761c0c38386d10db21bb43d392cba59601d297cc81d0f4d4bde3a392eea5eb017c0308d2ea5e7070413152f19a1a49946b452ef838e083a976c6b90d5a197c329831f073a0db2975c3a709260fe28f1c6ab23c54ba692482ad25cf00c413152e5a542)) (q (ReplayFast.packedGroup 6 0x2f402d8d1500e200e401d8c97271a0294693828726a534563d18ce101020ddc06780c5057e349c9c682d5192e099467bc03b2725184e99c926c8423033c3d181871a42184c673821119be4ecc672829d24f608ac31c8cf68423033c3d18187018a016c3548223038649ec96d82a10fae33e43a782108c27061c6908d15019e016c04093ad0e361c84416880b0dda1c243a6861319364fbc01d822300e134860678227053249ea309c05b030e4eb4390880b0e9a1c6c41686ed0df2345406780c50d52184c690927b00e20a84002803f1a460846108858f0c4d348606780c500b6088c11582d504ca4f349a682a11a4618b46a593b31a414f3604080c5017a1aa435681c1000a098c64c939382ce024a9a6c081030e1d3406286a9042a163c313934d1a4735349d98d228c27016c0c393ad0e42202c3af874d0e12020406780c50d52071c14e80bb042a163c16a862704ca091c9e68613034e35fa68ac0cf030e031402d939301024eb438d8721105a202c37687090e9a1d7c9f28227044608ac9f793bf05aa4e441328d151a42071c14e862d048e02ec10a86131a454fbe0c380c50d52345c0e3829d01760854960858f0c4e357a9f2c0cf030e031402d86a924f601c414c829d0542001401f8d1704224efc2c786271a994e4e06787a3030e03149c9927b05320a7467393bf19c94e4e3d180c5044e088c9c953d183564f429c9d39319cd4f4635d87a302fd49b669a81a71a551e8e0cf93d11a56067c06286a927724ffc93687a30896111c92a93ef0c4d49b6041807f010a3264648c4351a891e8e9dc819f1a7e32449ff87a324da067c0c380c5018202f402d86ab0d521ab49f2815f006200cc06a842f01f61c8440587090f5202ec14f82191aea4fc46bf4c91832a01ac067932f0192324468053e5832a01aca0093e5033e5004a0393ff030e016ca0180baa80f0a5c6a85401a7fe067c0c3805b28023244a0180bb053e50163198d7ea8071e8c936818700b61c1c40e871f0a4a04029fec32706393246099815d032a033c648843527fa342aa00c1950d76023c0c253ff8342067c6bd47a38342067c3d18d7aa7f303143548441088a36246cc93f38b62189a3d1d3d1033e1e8c69553cf80b6010420a8072a6731aac35493388f47031405e86ab0d521ab49dc87a30166110c225844724aa1b6431385b127ce361c6c5842f266210c43198033007636046aa815f082a09ac0b193b08f474ee49368195033e016c9f987a30f4e1ea4416881d10161bb4383872127f200fc6828d3f279e033c14f80711afe08c49f38d7ca7fb17bc9fdc6331a214fe617d819f249e346a9fbc6b927de18f29f9d3f327ed4abe06280c1017a1aac3548d7523d610bc6b88035073e124c957821ea7ef0bec0cf80c5018202f435586a9042e00d49ba53f3a77204cc0ae819f27e64fd62f78d3ea49f0314060924ea7e749b40cf80c50d5235fc313805b27e3163c97593ef8b6235c29f6c22d046634829f5c40907e54fa62c78218a597031402d86a90c4e16c49f3858f19a6336420792caa7cf031435485a30c4d4f96067932f1a014f8e06280bd0d521ab492f820d25e74bcc67f527b80b64b6c3eb874f041a0044002927aa5b7016c37a872325b54f862259254a5af4b5c10953df9a1e18b468853dd9a1647ac6844cfb99fe4ecc67d53db819e18e468753d1833e49b49e893d9844e08ac9ebcd510c7235f2936c19f24d94f5613282d4991b4efc64653d38d561aa4221844719aa47ac66953d1832a067c06280bd00b61aac35486ad26c6341406780710dda1bbc416882f0e061c6c37d93cf01620a6414e8d511a7e4da49df826304ca327c018809302c6057a9e7c19f032a341406781a11af6061c02d86ab0d5232dc06b80fd092635c48f58d75010a110c05d53cd853a071c04186a90e121d3405d82150b1e184c31392551b314f2e35682a726d54f2696e872aa527005c05d92930da54a5e3eb87609a2f1aa43568d171a76022c94b53c7861a4dfa9d9c1d527654f162178d56a7871c341fb87ad8f1a1eb29e0c295277e349414f862d1a714efe04386a90d5a0a1412f530ba61602ea9dec70501754eee01e805b019e0594039935fa6be03c2955c6ad25554ee60459386a76f4e2c1c153b582c6059c9c68c9ca7671aa4356808b05060982995d32b03694afe0e992bea763016c064809300e64ebe94686fca75b036c07d53ab8a0a115c28f84e8a7531ab49d3432380ce0c8a9d3c19f054e0dc29d2c083048908d69be823527471d54413537d8cd24df290cc35d05820e0a0aec15d0cbe0c9c17a4753a4321d4a9d0c35706f94e7e1518262a70f1aa43569386a73b12f4094539b90861e0e41a8782a733016c067818b036a03ec96e873ca72f202c3af53958ec21f5c380539399be4e4614482d4a71f05741938ce8a71b021c1449318a7174ac43c9538983ce0bda9c3c1db0556098a9c2c2a5042d4e0e34a93818d6e208441a88328eab20443aa53798ca6197408a812309692cee25d8117096120fe00e804d030a057a373c6e70f850c8e152924e85bb47d42a4415d892a1aa435682dd1676249419186ab0cbe20fc9bf8ceb196e0bdc1988335177e4de4503815d018a065416a8d05051205bc64f53798d521ab449286bb0d56196c329937902c200c400e9381030a0a2416a81ff054a) (q (ReplayFast.packedGroup 6 0x341c64b8ca11946059c9a04c97810234b464b804102ce0252650c08100b6165c97783f300da10249868ca09a0f016c67e8d091a0e479e2cb93ea9a7302042258d751a33139466cc5ef084533166468197034632760678d04991b1cbc00487a3030e031405e805b0d521ab46608cc719ae020430993d3193a3324131803503aa33141118cd919b60a8468c8cb501a203246468cca9a3303042c7859707fe334a66cc0090f4633043978cd7017a1aa435680c5193a33241318cc703aa331411193d30c2602040c3805b0c4e163c68c8cb50532336265ad269041d3276004872f19ae4f4c66386130f4633040408187018a016c354829d193a336c313858f196a083c3a787d70e1602ec68cc0d119b318cc6654cb5844e08ac665862d19b132760048cc7053a1cbc66b93d30f4633040408187018a016c64e8cd509ca17bc66793291986033c05d8705105e1ecc2114c9d8c261e8c6608081017a016c35586a923d610bc669839f075e165c668804108120fcc3d2882f0da6005c06c8cae8e5f00240d386df834a333a309c0c5017a1aa435681c1038e098c664437b8d561aa4222844927b9084665882128013184c36f93d90f461b7c67582111a0a184c96d80f9018a319464e837b00b63584004872f1afe34646a880d11969346635480c50c4e1aac32d86530c5a34e42dd472f8f4633ac04092db030e031402d86ab0d520a842258d191aa2479c107874f0fae1c2c3d580bb0e5e03246ba8c9f09ca4efc9fa8be8a3cf1aac35485971ae234e68f58d7509ca2a2a68cc2a100b6034466ec0bb0e0620b43b782cc80131e8c675808125b6061c06280bd00b61aa435681b9072235440688299196a35fc225925b04ca097c69f800904ce327c98c8d1a996b0a6406286a90c4e163c1078cb1a3ce0b3236fc0c501f208446328c9d06f6184c3d1932919ba1b7c65a8cb105320a746808cff19eb0b4c9334cb18f4633740408187018a02f402d86a90d5a340c1c28d0101a232c468886270b1e0b343b9881d0e96083c97792f29963340422592a90da233fa36fc7a319ba02040c3805b044e088c1158d031a0233ec36f937e86f7084407c87a3018a31941bd8ceb26523372632c19b034e34121bdc08106ee184c10880f9030e031402d86ad193a0dec113822304564f5c994836d1a0233ec36fc2fb27b60a749ef844b25c10dee06280f9042232741bb8613196a33d46828cb11ac20bfc17e92db01b6016c36f820f0e9e1f5c3d5872f1aea110c272837a8e5f02f435586a923d610bc6b8839f0926111c1fc46df818a0304354858f0c4e35fc2cb8d7126f210021bdcc650102061c02d870b0dbe1cbc05d814301a20d7c9b1837b002e1e441d483ab1a2b20d440a865099634b6c0c3805b19ea32c41064cf585320a84a028d50996b184c10880f9018a1ab4994836d05f632d414c82a127f6340265ac05b030e4f8c658c74f0fae1c8c9d64c9d9af64ca46864613842203e40628cfd265234aa108c6131a2a084464e8cb105f64dfc6944cb1993a184c68a8211034e34d499c927f25d21e8c67080cf030e031402d93ad27321c840b3880b192e1c249df80bb1a4a0a7c3198d38993b34540d38613042234d493f80cf035603e40c3805b1a4e4bb465a862b1a6e08cc3ba8071279e00ec696843b192d1dd6376882d0e36149407e4211834e033c3d18187017a016c35586a9042232749408cb10e7a1cfc40e880b0dae1bc438f874b0e121dd467a8071044e081c1028ce71ab2020406d80bb002e110c1cf93c499eb033c0c3805b0002000c01d80fd19ea089c1038d590176124c22193311aad33d624380c50182016c67a8d171ab20a7497784930b1e10046aa4cf5819e4dca658cc9d0422033c02d8cb10e361c84416880b0dda1dbc3848cf500e200ec0208d1926e70a641664d19993610ec6a94cf5819e1e8c0c3805b044e08ac1038ce71ab6020405d92c10c56357a658c187019e06d40d387a300b6346467a852501fa035c65852818d5a327406787a3030e031405e805b0d52088c9a686ed0de220b440e871b0e7a1dcc0da8d1919ce0a64164826504ce097c6724d19834e061c06d816501fa149465e4c9d84220bec0d380cf0f46061c060805b26fe33a46b4808101b6327468c803f03864d34376882d0d9e1c6c00b80fd073e121c24983fd1ac532763d18ce90102033c0c3805b27664ed469e81b525020a7439f80bb1016110c22386ff2682359a108c7a3030e348464e8ce719d20e141084c9d830e3484067805b0102036c9d693990e361c840b18167105a202c10886ed0e121d349a693ef070a32729a6c05b044600fc0384c9d993a4e3468c533fa51a1dca691c0db0102348c0a046138d5a0ddc30982fb06da34566bb87a319d6036c0d580f90352033c0c3805b0d564d8c03986ed105a1c6c68a52db818a02f435486ad0382071c9b94d77835603e43d181a90d564b6c6b78409082635c46bb849f0a694b6e3d18ceb01b602040d580f90352033c0c3805b25b603f438d882d0df24d3421d933f193d4d360b3843b193d4b6e3558d12a4db0eb41fe4d238d561cac40e871f1a2b03f4689c4870a69184e1bb80cf0f46061c062805b27a208446708081275a1c6c390882d10161be437687090c2602ec68a8d13007e01c4118822d1a6e349c16a93c104ca4e4c64b4d15819e) (ReplayFast.packedGroup 6 0x1aac35481a91ada0a7c6648d49092613949558d450e4210bc405839f075e1ea41f884091a814a9e0c386ab0e0e207438f8cd10a3a069c689c6df1a264aaa668c707103a1c7c381882d0e724ae437180090f46061c02d86ad03524ab46818cd124d306d495393ac99a34ae492a8009018a030405e86ab0d52335c2728cd5085e49a41d78cd0a57349546c587a300124ee4963818700b603e40d186df1a7e35fc14f80bb0e0a20bc3d992cb257235d2965c7a300124ee49639255030e016c6c58d7f1a7e0a7c05d80c5018202f435586a9085e49a41d78d6e992f362c1ee87a300124ee4963805b0d56194c354865d027604dc96581ab032e06640cd8d5b199e12ec69f8d7f09260a7c62085ef192d4b2e95781a71b164abc6b681a307ba00249dc86ab0ca61aa432e84bb25664af614f8cc91a92124c30b8c40a5674abc0d186e300124ab492a87a327724b1c0c3805b01761c1c40e871f199a4aac2498d68a55f34140b28cb699db49546c580090f46031406080bd0d561aa4954842f24d20ebc67652ab80b603f2954c00927721e8c940c15d26b633e293fc5ef084949a6383881d0f4e0e7c01a805b08124fa41f9525b85f6085a92acd8b0892493e6b68d7e9b1718cc3714d5b98ca35ec0cc8d0c9a334ab46b44ccba55a3332371c0090f46061c062805b0d521b8c6738d510346069c6498ccb1ab2189c9f38d0f01b6163c6ad8d55081e111c24980fd23be0fda687c6a927e5330e119840f0eeb016c97d46e39a32002406286a90c4e16c42c793e70eea1e8c9dc92c7030e016c63286e319fe34146878d091a1a0a5c0d1840f088e330c05d849327851b8e3ba8c651a32002406286a90c4e16c42c793e70f464ee4963818700b6065c0cc8ccf1a2e35f46b88d7b081e124c22386e307ed34663ba87a300124ee4963818700b6324c68b8d1886f7111435586a906f6112c6c54d8d879e162a6c5c449033632826c0d1eb1b2134666328d0519d635fc69f8d7b032e341c66780bb01b61c1441787b31a32325e0c38d0701761c1c40e87a70d561aa46ba92af23d60bec6b88493266d32362f793748eeb00249dc8775191a324c68b8c9699474c046c684411b291b7e36f8d7a992f00249dc8ca3192d34e60048cada77234fa651c05b007e08b403886f1103a1dcc16582671a7d325e0d580090f46325c0d28d1b00120314060865f0ca6074c9fe8216992f031406081a924b6347a646c77503561e8c00493b9258e061c062805b0d52189c9f385b1192e34e414b826b195a069c6cb8c8d1956328c21a86ed1b2220b49fc8cdf8e0602ea656c00927ce01ac65693ed25a60c9c9274cad992e34e4135800927ce031435486270b621e8c9dc92c7030e016c6c08ca31b16337c6568441086a364a6c0cc971a7209ac14b800927ce031435486270f464ee4963818700b61bb4416870301764fdc2208c9f1ad710d46ba4ca380b601e49e7840f1b0210ec6514d3980121dd49dc8d49034e34fa64bc00927724d7468b8009018a1aa431385b127ce016c6be8d710466103c165877700f21f5c37a4775835600249dc87a3018a1aec35487750896110c2238c9724aa1b6431393e70b62361c6c5843508624cc40c0828f1b02059c135841513ad1dd628e81ab0f4600249dc92c7030e0314060805b0eea324c0d48d171ad608b469c525b8cbe074c10b831105e934e669c8d1a9ad74ee467481d3042e0c446b047758a3a06ac3d1800927724b1c0c3805b27ce32343ba81a91a2e33a469ccd610622493a68bd4071a7d33a692c8d3f04ce346a3bac1ab0a3a00249f38c8d018a1aa431385b10f464ee4963818700b633a495583770eea0a5c66e47758012068c9dc818700b601ac66492bd0eea4d42674c0090a3a068c0d593e7191a4ee435c86ad073a0db417d8ce9052e34f2674c7a300124ee4963818700b602ec3818707105a207437687a70e3e4b2c9d68ce899bf4ee46a5829701761c0c416876f059a35f41bb92ab1ad5323600487a300d64fb4969924f06220c2c0d44009991a068c0048d2a992f1aac3548443088e4b8a397cd5b0b423552004ccdf018a1aa464b86270b1e32340cb81a30e5e00240c3805b2536341496d8d7b0102033c6838cb5044e08ac6a8862d1af9341e35586a90886111c6ba8cfda3d635c266fcc97191a068c66f829919f718cc6a84cdf991a068c6954c97991a068c64b8cc59afe0a846954c97991a068c6bf8c8d03461cbc64b8d7a99434acc6c84c97998a32340d18ca1192e337c69580c519f6089c1118d1699f7112c0c3805b010202ec381882d0ede068c06280bd0d521ab469f8d5104be33de13282ca99bf32340d187a319d5325e64681a30f46325c6754ca1889633143d18187017a016c35586a9194205746708cdf258e33949ad80bb0bde47ac2178707264633bc1cf83af103a33b43d393ea99bf1e8c0c380c5018202f402d86a90d5a098c9df93b3006a07046478cdf00fe088c65a858f0b2e0ffc6774ca1889633146468197030e016c04080bb0e0620b43768c97194233f49a68cfa9943112c662818700b6020405d8c970e0620b437c8c8d0346020406280bd0d521ab469f825f277e099467b8c9e992f112c662818700b6020405d8707103a1d2c3d38705105e1ecc381882d0df232340cb81a3017a1aac3548d3923d610bc1cf83af086a)))) (q (q (ReplayFast.packedGroup 6 0x33369488d56847f1aa4356808b0423098c013808b018d04fe09d813f042208fc6668cd3856a35ea666ccd700121ab46bd837506e20bec1bb93991a1a4a146b4423f827604f4040805b047e0a5415482b5055e327469f8d071aa2032401d826b2616024a11fc0090d561aa411f8cbb811a10bc01480c6847f1aa4313858f0c5618cc2728211027e04ec09e808100121ab41bd8d751aae364c1ba837101a20bec1bb93991a164ca49dc8d0f1a8a361c14b8447198508461088d7b056a4d3c6b442118012016c35586a90d5a139411f8cd1056a0dd41b882fb062e0ddc666862b0c4e47ac6c986330b1e34cc1158d5701a20a64108423f89ca04fc09d813d0102002402d86ab0d520f742238cbb199a32746ba80c900760234217839f012a1bf437d881d105e1b5c3828017047e02ea666c65b0ca61aa435682b50c560dd431383170b7532ee032800907fa351469f8c97811a323e15a80c68f471ab404586a9055e098c01a86ab085d0ff632d86530d52022c9c382af0c4e18ac2dd41398e0e4a3403a40098f4604e406880c90012339c64784350c664aa2004c3fd03320314004813901a2325c65e8ccd1afe03249988d750bde327c6a88cbb0d561aa4609843b0c7235bc20a8d7c999b00241fe8199195932f668786331aa9325e1fe819b0332065c09c80c900124ee464b8cbb1a7e197432983dd09761aac3548d7b199e35fc64f8493086a4a9c6204cbb87fa066c0cc813901923272657c435195532766bd8c9f09ca35aa648cd49193213946484c9787fa066409c86e381a233ea1fec13901a2033c0048d0107fa4ab468143fd993a04e600487a3018a1aac3548c97027233bc8f58d0f255104e664b86e30f4600249dc92c7030e031402d813907fa06640cd8cbb19da02ec382882f0f6635c46878cd287fb04e464b87a300124ee49638187018a016c35586a907fa069c0d28cbb199a32bc65e91eb1a121ca4417870526da02ea684c14301b6333a657cccd07fa069c64b86ab0d5232bc68491eb26d934266848ca302ce4cc2657ccaf199a03140048c9707fa069c65d81a502721e8c9dc92c7030e016c35586a901761c0c382882d105e1bb43d98d7f1ae247ac6678d051aea35dc93f800700e532be65783fc999b031400483fd1a1e32f21fec00927720ff46c580c5192e32ec6b6829f0dc64ab469e43fd9b1600243718c9719da04e43d193b9258e061c02d80bb1a224ab40d18d6d0f4600249dc92c7030e016c05d8705105e1ecc09c86ab0d52344c69191eb07fa004c06d927f19a90ff66918d130d521aac8f587a300124ee4963818700b602ec383881d0e3e1c1441787b302723334955848707fa49fc6b343fd81820e7c1fe4d23992e358a689c009277234f2688c705105e1ecc9638cd38d561aa469f8cbf9afe35c48f58cd91ae91c3638680ba8273325c09c8199033633421bdccd709ca335209ccc970012031435586a90272069c65d837b197a47ac687936c997b069c64b8d70997732b414f8d711a1e35fa1bdc37b027206940d38c970f4600249dc92c7030e031402d86ab0d5202ec382882f0e521d6c6b891eb1a1e32bc65d81410022036c12492c919b532ee09c8707103a1c7c0d3851d030e1aac09f8d12995f069c69c437b995e362c65d837b1a2132ee64b816502ce32fc2229331197532e636c84451a9932be09c81a700124ee465e92e30272069c65e8c970f4600249dc92c7030e016c35586a901761c0c382882d105e1bb43ad8d39197247ac632813b034a069c0b28caf1afe4a9c3d1800927724b1c02d8249000a35dc0394cb99a12059465c4cbd992e00240628d0f1ae104e664b86e30f4600249dc92c7030e016c3568ccb19da348c0d48d811ada0a7c05d87030e0e20b440e87390e3e04e465e8cd724d2343265ec13900124ee464b8ccb0f46348c0d48d811ada0a7c3718ced258e061c35586a909ca32f48f5928319a932f664b87a300124ee496381872506334a09cccbd0f4600249dc92c70dc6325c676818700b6332c69181a91b0235b414f80bb0e0e207438f86ab0d52139409c91eb1a16059465d41398272061c669852d2555360637180090f4606a49568c97018a343c6b14d23992e068c6684ced8d561aa431993e11b124fe46c04cbd9a1a059465e4cd18d561aa46b88d7b23d613946ba4ccb8db213946a44c978f4600249dc92c7030e016c6c59255192e33e46728ced053e02ea64bcd8b00124ee435586a90d5a332c64b8cd11766348c0d38d3f1afe4b2c953c5ef1ae9348e3558ccb192e1aa43568cd117664ae46c583dd0dc61e8c32d8653035235b43088bb10c7216d2668cccb192e4ae40c3805b254e33440d38d23199d334666592b924aa362c3d1800927724b1c0c3805b035235b466880bb053e4b8406d8cc899a34a9c6658cd0a54f332c95c92551b1604e495781a725c24aca665d2b91b160f7400493b90d56194c354865d035606640cd8d5b1a7e35fc9658ccf0976124c6ba85ef09ca310264bcc97257249546c587a300124ee4963818700b64a9c66580bb25d20f7435586530d52197425d81a9257a35b2665d2b90dc61e8c00493b9258e061c382882f0e52050c06d8ccb199d4a9e64b92b924aa362c3d1800927724b1c0c3805b027e4a9c05d92e125d3069c971cd3f053e35fa970c00927721e8c0c380bd00b6) (q (ReplayFast.packedGroup 6 0xbec18b86331ada33546968c9d085d34b61ee86530cba147425d8d2c99ab349c4c98009054a1ab41ba8317277204e4040805b199232ec14f8cd50176347c68c87049a5b020435586a901b6124c6208617266d349e4c982a5277204e4040800900b618cc97180bb0e0a20bc3d98d3f249e32ec68f8d749a2302ec688870497632ec46ba4d238eee35c268fc3a724fd10be2178d489a1314946204997832235ea4c9c9930d5a0a9c0048371070a4a1c09c86ab0d52265c65d8633018e34cc6b6808b133217bc6924997932604e43198d6d0d5a0a9c0048371070a4a1c35586a9132e358c8f58d67018e022c4cc85ef1a79265e4c986ad054e00241b88385250e04e4355865b0ca60f741648d6d0b7e165c4cb80c686df19a41b74d0380120a9c3568371070a4a446814cfda5ae02ea66cc29d24bd264e09c80090d561aa466c863326da264c67e4cd982720204004805b0d5633646bd8ccb031218cc29e8cc51326121c05d8d710e0e478c40e8ccf0e3e342266cc1390102002402d86ab0d5206443198cc5249e02ec382882f0f66264c6b8806923d635d45d880c7054633625d8c6ab0d52022c9fa89989327493c69586ab0cb6194c35486ad07ba165c2df8993132e315c5d880c7054634fc167823d164534763d28d19905e1eca689c08b0546031a66cccd91a7d344641787b3083d343664f874f1a7d342606d92aa99db493c15a80090d5a0dc435586b9237e4d141ce4ce781764b6407e41398272333635580090a71332e3558cafa37e3412655c1330d5a06249968d05062e0dd264ec6ab0a71324635586a924e12eae94380c68ffb0a6c1508d268f4f019c15280c68593196c32986a905911dde1598d0e8e5f016c2c78cb5044e08ac397470b8ffa20d4368c8430d810b2615486270c5a16ea09fc2af047d04e635586a9027e04e436891eb1b120b243d38d7b085e4b340c492f0885f3664385829f0892020402d81c7085e165c3bb8cb48f4f032465742c9827e04e46cc86a90d561b448f58d89089235243d382c91af51e9e09c8d490da2034464882a31ab11dde1138d588da304e436880cf01a234346ac92911af51d3e15193be8da304fc09c8d991b2211146bd82c91a9217bc368870b9a6a346464946d1827e04e46cc82c91a92020409986a90d5a10bc6ac82270da24d64540442f80121ab41538d0906e10b26040800900b61aa4356808b270e0ab49338d3504c60dd41b88265054207040ea82fb06ee347c111820d0e9e1d1c3eb882d0e161dbc05d82c9031235649488d0c848b0924008814082730024122842f0272032464e82b1197504e609c813f085e493c14f93e10322020402d80bb0e0620b437c8777192635443b98c9c8eef09142178009054a32ea3b9c26b083910be1228777085e032464e82a7195510be09f824502721ddc927808d0d561aa421783af073e0a548f593e10322020402d80bb0e0e20743d38bab054e1dcc676859712052eae09f924f00b6334469591e71add240e4818d288ee7493c6b88d2f0ee635523bbc245001232ea09cc6a90d5609148f5813f27c2064404080090ca61ab432e924f02724ee46658d3f05620dd41b88c9319220bec18b83772522332425d8cff01b6124c9cc93370276185c5d54139827e493c122808d27c2064404086ab0d5204e46668295055a0a8c2178cd11a5635441d7859701a2089c3bb8d6e999b04e412286ab0d5202343568263006a10ba09cc6a90d5609148f5813f27c20644040805b1a9a349469f82a10272324497f8ccc827304fc6a68d25054234fc122808d0d561aa4153842f075e04e2666c71f00121ab41ba82fb258633249a78d3c995710d464d4c91811a002435486ad01920844648441d8076025a122c4e5027e4f840c880811b2a091420e8d451aea0ac415383ff1955107612284e508390ffe06780d1199a342a122c13f09ca36541ff8d45053e4f840c8808100b6091405d80cf01a2342c6ab92911ae9091609f84e51b2a0ffc6a2829f0322002402d86ad0e0e207438f874b1aea0dd41b882fb048a339c69943ff827e13946ca93e1032202041ff80d10192355c9df8ca6995734cc6ab8773844e1b4220ec2ad1ae90ffe02d86a90d5a022c9c382631a66009c01a81c103aa0a8468e8223196a163c1ff9326848b016c92f82271ace0e146ab413f8102002402d86ab0d5204fc3b9841d011a47ac3d1842f1b1235241d78d850082102421a8cab019232ec14a82a90566356469a826b038e089c122807519a74a343ae441d8ee6334c3b98d91027e020400486ad0c6618ac6ac823f1b2e08cc6a4841d259a019444980c6883b0a5c11980d10d52189c2c7805b1a2236246878d35038e4bbc65a874b083a20743ae82489a2303442208cc29963089c658925e9a130e146b44ce7862e4eb41bd4773810206443b9829505520acc15a8cd11aa234ac6738cfb8c5635f2676c05b088e4bfc6764c9b81a2032464d4ced80b61e9c3a583f3081234b46a981c7044e083a09cc4e50322020402d8c911a761b646928d41019200ec22382270271339e06884470b2a330a09cc409027202ea3bbc4090ee91dce27281910102002402d86a90d5a189c319862b0b1e08fc65d8d751a8a355c6c9837101a20a5c1198377059a1dcc3bb881d0fae1d2c38592ef017634cc2238d0f1b0d32ee35586a91975) (ReplayFast.packedGroup 6 0x346a381c197034a1c0a371c1a90dbf002463d811f1ac11ae6065930c85930204108818725ea0b246518cc51aea34ac9278d7125b60e9c2cb86df199e036c35c85ef1a7e34349d98d1b008a005c369882f0e0a1e9405d92eb0196356a35cc6531a560b249278d710b2e196c2df86bb0d521ab435c8bbb09ca04ec6bd8a49033605fa36fcd2b0592493c6b885970ca6196c2df86bb0d5603e40cb86df1a0a139435c85ef1a7e34343a78167030228f2108c6e30d5a1aa404582a304211c56013801f00f51c1e98580968dc700243558633250234fc3718c7b1aea493c2f78d61023e14e4381c00918f60f7403486ab0d52334403d804d26061bee6598a3e8dc734fc31992810ca6002432d86a90d5a16fc63d8d751a5635c492780630b2e17bc35c8bbb02762924981807a8db3013403d46d5801231ea0b0c4e51ad100269ae800882bb202c38a413f8112031a09cd3a927960e1418f40098272002435586a90d5a33ac044816100664dd409c929b19d61aac35680890012058406a8025006204fc36a815d010a1b6469593b91a7e345c2f7924f05661bec3718193031632bc6bd46e380b61b8c05d46fb8882348a371c05b0e0e207438f925b01f51b660428139253633ac0048cb72516058c09f86d526c6354493286ef105e1bec36c818b1a0a4a8404a8c9e8db304fc6a88139253633ac35586ad011200240b08cb70daa4994376882d0e361c0c14c808501aa016c05d80fd0886121c29e8d7a885f10bc66d46d58012033c06892e5193504fe09c815d00121aac35486ad0c6633ac927808902c200cc646813f054634fa217c5ef19910ffe01280c687fb4a54376413f8272002435586a90d5a33ac69f808925ce058209cc0090d561aa409c813f019e03441fe842f19363404043843507fe1b646b68ca71a7617bc36a8abc8db30ad49428baa885f0ff409f80cf1a050ff62178139027e03241fe86ab0d52327c92784351aea17bc55e842f07fa493c09c813f0192327c21a8d750bde1aac35486d580de304a35ccd2b249e1aac32d86530d5216fc6b8859718ad10be09f80d11aa204fc0648d0c87fb1b8c09fc139001210bc1fe80b90e4204fc6b68c930daa112499d8ca71972089c36c413f8e420ff42178139001201ac35586b90d5a183c15a837106ea0ddc17d813f0c5632ec3bb806706160e748df80c70ee64b4c4534777817233b43b987b3267234d23b9cd570886356209fc2b50c1e002409f8cbb1a8a110c6768d488e430ff43b983fd00121c843bb82b3197635c42208d748e432ec43fe83fd016e02e4004805b0d56240c6838d2b1af635c4113853d095a121c66780db25561c6c390882d10161bb43a6807125de01042c78cca92070ff400486ab088e14e46bd47fd87fa32f43b9d3e1249e11242228ccd0d561aa465046d5a582357a1fec42f027232ac1fe87731ada324c3fe86d512061b6602d806b0d56196c32986a90d5a29f455e8611047a17bc55d930f23d616fa36ac42f07fa1dcc64987fd1ada32ac09c80810266002402d86ab0cb6194c3548ca71a4a089c55e8611157616fc1ee86d9260a4b1436a80ba8ee70ff46558139001201ac35586ad056a0dd4315877300ce0c2c96988a7018d1dce1fe82b5085e00243568cab0ee60a5c4c9862b06e20ddc307808100b633b469b8d350466064466e499399561dcc14b800907fa1ab415a837505f60dc41bb87b380b632c23b9c00907fa1ab415a837505f6016c3158cbb194e352c3b98d0f062e32746a1840f13251dce6558009085e0ff415a8ca70c56352c11986a90c4e163c65d8d450d5a0dd417d860f010204cc02d865b0ca6349467685bb26a633f498292ce87fb10bc09c808100b61aac354899707fa4ee468b80bb0e0a20bc3d98cc3195a32fc6568cc3132e020402d8cab085e0ff49dc8d1701761c1441787b30e0620b437c8139249e347c6ba84350ee6327a656ccad07f9330e4cb8081195610bc1fe93b91a2e1aa415986270eee163c2d18d71198635f2665d1c31add0ff666589970102016c1fe8cc501761c1441787b3195604e435586a91ae234ac8f582271aea33548e18d6f0746107a66ac0bb0e0a20bc3d9858f262e32d2665c9970102016c1fe8cc501761c1c40e874b1956332c695924f044e165c9774ccb87fa33144cb8cab0102016c35486ad1a5634fc92782270116165c65a81c104c21cbe132925887fb265c655842f0102016c1fe8cbd280e02ec381882d0dda35c46958227038e1cbc8e1862b1ade4d9c6be4cbd801204fc69f49978312332c4cb43fd87fa10bca038cab0102016c05d8d2b0e0e20743a5805b044e4bbc2ca8cfa87fb0f741fe8d3e995710bc5d893471a9d329e156823e9207089c4814c9984be34fa5d8c42f1aa1264e1ee8d491a8a33241d392c309261c943d683f08ffb33143fe8d6c885f04e400486ab0d520ae44c98067054a10bc5d88cbd249e031c30a899897630a941ee8cbb0c66328a217c993054a00242178cab25224d544cb442f93260a949dc8067057204e409980090d761aac35486ad085e2ec4948837106ea0ddc17d8317197a35b464c8cbb018e021c4cc81810bde21c46858167194d32660048cff1992036c0639399010e059c64c4bb1885e264c1528067057204e40048cbd249e32ec5d880c6885f264c15293b9027200243568d2706ea))) (q (ReplayFast.packedGroup 6 0x1fd640887f48fd320443f446db90821b6a3fdc8410ff51fbe42087ee8f1b1e3440747f98f1a1fe23d0c78d0f411f5e3eb880c8fef1f5c3fb473f90161cfa306c82f0c191b4e41786d28f3b20bc3ce4743905e1d0a35bc83d0d6d20c641d86b6903720cc35b481990621ada409c8390d6d200e41b86b68ca3206c32847419032194236dc8130ca11836401860c83a31d040e840178db6005a36bc6d7002d1b4e36980168d9f1b3c00b47b3819e016c3d94c6380be336262bc0db00ba4a8a3b5c1890ed52eee033938497671a149224bb1811647e25d5c08b23f5085e03382168bff1aa42ff421f80ce087a10dc067043508660338218843b019c10e42638116098a12dc08b04b50976045825c84bf022c12f4b19811646b2130c08b04c10d3e356834e89f71aac27d46038d52180a27ec6ab09f913fe35584fe89f31aac27c411180ca0442052c0870149180635486008c0b1aa430245fd8d5217f21aac6ad06a90d463568350869b1ab41a64abb811246620adc08902b50566044815882bf02240af45018d561402200c069080101ee20d807a932f1a0c9014993876a474a481c009190920fe0048c82902b002464047fd801231f23ddc00918ed1d6e0048c748eb300246394747801231aa393c00918d11c460048c6688b30024636442f885e42cc87f87bb20aa40648718d730ffa39847bd8379844e034c0c481c701020a6402f80d902ca1d6c01e926506f21bb4377882d105e1b3c39387470eb21c4400b876b02864bbc92f824701e6156422c833b0cfe09b428591b08ffb046488e47bb822a44723d9d32b00e11cee068803d01b21cea378c75d103a1bc4394476f9b9205b46d7476b810203640b281408ec315a401b475b81a2059499592648e9f00f43a5c0d10e774d7c932472d90221daa122c165048a06d2394c0d124c91c7e38f816702ca3a9238fced302da3d1238dc11920250916041873f0e76202c417875f0e520912217c42f216643fc80c90e3053202040e3870920aa034c38a8f0d04d6059c12387610fae1c0404980431ef51c5602691c08e13047c88e4705823e436a381c11f202510be21790b321fe40648718e611f9e1c0c7bd80db031e03440e38081044e0a6402f803d24ca1bb441686cf0e361d1c990801701fa083c1cf83ed090e4534034840380be1c1420186ed0b1e20b497b470580e2010493691488e07036c0c780d1038e020414c8703048e1d7440e86f124ca3dea381c0d10102021c132826720fe3dec0299265014a1bb40b1882d0e4e050a05dc75d0eb62074417871f0e0a02ec07e46fb82ca3d5a36cc16301e11aee13381ec8c27163c884849580d2100a05dc52b017510be85990ff2032438c7308f0d053202040e380d1007609ac12387610fae1c0404b43ab8a7214ec23184fe84234e5c39641618d7a0e5a09cd0f7044e395203dc1a90cbe194c03d925d027101ee0d486ad04220db467a821102c206a49bf807b0e4105861d5938f03520a9c108937f25221aec35586a903021bec0d486ad06ea069c0b0407b809a494c03d43ab842206a49bf83ab1a7910962928b188423084424a437b8f1a1eea108c2fb03524a4415380850d5a0e149e38371265a02f40d38211084a1ab40d482a7070a0dc4060837b0db206a4153838505aa4b54148437b85f60dec0d486ad054e0e141b881a72522002463991c7085e002435586a9157a4e4463882250c72321a217c00918de4e3c35d86ab0d5206046338167147d0dee10881a90d5a0a9c1c28371034e02f494893c7265a02141bd8425a7661d3c933876f04ca007c8e0800918da31bc8e38c7118ce036c02281670196024c0a186f9075320b4393437b8d5a06a4153838506e24a441bd81a707520eae2f786331ad90ea667f8d49024a150c6a3437b80121c22108c1a90d5a0a9c1c28371034e4f1c38182b9010a1aac3548cc71982318c3098cd706f6110c16a8265085e3324108829d17d2091c5d983570eba1d8419d837d103a1f5c3c8874b0f7220d410a8425102a19e41d483ab0ca110be00481a9278e31ac35682a7070a0dc405e87150edd0846319842e83533584004821103511dde06b80fa8ee702240d080c68edf1aa4356939e8e43002463c470998ea17bc3198c88835306a40048c7b2382022435d86ab0d5a20fa381c05d00be331a36fc1d303fd06a60d48067001231ec35d807b009a014421f41a9835233aa11fc08b235d06a636f81a88423047c63d41a9842235d40408d05031206a49b68d511a0a034c695805f053202ec382882f0eb6493c0048c7b00c61c0c03d8d3f003608fa381c299001231ec35d81c70bde091c132826b193e05fc983423f80c61aa435692d500f6007c026829304c106a66b08d511a0a034c695829900be002463d86a90d5a06a411f92d51a36070c64e80bd018a189c2c7820f0e8e20b43b782cb04ca099c64c423f801231ec031822100f6013c68d41a99a0a06240048c7b010235ec2218703055e08fc08c81a88e07002463d8d5101a6017c14c80630c5635f41148ce9009e01ea371c08b0d521ab494c825e85931c2405d421199d6084406280bd00121aa43568c7b059234fc38a8262859318cc9b6924f198a084469592db1aea002463d82c9030e03042f787030dc6319436c805f001231ec0408c9f019602ec382882f0eb601ec123804f04de) (q (ReplayFast.packedGroup 6 0x50410882488de30ce40a042c5858a07b4635903100a6073c0e38297105e3d12162c1ed039e10bc37882c500a6071c14b8f75105f0364394803d0dda1bbc9a49273048e099436c80a48de30b140298387022a048c417926f0dea10ec378482f833203440e3805f052e020c106931105f6163c39d86ed0dde4d2493982470492099419c80a506d6058c15a882f01b200f4078482f87524adc7988f97031e036c3f080fd0286112c24384dd239a3e4a39dc0d10e5201e43788f91081a470c7c442c598d641ec63581c700be0a5c041811505fe0b147a58fab02c6099406c8729007a063c05286ed0d9e008402a92b7253e420407e93110742121c2c7849521051bc6068872900e201047c042ff858a099c39d8f4a858b03440e38297190e091c3788f4a83db0bfc06681ed1da636bc066811f1e0907b617f80a9039e07b470582c525aa40c2162c1c7052e020c13382470eba413c96e805f023204947a28fa720c6036402480fd0dae121c246839f23a6417a0f6c1cf085e20bc40a81ed00a6319c13282c5014a05ec21d86bf1caa0e3c7368dc9033204540918de31d021214190847505f62f5c638860098cf10bc0e7882f0152071c14b880f048e163c3ae92dd1caa06641c38dc901b204540918de31d0203f4243848b091a3a0c73b91cd037e125428a8c6683db071c6e482971c36099c0f68246905f20bc0e792d5038e0a5c123875d25ba203c2c780a900be020c0898121023e3dd47e2907b2276036402480fd091a1b5c2439131073e125217fc1cf038e0bfc63f823b1da51dc6769871f0ee23d1263fc1c7052e31fc6d7826b048e4a5c3808c899b5e1dbc3b88dc899031e5c35b4c7f823e071c782823b84d608ea63bc04302da024a3b8c04301250bfe0e781c705fe382c3b8823a8e8b071c14b82670e8a091a3b8c265260e0e9628d817e85ff073c21787711caa372406c8c7f0332071c02f829701060e1c122826504ce09a470d8053014a058c0bd81150246378c740832105fe0bf417d843b1cda1214638804b08ea18040798bd70e1e0dfc94f86cf0f224c442ac83a51a291d160e381ed8eba1d140f647718ee220be08f882e98db47642bf482f84ce20b696a907a8ee3073c122c1c704770a5c3b8824683db01240f641cf905a40ec6408c8918da38ac11990cd045a41ac069829700a6073c1608f5700b60624041816501b200f412281b504761cf439c86cf251a1c4c1cf807301e60efc23690bd0f93160c1ed41cf9eae1bec853805b031234c404180d918ee432408e8fb5105e326c95b83a926921f8462b88170ed6050c123868107ca14ac22b833b039e12643e48740993700f406c8c998e1e03c263bcc77105d324e0498005048d323606d81890dfa1be437f92dd07521cfc07d8141036a0bec19c837706d532260698ee904d6059c7ab80d9008632169318092990320b481d842f190238ac8538c851ead321e0e2803f048e334c0384c8581a606240b2803d00e21ecc3768377256e0ea463d876b06720db2640c82d1901011602281c51907024c9ca8246990340ec636d0a7031204640928fb51eae432406d816518da4b548354c6d852e099c0e28049048e1d7438992dd01e612fc07e482d98da3ba413580cd18d238ac01d90a7022a048c7da8f572192063c06d816d012620b437e871325ba31f607984c101f931ee17d830d18ae3ed263cc6b70f2e0dfa636c42f18da3d5c85382fb061a047c7da8e2b01a200f462b91dd0de601cc09190c918ef104c63ac43b21790ec61d983b10ccd31ce038927918ad31b62178c691c5631b4116906b214e0e1c1b682f106a531b663690a698e30ad41b94c6d98d238ac068842f1eae0e1c0cc8c6d18df058c0df4c6d807a03644204c6b852e00fc13381c5048e1d743a281ec98d3047c8534c6788d213fa632c7450eb921069af8070907b4a3403847098e123982190cc630e9a477462b431b8636196419042458312091205dc193017520ee0c892828e0f01fc383483980be32d241bc05f19f920d603491da8dc3018437044b3896612d2419c44325d520be06c93ba905b01fc9d848258d5a47ba40ed18b230d1dde0c58776903701a4063481783164aaa408c18b1a41107603f841c901f0a7498a480d8012471a03ac05b00e901c602d807080ef016c03b407380b601ca03cc05b00f115f6335857c8aff19ac2bf414181020502106c05f0419025e03f8096813701fc04d42478106091a0a1c08102850516040814487eb01841fa43f380c20fca049c07f01251086042842087e301841f843f980c20fe21fbc06107ed085602f8214841f017c107421380be084a081c05d020503f602e80fc81ff017407f410180ba040207dc05d01f5107e042841e88470214211409580fe025204cc07f013111ee336847a88f319b423c42498106092234ac6690d291a66334869888ef19b423b45818cd616022bcc66b0af115ee335857a9017209440b47f3904a1fca3bec8250ef91f9e41287e6900b20d440d41d1906a07423b3c8350ecd1cce41a87328daf207436b4745903a1d12389c81d0e251f864168cde8d9f20b436747b1905a20123ccc82d0f611e5e3cc87968f171e643c5476d8f321db23abc7990ead1cde3cc87368fbf1f843ef47d38fc21f4a3e4c7e10f911f0e3f087c28f5f1f843d747358fc21cd2400c8111001) (ReplayFast.packedGroup 6 0x32c0b390b3070a0a9c16a8265024a04647ab90c91f6a010c2a180932196069c6464c9f85220b521b2c365018d31f631d86be98cb0a9c407c1a7018d1dc69c69391071a46da39dc1a7191d07be0e2824718ca07ba295c5630c05073e1d083f0809b01340e790f6895f068c0328c8e89530a74407931104ca49bc05286f5007201da0e7c04d039e436a217c2990b2618721efc55d0c050de638986fc847749cc07941cf809a404c0e781c7053208ec1358247252e1c04066877102ce026211dc04d202601347828771039e013438a8e551aca0de47ba404d885e013411d909b2016435477d8c7d209214ac7248f6d053a071c0b3861304ca00ec065804520e60624040805f1aae036417f822b2226326495b86cf0fc20e7c39d8fbf023a443c641807307be104c884910523a612bc02b8583095209a2641c0cb105d1cee1cf873b102d14ae77d900b2092059c0658f6d0086426c14e818901b2020402f8c99256e0ea43f081430a5603f408c8fbe8a571374243852b2222069c29e404584de011263ed00b1df6047c7248f6d02da036401d80c9022a048c7df910f031e1b6437e809498d732bc07846d9a51a1c4c96e8c7d00e5184e01d80c919050bfe0b680d900760324420423b809a10bc0e782ff04760a648028ec3038e3cec069816f0086184a11dc23b0db23bcc01d8167044e034c038882f8dde1d1699280948db30a640e3874500761b623a2cca506f23a9211dc23b1c7a1d14110882e8e8b08ec77981671c7a06ac0be8745105f4b54837474583ce09dc14589b88477071c0698299047608844178c6b19421d1413581671913091c94b8701013131ae14c81c7044220bc001818901a632246358ca6905f1b64655423b838e08ec64f882f194336bc0218dc8905f20bc0218744993f08ec0e382990db236bc3a2c1191d6908ee0e380d305321d1464481c704763a94025924b1e29322606d818901a636bc635c26b02ce091c1088339041920be069823b1d491d160e382990db236bc7528745194d1b6606981670c2709ac64142ff839e0a6402682ff200a3b0c7f381c704d60334123875d251a047c6fc8227007601c217fc1cf009a1dc47799041023e38f411380cd05fe04547dc42ff807601c4377927301b63d8c0b680f0839f3fec0e7908e809b10bc0438715102a013484d900b21aa392402f81c7053a020417f90490312033c30986d91f7e01940d18f6d01b2059464c87e10d9e0e7c06382b5222a112c224911122121d2e25691d28db3036c067818901021b6403986ed256e1f8436780fd073e1cee24383eb23a6442236cc0810312036c0678f6d02ca326495b87e10d9e03f41cf848723a60f7c8844613807a3db217fd00b21aa06641c381151f7e3db401e82ff0456327c889452181fa477400b42ff8102063c06d829d038e017c17f80770dda4adc94f86cf01fa4c441cf848707de184a17fc1230876443c2099104809b1c54217804d211e38f47b1900501b200f417f904102ca1d2a17fc03d200a0364068822701020a6402f8199070e04547dc818f18e61ca417d86ed256e0ea43f080fd090e31c4877844b21d6473441781be82731bb4394404d8e2a10bc65681c7009a08841138df90ee204e414b8df91b9205940c480d904220ce40698e1b00a60bfc6f1830d19410bfe14b816503120364108833901a6083412382c1036a10ec39e8e6d0e26091602580f0841b1d7429092dd05f6315a026ccad0e2a013410641eda6662062026c1ed195a013417f80530356322412241ed995a1c540f68df91fce31ac08a81231fda3cec7d0873b00a600f439480d704ca1bbc05292730db109a68eb81fe841b37e479d81c7052e00f43948c6b0dda1bbc7f6929f269249cc029820d2622091c124867f04ca09a416c80a5067e058c3c280f10efa035c18242ff98d60bfc0b28f4a99670a642c991e9041d32c607e8cafa56e1c3a656c1cf1ff50c8623a80f2809b10bc0e7877101a606240d581c7052e01346e4832102ca036410887450672386c0298ca18a423282651c0fd2792050a290c1890ebe1cfc9a181b4809b06ac0e38297009a046409285211943091c644c26519111486069818900be0a5c041875d0ebe4c4c96e933525764ef4988858f1942059406c814309ba14843a28ca3034e4b548424ca38b1e32b407e8ca3090e14dc8bd4cada5aa3eaa651c0fd090e123429b840122e132867c88f3101b603f4243848d08023e22190c2fb061a0c846f14c89874a02923b8c1cf038e0a5c21781ed19423224769826b019a091c94b87010ee132261138221038e0a5c6448f051eea09ac066816d0086320a644c2971946091c94b870119120334655cdaf194f4b5476d4c89823e3222651c26b023e36ba650c22702721c54705413999421c5409c4ca1870e08a4113811f1d0a066440a8c9f837e05ec64ec6350d7d319e1708352858b0bec99b41ed839e071c14b81ed01a20b146338ed304d6091c64dd2970e021072643c07100763c1263fc1c7253e4d24106824905f60ce41b5424581a20912633c2c503da073c63381c700be0a5c041811502461cec1358ea51d6a3c8406c803d0e52063c37692b7253e1b3c07e9311073e121c246858f092a3c6239dc1c7052e203c123858f0eba4a3439d4c67838e0a5c7828f7504d61ca46698246905f13740b181428423))))) (q (q (q (ReplayFast.packedGroup 6 0x4152201cf4501963a921c6cdc902ca382a022c6f1009a0114201838d0c26436a39fc45109cd184e309822b0e3718e487646139ec600f403886ef24e6401406c80f1007a0e14153861302ca3ee48208c73033232b2309c115208205947b14403808a40140268e3d071a436c153838502321c5416a8fb91ec63bcc08f8265031e036c021816d2082024c37e86f9191a4b741d481a701fa050c28f90ea87cf0b7c179438d808a438a17fc6cd07310116378804d008a0bfc1c683e71d86100c11586392049100e01d80710dda210480943e7871a0a9c1f382231fda404c1c2939087cf0e3480982a7053a0e149c88fed269a0f9c376818718fd0f9e153829d0106017c9a686ed0fc231fc65c81a720450e36153829d038e0e340c38189031e100c11183e70e36413c782838b05aa099463786128e370e340c382a7070a1c6c65f830d06e51c6e1c2838d0312063c201822307ce0a9c16a8265022a071c14e8eb50c2605b479843e787ce31ec8274403871a06240c382a7053a071c39f84031da600ec03886ed253e4d24631824905f60ce41ba44038e7e1c6c1c68187054e0a741c584028e7f0e3463d8087054e328465f471b871a063c0c48187054e0a741c28c7f0dda4d34038803b007a3a941f3c385054e4e447d5811520610e3614e81c7071a0f9c115871b0c7244fa38dc385054e0b541328247252e1c0420e86518c723c921f3c38d0ca20f9c64386ef264a3c14827803b0e3519461c683e7054e0a741c58199080731fc3768c8687cf071c14e83e70ee10e361538c7b071a1bcc39f8403044619441bb838520f6413c99e938c880731a482784031ee931a61c686ed10830a740e393490ee3091c13282a7070a0b521c6c2a700124d343b88651071a0e1483d91b727191dc69a682a7001201c401e88410ee241ea420c2a7070a4e447a5465184564e4431c908685ff406402286f105fe08ac02685598c7245621f6d07f22b20fae9c6851b067718dc35f42ff808a1bc402682ff01f20fac6b9829d038e020c02f8f7b01b200f403886ed0dde4a7c9a486cf24e6318c98882490ab219fc19d813501e6114c32886e906090fae02283ed1e1a00ec03886ef264a0fac7bd471b82ce02521f3c29d0106017c3ae9313251a4cd49de807100f24c44020803b07ce163c78a91c31e310fb602686f1008a0bfc1f6905508063dea37dd22506f9100e06c803d02ca21021f6c08700ca0a740e3808300be065c7bd80d9007a01c4376929f0fc21b3c988839f07da031c8a682a90806456c256844b22ad0fae0b6809485ff3f3c17f905507d63c3401d8167190601c21f5c2ff0df6036c1f5907f074a4e3217fc6fb01b60fac83f871b1e1a0bfc7bd471b80121c0e9c6817b82f631f21f5c29d038e020c02f803f269a1bb495b929f0fc21b3c07e9311073e121c1f580bb8b1e12548a640458de2013463480451bf21c6c63b8063054e0a740e3808300be02ec16a8265048e1d7498992dd277a1c0c65c9023034e3f9c79d8c8905f61dda65cc44b0c66409a644cf3b1fce031c1b5808706a63b0c0be866302de180c4404c77831620b63818fe681770e148094045853a071c02280bb0ebf378c72a820d996e372419c82490ebe4aec3b581151c1502ee72a80db031e0a9c14e81c7070a20b46d7820d1c16059c05d420d8ede32f205dc2110672083405d482d902a10f463e40bb99760b52022c0bb18ee071c14e8c89197201144164cc18aba161265cc167209d322604782a7070a0b5438f8265191131de08f838b054e0a740e382d504ca091c94b870118ee3dd265ac16d1ee902ee14e81c7197202ec65a8ed303121c7c75280d904220ce47828cb783460a9c1c2830d06d532d60d18063054e32da05dc29d038e017c65f87151d6a3c1406d82a701060e1416a8265048e1d7496e8c5705f61c7c10880bb067232d479140bb8ebe4aec06d80bb028532fe0c4818f1f4d32f60cc838b054e0a740e3818f01b6084419c836b05f632f462b4cb983320a9c08f8cb91e0932f638e82d5262632ee13282469973018c65bc087018d31a663490188e8b1d1438e4cab80be1ddc02480d718d51c6e38d8fa098d31bc463487091956398414e804525aa41fa655c16720a931a673087151e191bee0c78fce8de3013484786f1053e18cc86746f1a11e01347fd8c691c561bc477490b30df640ec655818918ea0a9c064803b00b6020431990cf05aa0994309809300221be41d487e10286112c22484dd2196430c0d391e5191a3ed2655c385214d31d60b68f568f6713740a246f198d238ac699804d0de242cc15387b30ee241aa3d9c23119551bee0268c7b21651bc6026808718d238ac7fd86f120761bec85982a70f66010463a47b3819e06243d9807106ee1bb495b83a919423ed406d881718ae05040a1851f05f60ce48658cb5834e0daa650c0650346031a64cc5170d7d1bc637890a698f706641c582a7194d1bc66508c691c563fec0268f5701b200f464c8ffb01b20e4495b83a921660a9c0cc811518f63ed41b5818f0de132860b190a7009a3fec63490b303320a9c715938d20d600fc043811502463ed4864818f01b6328440d807721861bb424692b701f932b617d837299433284655c6392199328620b8123219131a67fd804d0e2a31a481d8ca1214d329e1b88373194b0b9c1a94ca19dd2) (q (ReplayFast.packedGroup 6 0x330c6908d351952161269ac8dd0bba26c2690c8dd1362196c68b4ca992ae13bc4b884cb198623744d8807f1a4210dc6548d169a4323744d880851b1e345e36486be99b31f0c4184cc381020214661876119b1330e6618cd98a262652661c7cf0f82132c28186bd11ba26c42288477077a0f0c4d185dd0b0a195435044ef8a2e24ec4ca848108b613bc4c187d30cf614b442486c498df148c4d5c5050a9124ee288845d0901237646e88211a2d237666189a324d623744d589218c0e31ba46ec7810102021449086b119b224843598cc31346182c46e86b10d521e0469a89950d7e1e0c399808101061b3449d8c6910f6347c6904d35810202142754d258d521afa490c7810f061f9466189a30102020c69a8d250d6a1414286850b132a21ec4b8842b09de1c0c2418151077a24844ab83430b9e19342bc4d259a6a1aa43c087330cd20204042880509d6265469288dd0d7e1b3449d8c6906ae21ec490825302a2319a69ac781010202142818cd98a263362699c7bf0fca15e4325847689df0204042844d08ba116c4ca89830a5a13ba698c60f0d8534be22e84829a430d044904cd783f20bda661c0851a2e20843c0808119ae25c43b089950a16133441487df0a26348469288dd198621ec1ad89211a5b07e4693c2e105ed330e0518cc29a4b0d741b08359127621ec49082e102a20bd40bf8387069d348669083bd010a345c41087810102335c4b88761132a142c33488051a4a237430489ab0aba10ac2c2862b0bf934960428d1710421e040408cd712e21d844ca85130a1620a43ef87331a4a21ec0518cc49a4b31a449d81f91a470cc417c4d21810a345c41087810102335c4b88761132a1aac28584cd103e466c93587bf0f061ccc0418477089a192c32785131a1626ac2fa86b30c120d0c46e89210d7e347c43d8c690d9a24ea68fc513014605440c14d0b8a2619c42ae842b09f2342c2fe4cd78102021468f8cd709d626542888d1a9a3f140c282899508ba346e1e984829a2f255c33884d1241d343e0858d0d8d1a12ea18ec68d0639342e307851d0d81341e40988010be9341622d84809a070f4c2c54d0184a60d4a67fc51d09f533f642186c499f715742fe4cf58a2610ac27c4ced8a2a3372675c7bf19d3149466fc7db0a8d33760a884fa99b7158401b4cd9932a13ae29184ea99af0204042844d08ba13b44ca4cd58f8620a49074cd3899a3346338920f199f19c4375c6eb103d3336338920e99970ab41b84cc98d9a1afa663c5610abe00da634c50d18d133162668cc3830a32fe0d5854e997b117427c4cbb859e031a3b0c5070ec132e69c5837e996f4ac48c94cb586620e72655c2530bfd324e28186be991315742c34c87a7021a4a641c253069931fe1298c7b85c20d3263bc1d504b931be04280830edd31a6040807f18c70d7c0bac1b302e9315e9d587cf105b4ac4907476f8aaa17d23b0c45109d91d7e156834b26d51c7e02f87ab25f249bc38dd2fd001a083a382c085088a1f82381c51309fd1c061d691d28de308cc1d3840f0ca30fcc1fe80748c27066c063455982de024a279c04101a208cc20a80748953158c2fe4403808210241f983fd00e50fbe0ce80e102b10fb62798aba87d707fc17182f4872b0eb43a5438d82b24a2407484f884234c949898c92841b15ac3b040bb810e060a053c5190d7d01361dc83b70ccd011602686f1008a02ac05380bb1c7a033c06490411de63514106870320dd08367b1803d010e070c11190e3054e066440d90e70e36103c2ca807724ee083a05dc0a7008a02ec82080cb0e2a3bca05dc705014f011405586f1009a083406780c9014e3f9c7618f3b0176021c01e9019054e0e2c0cc881b18fe40843768077081210ec80f40bb8012088c1158fed07d64092053c045041a032406780ab0de201340538ed3017608ac32840bb9d4a3c340cc838b054e00f463f86ed00ee3c1431c8f25082e048c79040a7808a083406780090de2013405d80a7044608ac63d903107d64192053c0cf014e02a40558c7b1e8a413c01e80d9038e18e4832839502c6084419c8cb71f4e0e3437683ed00ed0e360e3805f256e4a7c36780fd26220e7c24383ef0b1e0e321cac2a7070a18e483283ed00ee0e543768fa7034631fa1f6c4150876416a1cac1c700be01dc25486ed0b1e4adc36780fd073e121c1f7838d892a417a05dc045041a033c82a820d00121bc402680bb044608ac1f640bb808a0834378804d017644720f7c3950d7d02ee08a80091ef6036401e8fcf01761c0c83f40bb8012029c05480ab03de008402a91490ab2071c02f841500ee1bb495b929f0d9e03f498883a1090e02ea0f7c17b0ab202ac0528265087607bc2bb9148841b01141068df90e2a3b0c065882c841b0114378804d0c26071c055820d071a1dbc6d780cb1c1632f43af438d871a100c78280cb209d100e1c681131e0a32d465e8fc4871b0a9c0e380ad015202ac1c28119023e0b5438f840304ca036412382110eba1d8c94b833925ba4cd43c6838d0e02032c75a8c570c66082430e8f268e031c04769804301350e369528c62841b1c546e48c69071a395405580a918d2382c06c81c704220ce41538385041a4e446f18e1b254a32aa634ce5503320e2c08a8de318de32f2420c48b01f91dc615387098332031a309c0451cc21c2438a8f0d0196) (ReplayFast.packedGroup 6 0x223a42ac08d01160f7c30488b88bcf0cc4460900b11a63d1442a850f06b60b6433b85e691b33cfc79a81671d39179e334808d011613349078821100a236468a85510c06238c2f385e921b523660468089089a114438188d8a0170cc4043808910ba236428b900b017e02f4044813b06ea403a805c18310a92186043808b10c140162e891aa9fdb021c044851903053f9e8ca89109fc7023404586090c1624941ef891e9f8b144c4cc4f5f905a200a777c08701163bbc0b68f5e9f7302f404680891f4e14ec27e4f638aaa15ea780c0bf017a02341ba81a8933326644404cb7996e200a767c45108f1217604680890a222172671c1bd0301217622e84fe8f0b217405f80bd1e8a1e141ba802b017a04446718f571e02221a671c33719c6221a42ec7851e8a217401580bd022202fc1b58ecf1ec6338c19a88869ec73c3c443835b05b202340448f630f160cfc09d899f1efb118c3814f638112212c7b1899f0276403a7b1c08d0112118c280851d24513c3e26b86c91e753b3e01580bd0222216448484d719c63cec35e8fa7037e3c3c47d4ce3822a3b3a0f6c08b01120d0c67181ec8f0f20043c348ef90261fa42bc486183f20a423c2c7851e8a217443088ef10b219dc16c86691ec53dd61828fbf0d293d8e281808d01163c9c42a83591e2a22041ef860110ee183c3058f4ba6361b0a793c08701160b4c1474f1586b23c52477c0bd017e0dd4477499982762662477cecf022a3c02430c7851e8a217405f80bd06d6218442c88ef06b6140c3348f27100a1e441bf81ab1d9d3c9e043808b1f222304147829105720df43c992b103f223fc44785d10d32145c7ba48618f0a140c3348f4510ba03e4043808b05b219dc793886106ae0c143bd877d0f0620143c9918f06fa0ae4136828f10a93c9e05e80bf06d63d140df8ecf810e02247678f269e1f022442c88ef027606cc7f147858f0a047425e8f4501f23d8c7878f4110b13c3e42e8785023a3c3c08b8fe69e1f00ac05e8785022212f47d3885d01f23fb447d4785817a00ac0888fa71e8a02fc3c2887106ea3c3a7a0c6771f893c3e05e802b02223e9c68280871f723dec7be816d1e1d3b3e7a58f4102da3b3a7dcc0891ef6406a79bd20110893c9e79b8fe28f0b02f401581111a0a3d1442e80f9010e02247dc8115200a1e147ba8f26a00b216443384cd1fdb19dc16c8fc49f7302f401581111a0a3d1442e878510b23dd409d8fb88f0b02f401581111a0a03e43c24fb9810e02247dc8f3c9fcf04ec7e7c08701123f8475e816f1e691e1616c87850cee219c2668fc5860a483c7dfc6e910551e1633b82d906b604ec19f92010f093ee67f4816f1d893e46046808b0c12182c7c889049f6b147498e4fab8a4613a27d3c08d01123e8623184fe9f2f00ec03993af08393e4e0de817c9f230f7c47f4f7b899a25a27bbc1bd07313cc61ab8f309eeb133447a4f318cee0b64913485d9e6221747a2c0870112146c0c14f3b8d0a1a92798c8eb005602f408880f91e763cc47ab89290cee3d1425e920f103e1de47b6c3051ec70b5c17a4f5d9016211266cccd908ed321e3348c869e8b02f401581111e763cc47ab8929010e02247a28f269eaf1a1426b86cb0d493cee05e8115017e021c044833106d63cec7a58f379e6e05bc75f4f4b82ca059c74f4f3b810e022479d4ed582da3b527a2c4d112213cee7678fe302da3d02798c0bd017e0dac780c0870112403c780816d1ee13c9e7bb901502da3c1a792c2ab03b60862791c6091e43184440288431b213c56304823d10324ccc19e41e183c2078c3334f058cce078c1a947db8f021f6c2a446cf80be070c3674efb87220b5276dc445074e165c1fc4ec381b6339a75ad2711d03144c46e4d99810a110c3f04d97819a034c6d04d95833e0d2c0ac4d938bc209726c8c6790d85363e15182831b17075412d4d898aaa46aa6c3d1a90d2936161ae837e8773119425583b90ccd0c26032830899bb118c66e4d838aaa15fa6c0c6691aff464c1ae93809afb1f34274430980d212e2180c3010c920c226bdc29905363d726bbc5ef084135d695d86ff012935ce0c780db028135c63ef88309adf032401d81bf02c60252190c04b064135b604582ad018d35ae2ff91ea9ad3035c06d8e909acf039c8d04d658da61bba673c05d19cd358e13581c72749358602b80369abf1a2c3334d5b852e071413382469ab311242c883f29aaf067407081109aab127c2004d5383164b7c0804d51833e0d2c156836a9a9f0d2c5d547dd8a16151c3ed87dd0f7e4ac423d8479080e191c34946eb8dd6464a6a6c51b014606126a5c2a706e935268cd86c09a8f08248504d4593fe0d7c5bf4d438aa615ea6a0d19b26dd34fe3f787e29a7b152469dc7df109134de3e0884493631a1c2ee89838d921a8a46ec46309f521ee169839c89df260c277887b0fbe23744d884bd09ae34da4c1c849130613ba69cc6592441260e46e89b109ae4dbc4c14d3793062656292854690f72654286887a932b265427749a38cc216124cac9a3132a12f404080850a0a148c2758d358f02337a690c2ad06e5330e22e847e9347145435589a299530d5c1a049a391ba345c4d84971876a4752350c5dd0d41255e32986be8fff1f9c3ff44ef92ae13bc4b884cb198623744d88d2113460f0c6548d831a2d34864ab84ef12e2))) (q (ReplayFast.packedGroup 6 0x40ee06080630d5614e44814d9f9b3e36840b68dea9b3f05bc0b28d9e86f302541bc80f2a0630a8414c8e5d0c5a3902813c50b0a91194600a80050ca1383629d8e0ca04b01a403185cd07d239f2810c505263d23de2ed88f6878f0f1c369432d8d0e0cb442a501f889e11da7c9c68706523e4a201c3a10805406e25f84cb12953f26060806900ca14ec80d853893031e741e4431b866a0c6c031901f1cb20c6c80f806500d212e48a091351f921034246894a91ef260447b82091141407e060806900ca14ec29c86852037118c25b50198d56483280bc0631cc90c6e26b831b0d3e0304033853b21560c6c80b80c10a761a7c034862b226a165c8a1501786361a7c06084d909ae14ec01480190bb617744aa896f13420f6c1e1912a86370cd418d80c109ae14ec061901706e6448280bcd3910a90c6e06180c100ce019418d8687063e21541738370a02b48a4809c37d201f1e5c425500d84423932805c4390d7d401e6ff82291c054006115823320653fbe14182d49fcf3dbc6e0822b1e9d3f3e90f84769f8b019c0318e23212a08b48344fb5844e088c8384f9380ce019416f831e9f2301a4033855b0b753dee03480631ca6089c87a4f778bf217ec2da4f57853220e2370c6e1041d3d160c792269e7f0e8420283f09e6b070c780c2a1041d35c68258227207933ce06c816d0285338e14d80cd25f932de92182168f73108430e87d70f712ece02e819326ed085614e8214934f063c06d81651945266612387630f1a18724bfccb90d3125b6099833e92d31ab435f49658d1a199a492c3c3123f15542bc491b864e48da385c1991ad917c638585f0922f0f0c6994915885610fa488c2e505ed2416282852309cd23ee051828e91e7182c1ae81eb05820a02295c08d011614aa475d12f1cba102489c48c79c46428c20490a4918318442cc488fa112429c2f790ae90cf082485648558d961a8a139cf27025f0cc40978855125219a44638fe310ce224c7f3888f1042201413985d5122109ce043808b21c209cc784488f8a16141448a885d1235220633484d10a1a3d7a433c331025e231c47580bf003600b410b889310ce082449185d9123e07fc0f580bf017a0dd483b4867918e021c04590891dc209ac31c909490ab04bc46388eb0662006c01686cb1102215435185db1246177448f81ff112607ac104906890ab02fc34286830bce09bc8e889171246149449286270c22450a137c08d01161954301412f9e0204bc28b8cc8825f04bc42a826f066225e4473808d0116219c1ef886b136d219e45f896112f2239c017801b005a26a41ed81ff0786219a435c50b0cda223a433c1eb20f1215647988fb10ce0cc4365885510ba2ecc460886a90ab219c19888551eae21aa42ac8fb10ce0cc442a8f57118302f4044897f0a6e230242ac3310d96482c42a48fb811a022428e88fb0a2613f247dc8670662148c7ab897e91f319b479148f5811a022428a84fc91e70cc436580bf017a0dd47bb4867890e0cc405f80bd10ce14dc1ba85252241238e1d39292918304ec80b4881817e21c6016821690cf121c365833110ba21562f386a30a260234043802f003617741ed843e8bcf02f404680890cae14ec280426f825e0cc404680891212230413788fb10ba23d490588f90bce147428087418cca0bd22f3cf9106b2142c33688310f86021c04484bf089e09d40d5847902fa21640b28fce84eb35c42a4426f84de3d1442c426f82763d5c28284dd11823e441ac80bd011214dc47c93ab0a3e1f4c679883083df1d040f6c7c308ed04be2f38087011204bc0f781ed0a32338a0f6c5e7025e0cc40f681ef003600b413781ff05f109be42e88710a0a19a416c808d01160f7c78a888083df07bc0f688670a16133416c83590cd202340458f1511020f7c43b860b196d07be04380891f2507b604380891f262162097c5e706b219a41988f010f0a143413a81ed1f2223d440c885d0f9623ec09d93ab11f22154043808b01121354762900704d609bc8068fef0a2e07bc96a812e90ab13444794605835604aa0f6c2750a1a179c1ac86690662215430586b7100a1e2c41081ed2326131c4b286051ef604ec9b04605811a02242318fb50a0107b63c283310bce09d40f686690a1a0d6442a860b1032466c35b878b05b219dc19f813b10ba18149b7897e8c0b217405e808d0116135429c91cf0d86183c30241ed8cd214341ac88550c161adc3c582d90cee058c0f6885d111e266419f488f85b23c520f6c3590c162064046808912ea08f42aa81ed0db604ec226870312d1215633b850d06b219a4046808b10aa2014410920f09a2223c4ae83df12a5223e16c850d1e29215604680870116182442a83df12ea145c1e9843e90ab02f4044896d10ba264429c813b0a46405a13ac50d0bce0d6433483311e02023404584cd04ea215433b920f1042207c402919b0c12182c4d38d310c012156266850d0cd23e4447f880510421a642e788f284eb023404583df099a14340b183590cd2021c0448855111e238c8c98821100a182436686bf1f8a400413a8ebc91c7023404583df120a08f487085d511e5223e1ac86690b82223c7c888d3900a208434c488f817e00b410b808d01160f7c1ac86690112464c41088050c121b342ec86bf135a3f141048ff290ab143426683590cd2215440288212326) (q (ReplayFast.packedGroup 6 0x1d1c64892490976124c406897a8c5b0a7471a441980d2019c20c8f5508320cdc316898d00d2048c7a1498d883201a47b9462d931a010420a841909420634067806900b23e34316862b0c723e3c7b5844b044e01c43768d990fc23e2403f8f60931b10640e580691efd22862ad85848e4f0a6435c44198396102420780091e5a3e120e5c0630e4e10641de84a100ca072c2498db9081e3cb479941cb80c61c9c250841903960ef419b88a1081e3cb4450844700ce01947ad8f33086210ec0c98f951d5602141d3803b0192263476d8f9b0c663dbc113829920be048c7a4498d819202140338f5b0186016401387a525f2346499292fd0842107414e85e104ca09747b248a180c6111c060806700ca01640128db91b7e228421c84310876064c6e48d9b074e26346e7859510661e9468c841f09ba13946dd815b19c7048c0c2498d80c6019c6df80590c5618e46e88dc11db64be467148a180fe02146cd84371b9118b603380691eaa0a641508f6b0c5a3e3a44ec23d231d1ebe03480650cc2195425d4419866e128428e81cb00d20194797819308623e24221889d087211f427c88a107a60ef425e8523131a266c2e786990f5e1062450c06900c61ff434e86be913b018c03487fd08763a8c03f84390d7e01a40328f2f00ce3d540318dc700b21a7431d84db1ed6121c7e341cb80d2019c03187210872072c72990730d7e3274364862f226e22ec2dc90808397018c6e184a1088e10ec218806700ca016420781cb227e3f2c8568f09010a064c24980c9113a3f1c87d489d80ce42b40328fcb086244fc02c8633228a0a848418eda8397103c014801911420f6c1de8337097a1f242ee86391f8a227445d86990a16072a450c063066e1284034806700ca370c7b98f2b1ea2103c7bc863909aa22847b34e578cca372e32c84ba866f3dec19b8dcb087201a40318e571ca6104c8934e57881a10147284dcb866e3dec03480631cae44cc21c840922510cde7bd84a10a3a0c2403280630872145c28d8dcb1f8604a419b91ca9b9701a40318dcb1f1610247c1501b8366153a7e1d01b2136258a7bdd0e7094243ac7bd90bd1f853f1e068822705321f8467386ed000601c27e1c51d06123f0c03380651f8e103c88b90d111423f6a7e3c51d06123f0c0348f8a9f8701a420b840d098a3e34034806711ee3d527bdd0eb00d2439c250851d0612019c0328f7b22663f1c85490f91143124c11388a09ef701a4250851d0612019c032840d1f8642947bd848b114143b620584111cd543ae250851d061201a4033806500c6371c6e18db91b7e372c249840b1b9e23de2688987065e23da873cdcd18f9436e86d9167082e45a286dc413082a45da86ac409081e10348b650cb838e20e2864c29d262142f60048c9ca1371324260897684ef09dc20e93af00e1423e11c918ea10f333c9be50818b9222c2739ce7d080a39ca7c0c2211ead3b3e03187bb1b9b019c0318029192235ee03d88149a93141c76747dd9cb6101c72846e78d26352440f41cb90421efc23d41c98396072436d45bd8dce1a4a250c0c100d2019c032806300b216f418d8f811b8e370c6dc8dcd1b96048c6de818b0942136c29b851709ba1174241843108760f4c6e48d9b010a11041d39081083e032c31c862b06f637046bd870c8943018c6e580671b7e37340348dc7063600a400c848709aa12848428dcf080e16546e283db1f221f72842c06500c636e40c580671b7e01a46e380590c7218ac6e08dd11af6034c224859721060fe4007801319cd420e3d492f923ba4bf400580fca103018c0338dbf00d2371c6e78f87134316544d089ae9f030c6c7c04e8d927614e273ace8d080e39d24b7c5550c0e15ea3eec9af0fba25ba83fc55b0b0d26862e485cf134112de3308655096d40368068e30a077145c64e4f9989a2132c4bb47af8f5e20a27a9c0810d713ce638286ec8f73154c2bc45ed881210348b6918108623e1c8be45e38d9a25a22dec31b00ce3ce42de8409081e10347ad8f991f0a10c421c8f9508820e9c7c38f531f360a842cb87b9135e178c2f687dd0d3225bc41083d30fca15e44d04f53a0763d4a82fc0590316495a7c3c3a7088203042c7853b0a72121c26e905f07f116f679c903b00d2019c7aa8f8d082a08ac7bf84390b7a3e3c7a9c62f0d7d16f60348f8d00ce3d543078593116216e62de86550b713ce681d831b1e723d4c7c0c4bd09a2132c2628977130e3da628b8d049ec310d47514f5380ce01a47aa86391ed6089c2e088bb0d3220a43ef85470a06327279cd03b08123cb631c86350c56019c83c8f531f0e3da406882271e5a41ec7c04f2d80ce3d4c2cb82a10892019479680c3018201640128027010a0e9c3dc85e10bde3d8412e826524b21afc80c818f0a36056c79c507b8866327283cc635201541de83b8415081244da83bd127081e44b23e4c02900321f227e2cfb51f8941ce0348067214a08ac7bd8639226d3f9603f803b012a1bf437c928d25ba1f84038820701f50de60b783789d833b047f2816d1da13b060b781651d8141c6289904e9a37116c28b8d1aa0df17643448f90a0d719c43605065885617f2831c4f50a71344604283a71a21417e68e841ea0b714642415055874e107a761c18f1d85413e0608025236e056a824c45108ee1ef43e584e902ca03c2820c5110d7d) (ReplayFast.packedGroup 6 0x1a4033820320ee428c394863921e5080e031872120f204e42078203086244fa101c139081e09140e58067215a1ca487d934d20fa01947e580d7007a01c4031872100b2021422083a704061c74891838b20a21ddc0c58705040e4bf21c5c38b0db231f2101c0651f96019c85680c300b21b4c6e482050406438436e828303160b54828838b2245091609c840f039600f4061806900ce019402c80270dda1bbc3cc9325048a41dc8568fcb01ae10c421d913f1e1211041d38421012e37242f0826504ba4382122c24500c61c8483c474fa28644f42f790de8e470194096469d83260e4624980fc848b04e4204806721461bd496886ed0f624a7c061806900c6009c315863911d643cc22485970536089c16593110c3a09946c990d88273072c034806700c61ff412281390722429434e90770c5641cc31c913921ea0a6c06887290dea4b4416683770e451a7612281cb00d20e4403390a5027200f406080250d3a44dc115843908763c0c06480710dde4c9404a816302da472c80886cd12d2056234ec2450722072c01e813900d2018c3fe80c11b8218ac78190730c7244e4064807121ea0a6c37786f5264a4b4416683771add0e4609c824500d20e443a788510d3a442c20b886d22191a76428874f0272072c122806900c61ff44278dc100d21a72427c0c100d2019c4368c8d109e105c86387290dde4c948a983871add213e060806900ce43144278729070e1bbc9928d6e991b3c7420b8f1a90db01a403187fd20f11f263e4846d01e9214609181388e9f04e412280690e9e048c86d474f827209143a7838700d2048c4278413228d213e034914e8e9f01a403187fd0e471b6464e439187221b6403480630ffa31f236cc0c10a3606fa34ec43b21b504e612281cb00d204e482686d9208e1a7403480630ffa1c8c830843d06751a76034803d1da203243a7884f0dfa024c13280c30d39213e0348ed10192019c81c803d251a01c4115863920c11d3e0348ed102c63b0482980250182056419c80c300d20e146ca903f27aa019c0349039038e0a740648c9b27491b660e580690272019c81c82450182009439482990dda4d2482986d902c61d3c7688ec11b2a056481f83391ac51d3e0e58245027201a436c816300ce40e439486f525a20a6411380d1003233dc0524723882a10ec82c46d980d201947d280d700ce1d3c81c469d86620b521dfc06500c6049a09cc1390316019403481891f3e09140e5806500d2019c7d980cf007a018c3fe83931fb210541158fd100e210ec3778eb3264a258a1c9cc9d0c6a41c209cc2450396033c01e80c100d2009434e81390726145c28d85130872056c760884f10ca1b6420a83bf0e461bf44b18f1d0c723be411388508e47033c01e806900ca016494680710e521c147ec86391f791c1696e80d70eee081436b46d98186030403480651e263f4480e8963191a451a1c9c0cf007a01a403187fd00b21afc64e8c7d0c5e0e4c20a822b00e21bb4377932512c63be478f8f13053210c43828f18872700f478e910d12c64ebc3944139887610d421e80cf007a01a403187fd00b21afc64e8c7d0c5e0e4c1508139082a08ac8b28f3900e104e615080cf00d201648b9910d0e0a04e234ec24500d2018c3fe81cb00ce429434e8ee7087610f485d8c9d082a431a34ec06500d2019c7d980d7019e00f403187fd02de258c1bc86fd08da4b7436c8817218a121c26d831b0d3a147c35f90190a3621b220cc16f24c6258a1c9d16b082a45e2122c06300d201946f081cb1ca610641c98e090316035c07e872325a21c7403180691c12091470c8043009636b421d8e6a9c334c94031806900ca378406b80671c5201644b18dad087639ac21a8e191cee38ec1d18dc89c330064052826500ce01a40318e291cfa0a1470c8e4704420a6406982ca92c705bc4b14e7d8032374614380a4848b49cc992806300d201946f08e0901ae058c6588dad087609147354dc98106071c3694cb18086258e0658094872701a40318393024639e21c9c4cb00c601a403284bd018200944b18cb11b5a0e4c6fb815b02ee04a21c9c06300d2258c6588dad0ffa37246e8843d0d7e0e4c8e54dd180c601949ce4dc980c601a40328de101ae063c07e871d24e64a746588dad02c603cc0a1804b1cd610dc73b84e51cf6030429c4cb180c601a40328de101ae37246fb818f1962371a6e4c04300c601a40328de101ae030c060802502b646840b180f30e1e1c4c95b86fd01fa397c054818b0696024c7048e3b04ca09ac77d8e4692c712f403480651276258c25c851d063613444bb4dc7808605b40794dc58e261caa6dec0431143032c1bc4419890e018c0348e530ffa131473c84190d3e40ec26d441980c601a472984c51cf2121c73e833509b610644504dbb8b0a22ae3308482914322ec2e785c9115622c4250c3d31141106603480631cfa019c71485d5204a08a44d78e47066f18cc2dc41cb80d2018c2508337039610646dd8dc700c637146de8063080e373a6dec06500c6048c6dc8dbd092642126ddc41903961284034806700ca018c02c87211ca6388c6ed8e51088e1f740c98493074218ac31c88eb1c82165c1fc87ad1b76369c6e0c43d193936ee03f8299019a1c324c6c06900ce1a242dd462d853218b2406c51d018201a403280630052009432e86530d56)))) (q (q (ReplayFast.packedGroup 6 0x381c2038e0f083b00a4648907a839304e404d8009071602d410181230396072420e844100c638140318e4300ce018c71280d701820a641c98487092614ec80b441d80c639820e4c139013600241c580b50406048c0e580d70186019c0318059004e07247058e2b1cda39240c583a10096034c14c8309253a4c943698dc9038638f470d841d1a9e096c6fc833902ca35ca20ec265050e15646d743938316034c67341c982720e9c220820307c6026c004838b016a048c0e58063072610fc20e86bd0a36144c28b804b080e413c6cf886508e20f0c43985ed0392135c18d849310d107260c588650cda002404d84bd0396035c033806300b2136c441848720de1a6407e8879103e1c7433993250da6258c0e48da28bdb018c6cf806700b237fc7018e0f1bd6365c14c869f031e0de220ec06700c601647138e0701f636aa1c9c44101ae10742208063087a17b436c818b0dea1b3c06983931c991bd664e806700c6393414c8e308db3018c1c98e0e8d9f0e9c22080c100c601646738309090e124c68c841f09ba14dc1c98e8a8bdb030c060806700c6101c7138e071c8a1afc2ca818b01a608a414c8389195a20da20ec06700c6016400c841d087a101c0bf8e271c0e3914052818b01a608a414c872e883b10f4060806700c632747268e0f1bfa38c41d580d30532059441d8e8a87c7030c060934503510e2e0318029010a0e2c648881487170e2c0428063087a10d473686bf080e18d4742438b810a01fc0318dab0e2236bc2038433193a36d2184c71d06124ef21bcc0d719ce1f84243870f07c50c261f280fc816b04e400481cb040602d404d4277870a0dca05acdcd024601a403380630c7218cc31d85b91cea439c80c904f0a3610f46cf88790b22165c71840098136080c09181390812103c1bc80b5087641740048dc0816b0de409c840f0812072c01e809b0406048c06b8067016a40f481b8ec9061203248148639206608b413b40b586f204e420784090136080c09180b5071618e482e438b80120b2e21c8c7c816b0de404d8203024604e40e5838b016a03240688eca816b10c409182cb081e00f406b80591d96412c05a830920590b2e207803d01ae1ca411382990dda1bbc37a927325a20b2c20e8ed71da61f2404283a70d9e3b1a20ec26501ae1ca43779273264a103c01e8059004a009c05a809504d6058c0b6841d0f923fac82b8d4f20851076817902b1b2a3f7a1c5c3790272103c20481cb0136080c09180d720ba411434f8729044e1bb495b885111750de609c840f0812072c01e80d700b2033c0c58379087210f421986d9083a1c6c77b910502de11047f243798272103c20481cb001201641bc841d071631f421d8c9d220d0e2e02c841d081e10242f6871b07163bda38dc18b019e035c31c86331e2e45bc0b784491fc917b602c841d019e103c01e800901ae17b438e91dd264a49cc3798963269a31f477f87c91db117b602c841d081e035c060869d102e121c1f083e501f614ec79486391df90de609c840f0812072c04d818b019e00f425e80d700ce17b436c8431217a3bb4866896306f211041d386fd0df21c4c96e87990d3a107c28290488db3019c02c90bf1dca18ac31c807f12c6430484c86f908920a6c3f045ed8012019c21d8c9d217d0f8e1f180f2883b062c06780d70e52089c14c86ed251a4adc94f881707d20f9438d438b82de01fc067803d01ae01641c5807118d6062c067803d01ae1ddc40b8207040a0f841f2929287c711b426d438b82de00f406b935e816b01fc0e180b5269a0f846b24309819200f400c80270b061f240ff871304ca1bf420e40b58386088c03f80c9269a1bb495b929f0d9e03f41f180b5041d08ee0b781651d89026e09c82030476026c28e849306120e2a04dc1390476026c101806500c604a418d840d0812103c00480670db2327435f90d10bda18bc4d7859723051b6636c8439070e452a428c69d210d1536032806909720304746423b8396026c09c840f007a103406b806500c61a64094882903561f7c2a6854f0d3a142c286823b0e39026e09c809b091a082c268838b0405213e28e90868fbb0dfc3d8c7930e0b4ac49be438b866a261a105c06900ca12e47b4851d06363e6204dc06500c604a41018331039604e403180d7018603040df86d902c6082c6d880430716121c382871d264a026c04a8265019a0b54725470580c6030c06080ff195a398a1c5c063027203040df86d9041636c40b1838b0a763a1a1c5c1cb0086035c09c8c6b0d3909163ef87948417018c41f843b193a39bc2038e88840704e4031820b04061f743908dc11b4e41ec09c80630406395422080850396082c728804b07421f740328ddb01ae019c711872100b209148188639072639046f880cd031e4ef2105c1cb00c601941018ddb01ae019c7118721027210ec6d38043086210e472a8441074e091438e820b0326396464e8c7d1cb63e1c7208595045222c2122c07f00ce018c71180c300b2009c68c93250da6372421081c31c6e178470b825d04ca0a0c04b80cd1c81082e1018063039601946ed813901ae030407e8487092614ec72c40fb808601fc06b818b12c6032c37e86f925ba1b5c3f0820b01f5080e09c8069081e080c064824520ee10ec78442458406034406480630e4218e46e08ef48407072c12281390812) (q (ReplayFast.packedGroup 6 0x156c2ec85869b2f06cc6cb4de188d6055c27d4ddf8b861a526edc52504e9375e1a6819f02b537562aa86071b9b47642bd45bf8d0616fa560c5d50b922b026e4c6890b7d31062638c409b8f04ec5104db78cf614b498f4db38a9247d43494db18a4a30f26d7c51707aa120a6d6c671105936ae004895e925b002449648698cea21a26d0c03324e135be0628d6e9b3f133466286989b2f4edc9074d95835606023b7c6070edd364e33e86c29b0706dc0634cc58a3620a43ef8cc49aa7155c3398d151aa535ce8d987609ae3078c0ea85869adf098c01a92708e0b1c144224d658cc219542584d63833a03840ad4d5390421a526a2c4c709a22fe2686c4511209323622889050ce2323267cc03705de33de233866699e3041c25d4cef8f2e0df2672c61109a20f8a670c61107c53376233810f1a1932ce29190869963466c9144cad8a5a448264dc7cb0fb1323690386949903133423d4c71804e030c1314bb199020e0258cd36f1a76409a4d7c3c323e1268626584bf1815261e2aa8d1492c706cc4a4ccb9232507ee1eb81fb0b152496402891590424df2481c05d1aa523de26584cd183523ae26584cd184122ee2e59086914300244a448738cd621ca0b9c1b302e5220e2628c2690f7132c26684bf181921e60ca81be90e7181c2aa8d0690db19c47af4869898e3d7a375c67d0dd51bc622086f090cf40046b848658b96219a428c2291965126e33a849a8ab3021c2ac483381b2371a40ad0d521b5203630389248f93144c48a47a3833614ea275c50509d51dde03088328a9714142a5470f8a2a1c3a3a3c1a120c51cbe02189628e531b3443d45e78d0a179a393c6071b051b860d38c708ca7145466e4459833606fa162c0810d521aac0428cf123d633bc0418ce5277233843d18cf90cb6194c370415f8d561ab40af80330d524a24938819f035100a635680270d52030c131802501824924963806500c61d1c22c80db00d21ff401486ab24e220542208ecf00ce1d6414c880d120614f4243818f03524ca499782c506e90fb60d083ec8e370aac58c47118b2e1942387c15109f91bd60a884fb0cca0d4a373c2af018d1b862cb85bf09dd1b660e982168da7171c0f5860b1a850a96152821c8d9f074c10d431f8cca0c7a35cc2e1069d194632886e08d3f069c29c4215838e0852316cd4506ae0d6c50645ed86ae0d6c507449b8986113c24d423b84763b547f445678d16156c2da455980c6323a20ec1d503fd106622e84fa87cb159c01b43e38ce21b9a1f0c35306e90e2e2d091d48613076c5d8420b81d213dc8d042038d920cd435141cb8ad210a42fe41c984a60a320a0d3c9028904e604080db031e4a4a02cc5971e01002603280630272080c004874700b205042068409081e3f5483c8fda8283019403180671bca375c2058de90416131447b405980ca018c0048203027201640a081231ba90506204814100ca048c21c8fa28283103c03280630e8e048c64e8fa880b3002409c81cb0356050401e8409081e0724165805900ca018c3a3806900ce1afc64e862f1d6e3edc7ee85b902de165c43c405980ca018c3a3806700b21af4289904f087210cc7d88fd71d623e747e9863900fe11043938fba839310f4204840f00ca018c3a3843b193a3f5a0a0c1cb0012019403181c91b3a05bc021807f00ce375c0d587470272030c02c802712c61be41d4879905960c2435e84390a2610cc6ef904f1bc60e842038dd3088210846f480d903121ae40a085e10c7218b419c82628613018c03280671bae1d1c03486bf193a18bc6f485b90b2a21e2165c51b03090726004813900c601943a3843b087a377c64e84071bd103ee28b8482816b03f438e927301e9026e283845108ed02560e18f808013026c0e582030272002405a81c907c6048c04a802900320f6c26c84d501f60f8406b80c100c6016421d8daf1b42021422083a70596062c6d280d305320e4c1c5830887c3019c031843b1b4503ee00c802907b611b406b806700c6010c07d88a11bfd03ee04780c100c6016407d8e0b074e0f8420c8e031b2e0f940c98e0c883301a403380630c7218cc70785b913410f8614c82a11c0618cc708409587c20f8c091843907a631f402180d700ce018c04a84191bfd0256021808f01ae018c02c80fb1c06382c6cb829908820e9c1f28193031e37ac702831b09b6121c04a87a507f23b6c2ca8e110c56383a04ac06300b200949928dc9012a38040b18d9487cb016407d8043011e01fc06b8063004a0c249928dc91c0a025470081631b2a367a07dc04300fe035c0c580cb01f6258a1f0c3e30246035c060806700c6016421d8daf1b42368c0428441074e062c1658da501a60a641c98309090e0e2e2498d191b66107c26e853686f3187c2dc41c9886202d207dc6fd264a4b7418480fd01720f8407d40b58012026c10181230396035c09c806700c6016405a838b039215640c5843506f2389c7228dab0532034c0b78cb1264a0c221bcc4350316035c03180590742012c20383e50a3a0c6c1bc80b9015a1124184932512c636d43158db686f310d40318379083a36d21bcc18b00ce018c02c816f019603ec1bc8e311c420a6c3158e3287cb012c1d0806700c601642f6849307ca36cc07d8e2e8bdb062c06b806700c603f438e932512c6368c6d28db30532111c1c9455980c6) (ReplayFast.packedGroup 6 0xd3c4128f0306d2078c12a503182a24dbc62484630d123c12817c7670f212c4e1709213162540b62918cb0a05311942b28ec69627488c80e891b162540763058607165d2c4e17090292446304c80e8b2715ba2c4c815501da44640a4609850b05c219ac80e8b4d16f62dcc62b87d31f4a2c4e0998b12a03b142c335901d1826142c170866b1a4e079c412813320562fac1ae88130fd21c9c1e18c14a057142c2918fa50f9a48a2814c63724462c5c5ec835d202219ac6098c310a0a148c40288432452246c5b150278f321be2812d389200940765fb835d202f46ec1608acaa00307ac80086989cfb0bdc73e8a56961f2c3c5e8835d23760b0455250138ba24012808c60b0c0e2c52802c693200346a47b14feb8fca4e247b14d7d8cf6115c2968d7d0d893fa604f82ca9fcb147469ecd3d0d893f7e1778f029fbb146c68b4fdb8a4614141a98133263e191c8d24fd7877a10fa7e5c3bd0afd3a1e2858e869d0b142c74244258a4610927b0c5231ec13ea62aa85f29e0b1ab47828f029e6705446768f330a753e768ec891e9f17109c7bc4f498a1614146154e3b89960f0c04d45998412166270dd3ab0fa6315a6aec11502fd34d65f2835d164107b626581ec99df19ac6ea4ce58a7212d265bc2b3196d33860a88b1298af182470d43e387c6304e0a882e11627209417b4b03a33e483a4dac66d0a16234a4bbc67518ad25ce160918491ab11948dc4245848a48621f1c3e30c6f1b3472643e3a4463d2446a83e3180225cc61d84d11ef619c42e08693103e466c48d8fca87c723549118f4907c630c45fd897709a217042ec86991fae30b21f1c5051e92148c31b89770b8217644da860907c63e246708bd4936b2bfc6728b1287c719a41f184d115fe266e1ae892487c719a41f188d30c220d74589497791423dea31bce4d17b225dc58b8f7b0c120d747ed86290c6e18443608aad10860b046ae880491ab488c46a88eb1336316c5f48c13164a3e2c1ae85c10d322af441582c119dd266e7268cd3136a18d47bd48d5a44634d44cd860911aa2c0c5938f7b099617042ec86991646207c308919b1b26246c56a499b9a6a142c3368e3b0996266c7c585c10bb21a64469881f23363d945f3835d1645266e593899b17d60d747bd85d91e4631627c5c0091ef70b847ce814d1fa23e2c7bd85850b0e0f3c8dc4d359c9a334c7d486091a6a2c2a669c52319a53ea672682e11f5234d631a84cb0a46142c1708f9d026634d47d24fa98a46142c3368bcd16160d7440c919b0f961b047d28fa9183d3f6e2ec8c389fb349cc3d24fd7903e466c7b24e3b8cda30545818e3b17893f5619492369fa71f2c2744fd183fa0bda675c4cb19d647c23e0c7cf0f82026a7e5cc2f1e2e2d82690c3531a420d3a7e2c67918113f0e091817e9f7b0b0480a4fbb83a616ea368c8050da116f633a85bd23e13ece28e85469f630acc10b4f6b83aa3daa2c4c55b0b113eae8fb920e9f5304cc2ec8f9d9f3a20942c34d5f8ab6357a7d2c4511f553e8e7d185c90b962a527bdc5610abe3dea7d1cbff0baa2aa27cfc4cb16b53e7633185611e053e66160837c9f1313445e04f33817a3cca6a2c08900463e0243dc87b1a8a3e22640c50b19013e567bc834c84ab009c0f28255018d3e3e2828c309f1b474c2dc4f8b811200b47814f878a0a3e1a7c4cc29098a300a7a4c3d31e913e1e9d5851f1a693e163348f5e9f071ab428c8d168f5f030429c87ae9f030d3c1a8808b1ef13dfe044808b06a13dee7bc8037029a3c0a7bcc2ed05de00da05dc08901753dce33b867516853dbe938843e9ed70a8c12e4f678a3e34d48c64f658c2236427b0c52517b53d2628c86ad193a36ea7a1d0130d853ce68e985ba9e6703140d391fe9e5f04cc2764f2d8f220e0a795c50b0a0a30ba794c523263d3c7e2868505147d05ce28681729e37131c2688c0a9e33291430589e29b63148c6d84f178a4648a2789c50518a93c26282850d14813c0e1a9834f055a0972780c4d509613bf62828b6e9df72bd48c68af29df3173c5424ef78b9e1344767857a9deb14144e34ee5a43a301a76cc50514213b5e331834c9dab0b749074ed3877a120a768c3bd1b0d3b3e8d486929d97143450c4ec98ab617642c24ec78d12199a762c6070c12277a70cc6071c311cd639a922e9d830b9c1b3834c8a8b3acc2a2853f1d6f0dfc80792289d67464c4a4881f0a8232c2758c51108ba3a3602b84829d170b048dd4e878a0a2d72742c505161d28ae282850d14551b9637286949b0f181c6c3891e9cfb079c8024e758c1620120f6c3c303da247a736c3c3101a07b60f687ea9cd70d744a445718ae246c2729c4cb078611da728c2170b75393635691b69c971f9c3c94e4980ae0f6a360c6110cf21b02723c45119b139160f591aa9c771334718c67106ba3d7a70dc35d106138663048af68edf08e43b747f78fee1eaa6f5cdeb0fd5384629286c09c1b1fbc40f4e0b8aa619cc9b24e098c12220266dc58d0b0e0f5c66d49958fbe2652703c525263d1a8634286c90d412c662928b1899b319b466c4e058d1a042c25a4e038b9e20326efc6731bbd1bd628a86f49c03079c6f24dffa34e09fa6fec00911e11cde0d98c7887030ae414641758e6e1e5c0d9835f06a604cc0ba8381011e0ae41474df9a3521a626f5c7c308f537a609988dc9bcb))) (q (ReplayFast.packedGroup 6 0x157467d860303aa41c2883c6ab0a2a3272882c35726c1440e16f8964a1ff0d649b050fb8876157c2c290ef8e2a146c64e84350e424d1c0d442b7818e0adc48d86cea1d7246c1b650e789b604a286fd0df21c3198c66b4e79880e39e23d7c7af006d437e21d8704a1b740e40a680eb022e05fa86ccb4f099a2d6a86acaa12183132c55650bb90da0bd2174c68b05d2199a140d0c10502333485d4281a182208441587670f2e0a04304837d179543061ac835d16f942fe2928baca17b00f403950bb9842300c60f850b11f1426e1e7886ca133035c0c58ce6a10b3e649168340a02709848388cfa9f6b404c70b8fb520d14206160827aa0ef13445c650738d1a33da838c6030c42096a831c58720c3198c17b505f899a2bfa436c2e305ca00da175c66910d90ba617482eaa0a718a482986bea0bb2c2c2658b16a0b3416409381092341372e08384671b9603aa82cc107024d354e3348d529ebf118c7af50458a462c9a809d04520250bae17580369ccf440c73382272171415e0048898a0a7491c0d44b038ce22c0a828c52318293f1e02f8fc686770cec2c3504f8a4a310a826c3570d8a4e6c1a0504b87a2412648882f705c600da823cbbf0c222ef2822c22d0442388a821c357129140fe72d90fb044e42b281dc52314d940e628c9191090140de0c28183036e4682818c51d06c940b6346923e9f3f3e7c5b14f899f122f342658bd89f1313347c450258cf22de2809d0951f6a39027edc515029613fa7e9c52317d53ef63be88448a7f19c429f4f8b8a32338c2404e8b9d1642541158e409ec7146c21f4f5f8a2a13e279cc2d91e6708248f94f29841242e277ecb83191a2dfa77bc46b09f53a2e11482331c451c160fc858a86cb1c14835436386c60d92239c6710cd6361c23989249cfb39f426784c3181539f660084c9184d33861e18f9c988f1144283864098471a242db4b0f8cca36bc0a88b0e919b002446645f5847217d2609c679189917d620d85f4961f199442e8f8b09fd266e2e085c30b9e174479c8a9c90d311442278bda8c833f4c40c453f8cf619f45b643e3a01e1b0a12ac35d1d15078e0f183e304aa14fc3208c532446317c17082f7104a04cc4bb921d188d190628c845d02a239f427f453f87c6488c0f1825518be30cc6098cd318a50956170921305c214fc12a921d03c60f8c4348f4884ab095490e853e84ab14fc12a81e307c621a45878609123619044cd8f62961f2c446698b20933719dc3348f5f099a2c3a434c6ad02a2118c4cd8f0306a61a340f0453f923614fa320cf331a6a0d746698b108a7f09540f183e3184614fc32086b51dfa14145f28ef718791906611853f04aa078c1f182f7104a04cc79486410c122c6c6be8b208c8321a461e864116cd308e12a81e307c6308c67086b50a162f4c7598b5e999f14946674ce187c6078c12a8fbd0c122c446698ce116413ef61f181e304aa308c3348ce11ec619dc9078f5f103e40b469a4c23899a131c6114f6396be334c5b74f3397a6334c5f248698cd221a2794cd3512ee2f741ae8b1a84ab078c91183e305c20bdc41281511e2631540998b2b0c1209541ae86411e0b246c5bb46418a4619f49148843263e1e0432091a483c70b840f14ef7898e3aca73ec519090610dc0c14dd58d12199c1f2c56507c914fe22e81511baa14fa722c151069d38c62968cce9c3719dc5894df9879a120a6eac825069e3c144cd830f05e536b632784e89b13181c0f59012962715543038b129aff37e42bd4b718a162a92592d36f1b5a21124dac4c7099a2c324cdc1510ca614cc690453f88ba3cca0f1c9b503c614fc909899a936b0bd419889b505ee20940998b2512ee148c28281e70a32246c90e8b7114b217448434b718ce22dc455a8be116d6315e1ae8fbc9883181c8024b718c16155462b8dd4964b26d417b882502a2079c335891b243a36245928be916e23104305835d1d6635fa6ead1ab0ba22a224bbc4c712ed362690e8d890cea19dc5b24d898aaa181c8d58ef70ba22a624dac2f5066226d4291922305ee36245fb8b2f15960d74160901512362dea6c4c50524464074412813303ce19ac2aa8d890af637543f187cb1c8936262918505203a1464335921d1c36362462b85d31799315e335835d18ae200c3e987e709d21c9c2268ed2936b0bdc412815103ce488c7188c5b164e2fac80e8abf058248e43f389b51ec539169d5921d17c60d7458f4e3197d60d745934e1b94c6174c5854d899526386c55b49b5957e174c60a499b899a33846698d89164a2fa4305835d136a17444cd4d89899a19c430390250c0e338466985d114b6266e28584cd19c2334c3348e31151514fe9098ce12022078c33886690a7e30bc5eb8b151e56148c1ae931e8a7f338480881e3123615543388e451e5239f44cd853f210d266e33886691b1207ac4cd8a869e5319c42e88a871cfa0d74587850515492c3e33886691e522c3a722c6711fb62c3c29190311c8a47dc34950338fbe151a818c6eb15a53f6e35a85051d0e3acc5e84e458ba23912587c669161d39163348aa5150e29ac2828d7e96271744722430986e60ad415885b883c70b840f14255a4262fc20f1cb1324460f8c0f1863717e1078e61a866d18be2cac304850b13520d7462b88050fa6210c7b28c5d206231542918fdb1f4a48a4184813316ee) (q (ReplayFast.packedGroup 6 0x3d9e133837c8f1314147b342b7856e2b9c28d8109030a1e2467bc51b017633dc67181091fa2061267bc4830cc233da7e8c3d9209607d485d812320713e368ea8539097533de67184830b1611848dc4ce387a2117c2414789835624b44668dab00120d744a4891b11e10d0e30f85fe8597192436242b7868636ac28d81091fa2078c15b8ec91bca17642ad83bd03fa32441e7924b19c6414c41f86bf18fa18bc3c48e6305e24afc05d8183059646e407481951dfa199c29c868922ba439434b823d217d338e0fe855b11ce2c5c585886d2372142c6758ce3163e20fc32dc68919ed0ade7e883431b56146c08482b7087e3e3464e865b0cbe162c67190e6856f3f440f183431b562b9c28d8109079e0f5c82890631922492c15b905389b6338c8298fa710d90ade41f86bf18fa18bc05d81830596065487582b6a0a7338c1729036a0a30f5c1e7851b0b06414404690489fa30d0c6d5851b0d5215747e8894ca08b15746f285d90c3e44242ff871b8e363bda7e8cfd10aba10c41ef90451ae2404a7e8c51b02120b8483b8fd120a63b246f2861f03ea235467d505385c23c1c084851b20ee1aa42ae8129079e2532783c08901160d4a4a6cc9d0b0904a61708fd10aba46e401b906304b204a42ff4789a1ba43e41358f068687146c86f906303fa2b9c666882b0f2e1e241a186630b0a02ec84d43438212146c4a690df20c62b9c666882b0f2e1e247c68ce3087e0f3c0f18ccd10561e5c3c488210f0602ec0c18185237204cc0d58efd01d2038448d91bf238a0db48af83431b0a414c2ea8b7d21fe2cfa1a1cccd10561e5c40f919b1052415c3968343247541468288c9ca1cf4b5441f50df8a36042486f8c9d25aa197c671883ea1bf146c17b865f1939235604688d4929b157428d8109216e161c2c2894d086244224a6cccd10421efc35486bf20ee25343178cfa929b15742c283bd0b0e02341d7842b129a46e285bc51b0d523272842c5390e8e42060d3834e99c7338c17a5077829a060a839c2391951415e579904d1329414e5488a8714ee21ac5335051a6ba06a2826c50b15e141163158cfaa04b142c2a7494d9142002404d894c9f93147446e4fa38c723e367c6855f8abe0f3c2c24f8d811a49c477e91b919b53d8606182d49dfb053c0c14ef78b72308c4c94e6b829e3bda4b2c46312c9398e6118f8c9b970a8c15485fe9abb1aa48db4cf184122f9a672c0570b0933762668fa2999f031416a4ae782122b9c0de8184992307541304ae7837a18dc28a86cd0212484c19882e502fa0e640cf91a091ab0ebc01b452f899a41da1d2c0e119c905e606b80fc82130424366851b0a5e1afa0a3cc9103510426043843b0212146424184850cc2116c22f8461097a162c2c291b90b8200246d58699199e252a094c62920a6324435f4109828e04a41708cd7021104a6170817711aa1ae2084c43b028e1ab40f1855d0b1607d466e8ae710f612f41708fd10e2a021c1d28dab0fa204a408481071a4200dc0bc86bf0c52072a1d2c43b028e078c2ae858b19ba17049be88210ece0e92646c4d121b11f463e89102874b079c0f1855d010e023c72686290bfe072c11c8c8d237205341d24cdd8b0a028c2ae81e295cf051c1708cd70b82051c356843b010e078c2ae858b15ce05340bc86bf0c5217fc11c8cf11b563372678c1e303ce021c047869910421d9c6468cdd839646e2646c8cd20ae24b4609c35d21012b9e0a382e10d720e9446ac199123634823e8d07311a91e264669057125a1bc61ae8f988cdf1b14914902489c71e0c68a84e3067d0c7633d8c128503042c816831d056208620a3d0fb0876051c14084bd10f61ebc231843b1d92021c8ea91070b0a195425b84b11f92041c8dc42818cde051c87d90df08763b243d78515010e023c0f38053050246e4436814f08d6337417a4281850224b2337c14721be10ec2ae858b085644221a1c52515c9051e87d90df08763b2404383430fa2014c28d81f521de161432d86bf0c7618bc8ea8435028e12f443d866f0f11051e87586630cc207d40298715010e323449691b9028e14e43c484db22be44048b0914f1cc6452c2c8804101a21bc48aa4147828e2b9c0bf4c8d8cc619840fa826100a6079c38a8087011e0a048dc8c8d02ee03840a385390f12439a646cc8d01d50a06466800920ae0b041404cdd9aba03aa646c17f032e0ada573c19701d5234e25e84b910f51f4621d87afa0c2162a3c4c6550cc233c43d7466f896e069429c44ed8cd2234a1a1d0fb21be10ec7648087011e1aa42ae858b0b0a079c02985c12212106c4b8851b03ea46dc31485ff04723c9412d8bab0186031443691b90a7219bc7c483431fa642dc5fa434385ea4df477e8821103e20a43b387830f02466c3c4835904fe1ac41a181331aba246c6e580eb089a24145a28f6124510d0e1ac90ff0686193c2768b4519ba26545ed478995e2323457a466f85ea170438a866f035605dc0918d5d0972246c43d878922ba453c8a58e63081241423c4d37d10561e5c3968ae71cd64864532472d86ae0dfa337c08f234605fc33381330cde442c3c48bb515da2e94541835d0ec20b043e8872d04f51e261ab904d195241143c490850fa62ab46868abea2174df4410878319522b9c48d835d26fa20ac3cb8f9914ca29f48158a7a95cf2b9c6468ae2a213) (ReplayFast.packedGroup 6 0xb445782191c52082419488fe9bef26a42e388be8ffb1ff405e808d011237dc73bc3ab0a2614e26fbc0891bee023473d8e770a4a267c4c584630a0126962e08983017e00b413786870c4e087c73f85931c5122ce45989a50ba62562681c44d0c963f2c82d48ab8a2e0f4c4558d0293ff143428589fea3eb00cc23491ef8e06456427c51e98a1a2832767cecf123d479e2e7917a850b0a141538353033e031a8f2c50b1461478e286850b14593b662868ed8a3b73e041278f949f0300dc0ab8f80a3b30f34213843ea3a3022c04683de83e715840f98d0287c70f8c39651cd86c2143440251cb850a4c1a8e3c2b50bfd11c668a84710af9471606b819301f946ce27a91cca363035c07f43fd87fa44428d7d3250e5d46b6376807091df154c4774f9d8c0e3e728d4c6771971469e47b8c34a34723dc5fe519f8c4618f2885c04b22153d2e33e835b1e9519fe2b185fe8b3319fc2cc5199a28e0a9431e49b1865226c21c0c357231e0df411c8380a31b0d5c8dd51878562494410b81dd05e545fe0f5896ea13f127c4c9503986b240e2840c24f06a50c4e1898216a0eb0b8c179506d83f241fa23fc51707a611fa806c42b0e1d3efe33b85cb201a3efc9be506b83424202806c20921353876835900d1c3941ae8358227044641d2835d06d045a427a820c6ab20810ebe291906a8353051c1d781a8a2f7380c2678ece9fc30b6419e43438ac60d0a75ed17b1fc23af28bec61f09511b9e04586e6a2f705bc75e5175a2361654850471188921c428b9c2af04c545c69b8918ea2df145c242516d9b26403c6c250cf8cda143c40250cd834a14f2861d0c3219a45cc2cb917ea18745b48618591219d45b62ca859322e93e6e2ca85971f353d1e8e98f3d80424702766cea71e7a059c7a34ebd9d9a059475e4fe182da3f82438c871018d45ae1138eeca2d308cc03c5167a53a050a8b2c22720a1458606d80fca2bf078412d438d833e0d2c1c64e779cf6139473b40f78e2603da0edc1db0b4608622cfc59f0ccd457601d8072a2b7154430151598342056275dc08301023aea50fc523143d455e9c6828503c90aae0ed82ab042d45561da8494802b003c00a8838a29b112c2a3430780ba017c183514b8b86166a8a4c42b0e05451e159821c9a270d8c63d8d13072d45162878f849357147c4d542758a1a09d2592c4c71649450e8078d92a2830ca44c142b78aca0fec2dd4281864e0b7c15b82809ebb3d74362513f8d56145468b513d86be0dfa423c7f5108d44ee21684f8a26f0c9491b513586b62012899c32507cd44c616986cd073544be02b88d485030c9c140512da41213a2839c4c320e63332895c4e51fe53cde33e8f37245144a612b824b03c504fe0ca813ea24f06540ac4099874e11040308085031e1c349de837b26264c9420f93a502760262892c199251d447601e80d902ca033c0a18c7100e5445e0c9848b02f144562238f3e901f018c407511381160aac063511188820e9c1f8510f81b206240a1510d831e03f21c7c38f0d7d442e1d0840508ea0f22884c55d0bfd10662888418a20f034403a51038ac632aa880c67b1e6e4dba87dc7a923ba03f287cc665069d43be807872c92db0b644b650e7a24a165c88d50e5883617f286fc0091295037606e80d708f125ee292852312f54376292894a85bb134416e923c9dab142c2668ed4a1b70b5c36d509b85b20c0a7d4c6070fca49ac6a18fa903ce08e414650838d9a0b4c31e50739042418e3df901e8c6318c4149417386be05ca77ec5151df93d8e0518f629f53181c7d44a2b8a1628aa48fc607123d15660d385589cd714547354cc38a22330a36ec05d0db93d160c48f449077020441d505780ba420a829c18b02f141463a686f300e200141074ec381023b0a73ac66b1ce9413e2a38d3b0d89412e3358804a08b04cc0bf4fa382220b9417a4f9f83ce160265cccb90d293a260d9850d0a9139e626684d1180139be043808d087d391e044808d09fd351640a8e6f1cf23a22675c50b19d5329e044808b017a02fc6538d44929b3de401b814d08ce2532646c5071c8d31c694e86ee863b19c418e48b78d1616ea19dcf79208904a66468f9e82130424094904b03f20a4c28d833b052231c47d188b6a09734b40945047999606640cf8180a08b14648c890db006d40b62b081f30b0d35c66b88262916f146c63e8185116e06a27c8c19523413dee291904e99ef06640be433b8d52157419d4ae7806e05347c0494d820e03aa469c1fd21751f0635c81991a410e963e08d0c856f074c81641298a360adc25e81291d9237942ec8057074a07d424080bb0cae3e448c843a582523b246f2855b0bb20adc25e851b021221ec344898d079e234c0c280bb1ef60e9477e91b8874b40dc0db818301d20e92469cde50a56411483b91b882530adc25e851b0252341467b8dab0012131c4a54129856e146c573810911a60adc28d8ae702123e2466e937d10561e5c8258f6d26fa20ac3cb88210f061aa42ae894d079e04a4297872d06de06ac30781810bfe04cc839412985c241dc78381289edb133445048d39f1241741ae891b030606147cf8133035619f46c287910f261e3c3c1877d23364d843378d930a3a183c7b688d312e233ec0f190469edb03e408a8f6ca097078c0c281ab0e5a14ba81cc23d04f93f4611c81330681)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4744457436b8a2e0f4c73741479e4e3c1c0f186630611008e0a38023005e474c196c4d51ed1051e0118147005e0c24137c56323a9051e0a3826f062f144c7dc426f936e02f44cf853912f21144291866d011a02241378887062e22cc494813b06b6408c2f58c46862f221c0458089201204ec18b426f8a36090c26589608487142c73783bd1f9d051e011802f23aa008c01785c10d06474c26b8146843f08ac1198f4e828f0cd435341358cb2198c2da4099810e022c1474023813204d410f8335004602f405f8871028e023401580890b82090436486a30d0a09bc2f381110a7a189c121822b21563eb48538ff3214a42bc2c88776848702f429e80bf06e6229c65688a284831a0c4c141478b820cb41894139845608cc1189066826b22fc0a3813506d604e44948f2703c504e604c88bf0456051c4db836b226e0ce402d80bf017a008c04680870116022443887850662429c7708ff3214a42247d680c9007611041d38243048204e21b5c8bf028e26dc04c822b00b602fc05e8023011a021c03e808b0112246c43888b312521e141b5908b1fea3b8c8598faf2162090c12080c90076063c06d844111c5084605f80bd042104d618b8887117e051c4db8099046208cc11580bf005a17041ad81350432085c1f085670c1e0fcc79388e70c1208f481c876526661fec2f9864d06790fce43080bf0116022416a88e7047a3bbc7ff43e1817e00b410b88bf028e26dc04c8233135219ac30383250dbe251a192c50d06b606cc5d84147811647444d485c7068626ca09ac887028e0c9409a8087011602247f88edd02da3d32192c08d010e02247748c751ff5051e04380891dce3fe40b68f54826b17ac04c8135010e022420781471dbe3ae464a813b1dc6267c1c2885d128e25e4287918c828f08f40648f96826b016c046808700fa022c04490a71dc23fcc8529089019200ec09a813708820e9c12082432525026605f808b005a051c8e88099064a08641aa821f136e26cc494886111ce08f431383e10b26164484643e1a1d216548494355811602246524325828e026419280bf07c244dc16a432586aa21848e8808b136222cc4db88bf1252239c11e8e350582251c1928e3686ab492c764409981320d541f0c861028d0d5605f82d5062722cc1394099813222cc05f80bd04e60daa04cc14723a20234043808b01124d5c18989b71efe1e144948e5f1be638e46d48e611c863774120823d0486033404c4317916624a2189c14723a202fc2e083130c4e1b2431e4313817e156c34185bb0db241fa10ace950aee3a820a3d357028d08464598370828f08440a382151366087e3438df6842b22cc10881470ffa17042ca82150b8e22fc3439140842b02fc05e802d13520cb41b882191c4908460a387fd06261654108821f135a22cc05f80bd06ea085210fc08d01161802108c9010cfa02fc016821f00c202f4046808700fa022c044860f0c4e178418480450cc611041f088ff06aa24f44918d9306ae0f8c6d48df31c72212c0b3818901960a740e38797277a08447cc8838862702fc016821f017a022c04483130c4e0c2433183e11c490c4e05f802d043e0234715808b062638cc2c8860113590c26046808b0c05085605f808b0bc2189c18482148627387c2f78e32861338e42f78e68842b02347304147817e02f40458089028e085432c868b07c1085618b8309042a03e40a387fd017e02f404580890b820c4c330866309760f848a0808d0112267c4c5848d092e124c7418dfb09be413a189c147017e00b42e085bb062617042dd8147134a260c18b8309133e148c72c4317828e02fc05e808d011602242e083170a02195c33086650b760f8478386df06e10c5e35580bd011a02247324215817a0854184853b011a02247be4309817a14e210ac147011a022c04485c1042a37bc71e8dd91c7e139418442158f6e17040a38309011a08542918e82861302fc05e808d0056022c044831706120f84088920b0cca14044cf4317811a0224345830d062e22dc33085011306267a10ac7fd074e11040a3858f017a00ac6338d9d083e1ed497c933507f20fcc243840702220bec18b82151c4d36761d384410b1e02f401580890b8236e40888d9d0ea21eb41f984071bea13947384db9874e11042c780bf017a022c0168089090e1a241fc87ab24de36741f086631ca1319e3fe81470b1e319c0a3858f0ffa02fc05e802f0056006c045808907b636e43d5926f1b3a0f8408886650cb23c026dcc3a70882163c05e802b07f2121c088830d0a4a39626cec2fb062e08546f684e51c5d319e1d38441017a00bc015801b083e1ed497c933507f20fcc243840b02220f6c17d831710ba085471684d9133d1ede3fe808d010e02246e98d9d1bce378c272844703220e9c20f87b7257633cc6dc41478ffa319c7148e77028d399628983aa828f163c04680891cc237cc0a38ddd0eee399273bc08b01120d443c24147811a00bc0a380bd011239da3bbc18f01b6124c87d87769c531a0c6fbc5c12281319e7278327017e02f401180890b82242445f88710b72183c47f89471b261ae4712884b125208a43cb93a091ff3dfc13946df803644cc79386de9167022c0448c668ffb22cc47f87fc934b02fc05e808b01120c2c1f048ff8b821a0c10148b3916637dc47f85c70b8a226a47fc9a5017e) (q (ReplayFast.packedGroup 6 0x3a44040800f1d2e017c0c380750591004e22584431d5a004c7524075801e3a5c14c8010807f3a7c0cf8e910102069c75481a31d1e0014755800f1d2e061c22384931f8e0042009c3b50715004631c8e9a800b0014067803e800b003c74b822b000a3a8c2078e9f002649e403c400580ea3a94042800f1d2e08ac64a8ea90022061c06080bd19160a8475682311d4e07049e7934d00e23a8474a8039000a1c041d691c30d1212742c785ab0cce20e47ab8f79053a3a6c6c78e988383003c74b805f030e1bb40e08d9884c70d5c8b84231801e3a5c1158c951d52105c03c86ed256e3a7c0d1819f1d1e3a442458d692219070614c86331d350406040810080eb0ed40078e97045632542e080c5191625c44c991e10b1e10c47508041082a01d4376929f21923a640e091eb1d6a118c0aa81e183c2098a0e0c5630bf216da008c00f1d2e08ac64a8ea908863a940088415115d00460e08ead015a325475484471d46004437680788383112c6524011a53e0ea495b80b9001e3a5c118858f2192083c74c81c100220e447478e9f0332069c7498ea9102e110c24389931d490e460c380c5033a06947488ea908863a941da85f904c649c419c87b284634adc74f81990346067c0d38e931d1e35a475488170886121c8aa8ea4845b034c0688e93023e366a009c1870346067c0d38e8f1ad20e44754400f801e24c463a400f80263a3c007803e8027233c009403f9d26066474f400f9b36003c01f89ad1d29003e00780cf191e31cc080ce9100df067c74f401398ea047c5d8812a801f004c0628217003e47040074013864e3a72007c0c5001e311c10e400f801e3a3c0d18e9e801f08c475585a31d5a16a475184491b36004c0078ca48027366c06282170556074c74a822d1d36327c6cd8e9d045a256474d400f9d46124c756858f030e0bec08087250f5a0fdc1fc806f001e004c36e829f121a3a7a118cd9b018a08c474a8e9d17621b62652cea9192b069c74f43f789260fda647c2fb18eb03144a782169207415c4818083001e3a641fc858f1e4926b6062891b0db10a8602d82a10b261f8641c84f38fc200148d6442f80d2008c0638d6d052a0ac41538e991d2e3a6c0e389ad041e03443a8878d085e17bc2798ea498cf068c088490d921a3a62623ce9d17630c2c74f47f79d420e843fb4bab856a0e2c01780c6935b008c2c98c8f1d59229e04181c70f5702544538f568c2b3ab4224844b1d463aa424f8ea70cfe127c7b489970c2a39e461084cb18751d361c286e08e87121c3d58ea3000626a42c786bb9e7a46f2001c0630e921d343a191dd01fa000c6b48e9f01124b540cf8d6d1d2a031c74c82a70d763a6a4d4cf35134b4b5474a47ab890e0a842cb87ab13333b6c44588af1d491eae3d487ab23ba49bc07e8011041d262e6328e9e901f4b5474a8221044a3a6c18cc6391d550c362d491d4822b018c063410b82160c6418681151d390c6608e8e9c8217042c6458e9f062a0c640268ea30892203c15a8eac809b01348e9430d82620c3474f4983a4ee01e24aec3b11ac1076e14a829705320a6c74c8e9703b63ab24acc3851d3d253e0e981dd05ed251e74c8e951d360a2c133822f14b9203e223880f1d5124f61588e9e92630c4474e47f78b223a8410a84071ab21fdc2eb4923853e2662486c2ab12030c2c74e48ff8106432a41bc187031a062c7548e8f094614ea000c213106e4a7c00091ac823f047c74e48e38442229e11388a71d29236675388cf824a3a7245fc409115d097e069818d04bd22e6031873b004622de3158eaa901f1104752808d101d22be2188ea090a313d48f5425f8b2608a414c88af010602040068e991d222144107834b055a09943a8825f0f1a178430e48af8532017c41c937724b207040e387d704ca3a6430e8d4f175617841a38f0289e701a42c982291ada3a640e390c910a24a7c13386ed1d2a10c475084f3114f4b546cd48a3856a3a7a44bc119023a366c2068ea69127046474e488b8b2e0e8422483f88d77071435d4887899a2f4a438c4cd15a5219e6ef8e0d10cd12ae75e88d8894f129c255924290cf154c8a5485d899a2a523fecc4d0ba22aca082c10501d51ede0aa86b88f0b339c82b877780260fc2111c77720fa42b41118e5a8eef1ddc11582251c2d1dde83482311c451d961a9819f06991b7e36f87651b4a08a46d14765845608cc76f46df9dfe45ac6da468b9d1640fa313c1a109e24a222f5c867200e383a2bbc5391f72031a10fcfe7043e373c1138f5a8acf039c0ac421f843e08a46df41399c3a15dc09c85671c3a15dc09c8e148aef38741178231044a38822b3c2291c25137e6e586210c79125e1af835713f90f8633d8fc486e30d741af89d6862f34dc04d4023892e179c1b883e106ba008c18b866911663f8c44982c10a0a46ea1f0c8b312190dc62f3802306e2225c2ea893086e3179c24b80230ace15dc8e883170cd20dc42ea82c10a0a25741ac86090d6e1db481c8e0112b10dc61ac83390ada02fc05e808d011602241f08609047a0dc4871900309be139498e44978ace125c01185d50ace218446745e79e4e22cc48d812e8aef008c2e585c91135159e01185670ba2173c44d4567804622bc2ea89528a7b0c9c1f3431780460c5c4a785d5114d125e430888a87e7464c902918e847708ec76643e19172) (ReplayFast.packedGroup 6 0x224c8e0802123a60c34002405183b608b42e088b71d5a224c747811f1d26003c754844b03163a8c8e08493003e014482b8ea111160e8474b83f90b1e043c4814191831a3a4a0c3cc47054900160028e96828315742c541019146031a06ac3ad071502e60918e9c80f346847484059831a366201fce931b3602b405b80b9007e019c03c8e971d363a7474f82670e9a0bec93d403f812a000c01f8058812b00bc04680231d4a3aac220838b1d4501e6451800300ce01a474b8ea31022110417d8e9f1d4a1d1c1ba8d691d220ce403c40599d363a7c7498d9b00b23a5c00188a3191614ec04a87471d4a110475185b1094e086204ac003114635a47488079067224041ba40599146000c4088e9d05f63a7c370837507120ce402c8d691d2201e605b853b0d3e121c26e8141102d016634f84f112d1009603c8ea3004a3a4402c844708823aa43a38ea480b3088402c81871d2e01e475188a31d5a165c74f82a7055a3a6c74c88e321921d443d6899880b302547548059045a0a2c74d405980b23a3c24380951d5203540c587a31d2503560c38e9700f23a8c74f8221054e0ab415a8e9b1d323ab404181c70b2e1eaa04ac095030e3a5a04ac09503223a6a04ac0591d1e064c03c8ea30926040406a822d03863ab467380310106021474c8ea5012a17e48b941c3845a0164747819300f23a8c249810101cb165c4718014812b0094748834b1d3d005638f801507f100960158095004a070a04ac0e5030e3a5c02c8e8f031e020403c8ea30202165c224822103223a6c04a8d9b07fe3a7a0c3c03102073a7c1588901042d01e61c88d9b030e163c08182fb00b23a3c0808033004a00ac64583f71d2e3a7c74e82770152064c0c5818f1d523a4c748838701ce03a46a887711d323a6c0e38227041e4a7c376807923a620d424f82b31d5509de08183f71d2e3a7474f83911b360c440c3858f05f6040400183ff054209dc74d42a180b23a3c1c88d9b030e163c08080d5006608b4113905123ba0a821ffc2a7055a3a6c74c822d044e23fa1fbc10305f600c449e8216872300748e043119d3e061c01980250056000c0638d6d056a18548e942a181fa121c8e9428b804a00ac4c5418780664752081c01d020647046cd410383223a6c01991d308ce121c8ea80591d1e0354145849f1d52064c08191dd045a163c02c8e8f0202322c8b28e97030e16c40738ead1d22112c761428b83223a6c116803323aa163c8e981011d4e0a2c8ee86f322ca3a5c2d48eab082e45a2145c0591d1e035424380fe832301bc110410f85f6086a02cc22100b203964518eac80b3088402c806f1d35016607280e3006600c464580591d2e06447518187092a043c10d419180b23a5c11688931b36112401880e301ca0a2c74e80e11d220644040810100620c4410d858f112e1dd2145cc8b04663aac74e83110436169c2cf405991c608b40c8822101c23a44040810100660a2c754844b00b2366c04a8ea30542163c8ea42a1845a23fc74c82ad1d3d02561168597012a269202cc19100be0384748808102024ddc93782a11d4613cc02c42b3882e3a9a150c033020e474a145c033051611243a58ea28517017c116819104420384748808101ca038c080803326ee49bc74f82ad1d32071c44980591b360a2c75141918442038474880e501c604040198025005602a405b819103123aa47498e9f0e76047c3b882b11d5a366c74d8e97044e0a2c7518711081a10247538ea1094610c438190cc8517000c645842f095a3aac2ce849484cf08ac18c4231a4e2144c27d4221804a00ac0e1c003018d061e2d685b30ccd0406001802b052a0ffa03ac227220d01be1538e9e807f0aa4063400f91b2004c751806f1d56102c01f800f1d363aac7518ead24964b5474a822f0fed00fe03180031d56008c0638ea30f4e0aa474b8f9b0b7200fc54e406f80c601bc74d9357131501be92592d500263a8c03180031d420e8420280751d4a02340638e9d03b6047c74980d305723a5408c8e8f0316123408084491d5a0acc1578e971d320a2c110806e8203415c1f8407580263a8c750840503b6047c74980d3010a110474e81191d1e062c246878480df099c52a40139e7a47540098e970b523aac01180630006492c96a91130f4e162410a89468027474c25680051d5a003e45c8e9e800b047c7498e8f0316203c3a14003801e3a5c0028d9b00263aac001803f844a2692001c0031d3600146cd800f1d2e01bc01f89a90c663ab201fc0131d5600146cd800f1d2e3cf401f406f800a366c46c875100263aac0028d9b001e3a5c92591c100de008401f406f800a366c96a87f900263aac75082150822175a01fc58f0b2a46f47514003801e3a5c14c80131d5608a40028d9b030e492c8e092d51d4208540108e950386163454d840708223a8c75391d3023646f42438e8f0b1e000c1074013800a366c08f8e93001e3a5c31c8e9b0532034c64a8ea90026040401f4013888e004c751403f800a366c0078e9700be061c16491dd11263a3c652803f00de35a201fc0051b36061c07e848b11b100160078e9700be061c0028eab1d3e06640d1819f034e3a4c7478e911ad23aa40678081007e3a8c009807523ba205c24386390e023a6c7508299044e0706020925680eb00147558e9f034e3aa40cf81991d26033c01f8ea30026))) (q (ReplayFast.packedGroup 6 0x20f60c4911c9073142c72948378cf6384241ac51123b1205e21391f49023182481c480f8a1a318a3fcc44120a91fde3669040845b1a2411647e1850e48aa3edc5171bf11f46064915c8f670a9c89242b78d120ada3d7c48922291eae0b2910e8f4f019c889401b805e006a3c3c51119791e1603f8eba8eeb067493044738c0e11ca0f7c66d03dd19be91d866e83db142c0f647518d6a3aca3a6c517161d006e00d8ca68e970d5c19f47498d5625923a1c5071f491c7e2e78ac08e230eb41db84828e131494602470599e6371441946e7831e458218fc657063d1b86292904e8dbb14942d646bb9a763a2234fc5d30d020fa42a982090b3505a69d581691355194616c91008c8b142c4ca45ad836616b230ac67b2742403c36245d78cd224922ccc5530b3116d61b088028b674e2c39645b18b9a082486345ada452403c89e45ab8d561174758826883b71b340ed45a98c0e182c57d45a78aae23022d1c66b0cda2ff22cfc083269516362ad8ec68b1309640f245658bba161a279c5031a2d13c61558c7b06a60ac40cf837285bf0b7c3e844e7a44a0c0a25cc2d91a2912de2318cf4894f1934181449d897e2c62222c5510c8a34c42ff442f812a19848a4442385d63334668882b0a821e5c396432f865e0ffe26b8f3a87ef131c80243f5841a180a1f8c60719c10f662ae809502821f240298dd0873f168c8a34391a476210c3c187811b5a0cfa1c4c38913aa0d5c4e9438986ba0d644fd4007888a001a1c3c031006a336c1ed40ad8f4a1bbc1f880ad00e50cde05e81be863317cc3c3833c8623331c382419183f206443d7430f88d611a48dc430d8a92326c27342b38a0a148c3ed84e88553180c21b829084b700d412d8261055e072a0b3c4cd190d011e02380cb02ce35d40a142a1806200740ff429986b63e12145c253052109de0fe8d2684cf187c881425f8c42031a124c4bd1ed108b62b283fb0b6908860fb8d2684330d7c1ab8a02842b023430942138a4a30fa0edc2d3072d0016033800483870a7447f41c189aa34120c8c3d107b241220c3c60f221104f60998d7c823f034c92c411988363d8a08ac23d05b20d6419e410fa1fe04cc67f8cd08217196432b905b02070bdc1de8f9e82030d7473a40e584a6180a05cc30f07120dca04ac42b0c0501e60fb82f680eb14348f24051806e46441e6905a8083142c7c7403f8d7a029421f4025856a1c2200ad38d0a3633249c8401181a60042009c6bd0309003e0cf8cf6800f0e8c6bb400583a62572001c4c7099a2f3a000c00500023a8c0348003116e008c080400580023a8c0028d9b00a2004c74b8227045a00542c791c31d420104003883d0f69001e0008ea3002a163c8ea839f001e3a94756800300d23a7c6b68e990bde001c2104015801e3a9475680011d46000c03480151d3e35b474c85ef00263a5c0e3800700a20a640028d9b044e009486487492626346412483390846137409e8078802b003c7528085002a01440098e97053208b40078ea5010a00146cd805b000e000475182270b1e470c0e08ea0802b001c02880131d2e0a640028d9b044e08b402d87e0801f3a7c0008ea3076a001c03480051b3601440098e97044e08b40018d6d1d32474c4b8858f086243244538ea1253e0104376807508263a9c252909f1d1e064c754400780023a8c003800f1d5a11144b88ea4801f000c0008ea300d2001c75684451d4a3a7c6b686151325001e0038ea91d3e00047518069012a1cea003ce9f00023a8c03480030896110c7568c971d4900060128003000202dc0078015090e042c088400180263a5c01f8051053200146cd8227045a00940018651081a3a9c000800705f602e474781110946045c0c88ea8817300040028d9b00a2004c74b8227053200fc1168651081a3a9c0c580b91d25001e0098e97007e00146cd8051044e0a64109929f0dda1d443d68001045a19442068ea700e2001c41b83f91d26121c08b8e8f03261e8c754400180263a5c01f8051053200146cd8227045a0094001800f002a121c08882fb000100fe2cb8102802b003c0328015088200fc752401580a2004c74b8299000a366c113822d002a0394081c595116e3ab201fc0051b36000c95a88bf00a2004c74b8299000a366c113822d0e223ab445b82af0b2a3a648648751253e1eb437683f5000e01d2007c3dd00a2004c74b8299000a366c113822d00063a3c74e81030b1e043c75688b70b82008c00784471d5200fc74f873b0a76048c25b898c821f01440098e971d1e0a6411680030892039424384930a763aa2081c05100263a5c14c80051b36089c116805b02063ab42cb844909de1f82081c05100263a5c0028d9b044e08b400188b70b2a103c0818e9913064322081c9550dcd014674d8051063101be1518fee80a301bc2c7805100de008c00185930b2a3ab475182a9103501be0028d9b00de019c74b822b116201bc03480670b820cda037c023000601bc0634051830e3a5a007c40f0ca100160078ead000a3aac011806300060402007c0051d56003c2c785910d763a8a008c29b25f9003e0028eab00223a8c9258ea1080e233c75392d5042a003c75484891d3a046425c8c090b12301a008c0111d2e004e4a781028023004c7548e9f089600147558023023e3a4c001825f1d360a9c08a4005802201442e088b71d5a) (q (ReplayFast.packedGroup 6 0x4fe004813e9a2700246894d83801242ea573c00915cd2536004894c9aef00246c1433b80120cea46ac00911a9234e00488d285bf002416f436380120d8a436c00910d935d600490488e9b00243a64d6d80123de266dc00919b51c2e004870a8c2700243094d69801235b23b8c0090ee132ee0048cba8e77002439d4c65801231923b9c0090ee5358600491fc9a8300248dc40c78012031a01bc009006d34be00491909a1f00248cb4ced80ca32aa416c675098620b2584c37114160d845774575858220422b8c35706b6282a2b7c1e712dd07be33a844f05b22c242b8856f0aea07ba584c675089e321c34988210f7e12e42b9901e931b113427c497b99b2191c7c249739cea2b824afc52f1731256e20d917c92ab028c7b1818308363cba487c60b0c0e2c22478c2390bfd1db63b6896e914712e42b9809a8523028c148476d8eda1fb2450c5d10b862a7237ac35906ae2bba314c0090aba10ac301906504b21534642920d07ae18a4660454d801245240aa8cf50856144c2bb825f04ae18021dfc009229233d4215834b0e761802195c2531dae0392083c2ef020e318a18fc0531a4d0c6e22e8151229108360f38d26830f172c4b940698012321489d803680cf199c032c009041900a6110802880c708e40c3402980121bd4676824f1909006600480a31a9e0b3c28d8d4d027e060a004c0190012482c18d897b0a2600a2004cdab0a9a006403280630012121c26d83310259002686f854d003201a4033806500123db41df88f106560c7c4518d0e877f0064198867711420efc0d58ed50a3a243c17a454d92aa437c26a854c92ab121c263800921ba33424a8cd41103d01be03782f692970bdc332905a925b0bdc3328480805300a43668018805300a435f490f80d2019472b438f871e4282103c2d9040e0c0a466c44f03dd22662888d2e8dcb1e5c37846a38bd605bc36f40c382664412037c6650905009e1ae8f67231d006635183270d46002400c833512bd006600488f1125a1a4433b80191ec235a400c8f61001222644788677004e1a5441088270fca1d54060895101860ae4004889903ce01bc8c2896f12aa0d0c4ad40c3801223c433b892d113200647b080270d2a20ac3cb88210f06243a060c1f921c2161a013c5d10b96254483689548033002444c88f1125a030c060806900ce01940318019004e3584466835d058235d409c81ff0dca172c4aa906f0b720dcc4a5860f1606263462b46e58cee1b944964d758012226449688cd05820d7433b85c10dc93586004889911e219dc49686911ac235a62e08695104220ac3f287830f2e35a4487c3811a4e243a6b4c5c1001224b40f381f912a2177c4b7895b04ce0d0c847890e9ac3002406180c100ce018c09c81f912a217441b98e669ab319dc6334d518572353e05182929a8f13344b140a9815201ca69dc82b0f2e22e22b8c57119b134de1708e448e831d0482d46a392361a8a391c50f20e51a8e39180090d4636ac4788677097a483c40f919b1a6e13549b7894a9a6f0efc0d588a10d4636ac00488f10cee12f49078d3190521f7c81246a39f26030c06086a306e637f42ed800900ce25546a388988d47030c060837300d2019c00486c922461a8c341917512a934763038fea99c341943308cf4999f09641a947b388ba2aea2f3c7b30bce484c1728665199e348c19885170906015c01b8ce307d517162e28ce118ba174c60f4ce18b9a171c60d45c595422b142e28ac8996f14946d947b38bce484c1728665199e348c0fb8ce08b774b543d98126826b198c32c865f0cca16ec65b81348e47018c3914d0580ae0faa67bc5fd0c060abc8af4893855a224a670c7db006d333e1719212998f0f4c28b8dba997b171c8c24cad8a3212120e9c56103a6161a653d2d505f132962f790f68edb1db44084c9f8a46315264dcfbd2451325e335866d186932568c88482930326043d24c8f88ae2f421fbc67507ed322e3558667190b11ac234803698e30d7c63c4247838e0a7412349a98f5631c44d44c758ad609442ff4c7384a60a3a633c6692705318e0ab846b01d5159e8e78c228693067c1a4856682c30584012839c988f3ecc67a4c05a32646746c94bb192e2180258cc05d00be3eda587c46309692b0632a85fe93f7013c1f5426b86da3de469040cd8086033413589fa85ff068c0cb82ff199d27ee06c816d190926b6908923706d926a601e80cf00e1269653a84cd14d526663fc8d1d222126561299108931b12242458fcc93174074595860918bd260e307906492cb19e429186c489cf139c1bf495984720d0237dc6fb1e71253e3358f9c928f1e0c3c0833f0c9e469249ec6730b961a52498ca230b962702492c52319a10e462918390921b1e0c3be888b0605240e3ea87d30f1621241654901849a1802471c6070bad236647188d891ff08e41a148e38ba217545e348d99df22a32467c50f027611448969360872304ec28483909183143439b42cb85961d2a433c67310cd22fe2868a08812f032c04b48b9836644f245bc1b30e5909d60d982749163142c8f448af8bca091a453c1b307c516ce2d98ccc8d771aec91448a38a3a334244bc51d1bd112ce2fd866687df118c46e83ef0965224e32c865f0cca0782445d361067a1b9c93e90c881c7038c633449988ae14b424c45a78cf2169a322c4c10c89) (ReplayFast.packedGroup 6 0x3c5c291845110863d743c085530aaa343460f895b1841052e09b8b9916b6306c5e6814b144e06cc1ab866b118216b445a86070a4a148c0998c21181a30542319148829704dc5e68b9906ae306c3358b5b038e300c28c814b0c1636a4585414b8a322f345cc835716b6052c6db8de9035615040bf8df52451071e1ab866b12c2142c0a586070c163084585851b1a4a028c0e38c151dfa18bc31d8c750396353c100c1f7006d071e81585230266365475b414b86ae19f46f78e0710324c7c60a8c0d2666147449541378296179c14e8005026e22bc4af91a310f6143416c84bd0cee19a4266839117f6071c3bd882110860c14181937d1bbe48a436180f90402170414c8bfe87230d6c1c842998a3a373a0e3c35b0f0644d49b08fe10c0e04cc11c8dd8826f0a7433b814b000a3334410881f0f06466c3bc83e307de0b64375835b16063d04181851d26c23f8407c813709aa14340e3844b032619dc3348299078e181c12389230eba154c96e84b9091e03f226ac78306b63f8411c93610c1e2ff46e390cf26de17946038c1908c60d0c5608bb109750fbe002814b053a0f8c66688290fbe20843c087bf0d9a2e3480c8b910e8631bc0b28d4887c71b343759019143d0f0622888a2853b052c2f386cd025240641e0414b800a125c14e814b0ace0fbc1f1832d23150f8e29783e303660b6433b837f0fba3adc79884e70f22170c2e8848b09a90f8e16c867707c62c942a190870d8a3cdc2e185d110862434422452f944206cc29743ef8ace12f45be89fd0b5a2c94291851d171e2e4428883ef079a330a2b3c497199a33442b78821103e20ac3c18de70f2e4d8450f813b116e2f121f1c2d9097a19dc3ee8eb707c63cc427385c10b86147430780f9091608045118567143914be45a8de91b8d052e59989eb167e052c211c4bd1ed2462214ec005092e0a74211852f10f63e248d184870b3e06cc457c4cd1435222e99a90c88b3f0b6433b837f0fba3cc427387910b86174426ac7831115108e86c829d800a125c2118677241e208440f882b0f061de43cb8b030ade0b649b08fe11e820c1c181818f038e0a7426a859f116e20ea2cfc677241e20843348a0b11622f0414c8e7503de22bc9bd86e68adf125c5be896313f91356666882b0f2e3344581844b10422ff45108bc7219e25241be85e504da06c42cf4423966627ac59f814b836616ca002c0050bce052a1e0c67116a636ec2918faa829700140a584bd037a0cc4691872913f604c20a5c0050782052c16c8f4101f206f41988d230e5227ec093414b800a0f04666881f233619dc3668b93037a108c6688b251e2e14745c78b910a2a23740a58d4b1969108e366913115c229e45898d5d172d0f061e08004878f0d6473a43c1a1b21b3466885231bee2d4a002c42307820f1c26a8005164a48745e140058ade001447b47098a461c22002c4bd195a486c22f84610cca198432e8657243a14647f6892d000a266c84385430fb923de16c8519232616cc41081ab0f0641143a5456f964a3b9226ac3c707820d5c37a8b251b5a13545e143c787822c9490e8b8e8783108c33b81630ade23dc1e083c71f121bac9078b250a3a148c4108bc3178a1e0c495c51512da23721e3c163078e2c9441d8bf91256421c2e88a94925714742a18523116a2fec099851511b90f1e0b184cd10750f0616c86770d661ad46e58357125e24ac7c486eb241e3d04592851d0a4614a4410881f17862f143c187bf0ef2145446e80dd060604cc1a281c701fa2a1438e85d11a660f041e348f797fa36ac5e388f710770b648c986eb107630122b7c42317262e344af919319a2142c59288210a3a148c5c787e51722118c2b786f512e515be53c85d119ea00642b78b969bf3028c0be4df78d5646da211cb551666108c592921d16a1108e59f835721b233444928423164a14745a9860716a23d7c2158b589beb04cc6f9c8430f064d826f3d19b266648a428e8de726c137be29190209bd33adc45a851d1bcf04cc20c4db7982a48742828db69bc7148c75b4ddd85563bda6d6c0a31b5937662178c0083870b643388c0523262524410881f10561bac0c687830ef21e5c2258fe106064e8406981c290772524410882b08963d043c1879726c23f841be829f01a620ea6eac60f0a3a33826e9c1bd1a99374630788f092ab0ef428d89549b8f371c6074dcf8c1e159a6e5cb8d06ae2f026dbcc151b6e303264acc951435189631280c69b7f172c60b4dbb8a0a2d4a6dccd2f090136d628689ea8ae303ac6d780368907120c037846108be07dc0f88036892f125c2b88b7c9b670be417a81f70cca1f6c6c14dad8a3224ec2408461206d014628c80a30306053405d82211a4e07c40284dab97260d5c5e34da99a9a028c0d58183026622d237ac6f516fa0d7457042f185e2341265ec15b0542349a64aca27098628723abc1eb0da60b043f68757197900260048c94991700246454c85801232120b0c00902c1179e00485e684d7002413543f580120fd20c8c00903210c3e004830e862300241884215801208521c3c009070d0f9600483e49b4b00246ea425f8012097a5d5c0091755368e00492b492bb00244ae4d9d801244ba012c009004901460048050850b00241424d9b8012476a174c00905d136660048f808aef00242bb4cf9801233e26c7c0091f29)))) (q (q (ReplayFast.packedGroup 6 0x1a44084811f0d6a2c242ea82171345047e48d8025005206a43388ec9077a1a44084819f241e175441083ef023e1efc80f8b010c12302a0d4cde503ea3b2402b80230ab61a2465684c306da06a4333846712b9067e01180251bca07d476483bd0a16067c17082b709871ab46f28ec900ae156c344883a833f00942858ec9077a067c15bc67119aa25ec80f8a590c122ad20cfc0251bca07d476480570046156c48d8689195a067c645903b19a1085e1b0835f14a500a60128de51d92008c48d86690d9a1b6410b8029169e492c15b833106c62fea15bcaff18022e3464886e2842f2b8401240298d9a00946f28ec90046246c2e0802910ba07d410b85b90c4631dc1b18c7a80531b6436680251bca3b243488109123619a42e081f5042e00a426182b7192a39f42dc8b5116022e3c287860f0c123d2a15bc5c1123600946f286cd03ea085c764805700460adc1988d828053170448d80251bca1b340fa82171d9200a42cf85b98e0216e2014c5c1123600946f286cd03ea085c764924b00ae156c011868900520adc6568c8b1a8249c423386670eb235ec11487ba8db300942e0906d004a1d6c2f185030db217546f28ec90d22042448d8669138621745558a5706c22a8c3048805099233a23adc6d90baa00946f28ec9123632443668669249629ac5558a5714f61b8e11e82d90eb6324c78a46d98baa133c01480251d921a4492586cd09b620fc80542178646467c10b4029804a379476480570046156c48d85c10d1200a481682d32106188c21d86d9051e0adc6b886e319f100a60128de51d92246c014885d8d5a1a2402b855b004607d4656883b876233e2014c0250d9a3b241de891b0052067e01180250d1237947648057077a1a44084855b123607d46568c8b1456067c416ca81139a0a7455e419f8cee067c30b8f850c1226e414e8a5a8c2f0d6c1ac89b8833f29444de8a7d0c120d84646402994e6293c532860906b2323480c8a6c804b009447b80250052067c5928c06833f009401485d5164a2ac2014c029123619c4348819f0c2e04dc5fe8b051832182441681e3144120b61b091448dbf0d5c1ae8ae88c2f17540cf80250ce22a9c558920f0c8a20a22dbca5d1586045446e45b5847a0fca116ca051076284a0cfc91b004a1a442e785d1121e04dc0f186710cd2295454a89611382143c41685b4823f0fbc7c2402590ba067c48d869100461704014811f026e2d540128bc7199a301440f8cd10c1e466c28e822d0c2e0d7c2db8a208c2f13544a4411f8baa067c01482650b1e008c2e08025073622a44568ac311b2228c6028cd10c1e185c116811f06be27242dbc2211a4e07c44a6411fa32620ac3cb8c05089625241be818d023d00a648d86910046173c2e88137004a236454a8a69153e464c3038cd11042207c247851d233627040148f1715310e6e48d8a6f0baa2d52012c0230b82420c01282d30d9a188c50f839b0376031a0cfccc310ba1704348891b19d649441508689004629fc09b82e106c6209446c819f25aa33345818373104220ac30782a70f2e16dc1f2805303c61b7a53fc0230baa173c65a8aa715862974304886b14fe0d8c3a888d899d7246c6918d2706d9330e661858f123633ac46c88a318f60aac20e87e118ee013c15181e310ba3334681882110561e5c36fc5c11a66174436f821f160a28840b78d849a672a6c54a89c1121e123a681c5d50b9e32d45618a5d0c121d463a88d809147246c34888a299d7008c1988bfa9987163c48d86911a46236469388a3826e175445188dd196a070e1ab81c297f71b345fd8396996b246c53485cf14dd32b601185c1026a0fec4364bfb873206ec6b04bf980a606125d8cd77030916161e98584972f321427c4b918c123e121b4c4cd06d12c4e60e8609160d2b862e0906c95832bd41b08a1094c306cc4e04a1f8d9a0e149208b02938b179c26d49a3a0e6271223fc3d3134611fa50ec6cd2015286e50d85d513851ca66758ab2804b1ca401185c1210600940ed4a018a4a3a224fec5c1198d27ee1ae835f13bd266e57b8359170925ce0998e80915f182c4014389871222bc1ad836115bd228601a802103fd1c7e38f88a10e3e36fc54d49619602302c54b8d89180d237646e8a7892bf1b3401185c11ac2467c063495b8c0e2982496c35f14010da62638aa286cf0d9c1b480c69257015c693490d8a76068427f48f7914623dc2e88c0709862ff247bca9709862a5246ec5cf14fd22be1af838890bb1a4445191a30ba22172451c5d50b9e133c55347f78d7a18f213ac35f04e91d760d380c68dd70b049d045c38a1e141c51d459f8c1e2c0a2b7cb2517b9159e4608bc68a5f1ab41af89eb1b2648a49b7860f0a3a287c50e841908ba055c6768da5144a3d9451144d5a6de3c5c0d98c07181e194c510448f86be433a232c4651b490fbe285850d14350f8e5118361160d0e461de81e71295071e17082211a020534676414b82a20b8469b8029034e3482053c13716b62e640a580a7144e071c14e87f718290a761ad8f170a4604ec4a38842838f04dc60d8b5b1732052c60182d9038e305414cc6cd2031029e0a5813718362d6c5cc86cd0532300c05390411829029e14c8c030a32349461085550c0e0b64335867d1e2e148c4218f5d0fca029c681865f27110a6616c81c71bee30520e3c66b0cfa) (q (ReplayFast.packedGroup 6 0x1d64681c7db006d324e35985551b0e35fc1de81e70a2e01ba5c0c6070add219e1048866941b282c5078a0d05fa28523a0c55f1a82224a001c0030b6f1a440844003804a19dc2db800317021d045e981671c32318e0518c628e830094349882124d6181c64a816703c62bc46758740970300940018693103e20843348c9303c6258457b8ab517020d645794c938d661a4c410926b1926028c6318bd28b6f462c2db80250ade19dc1c845b787a616da1c8cc410722361a67cc3d322dd33563788b1487a30f4466a4ceb8c12400253bccc31375234e0fa82f68e832a1c5298a7706b2059a1e8c7411fda0f4446945a78412169a674c55704120fa42cd4cdb844e43c266ac2f91a0a1d0215bc1e3056d33163038af70a8a25ca661c50d09d932d60198464995b3d9441d4c979262290a2d4c7830b5132563038c9285fb113c33b82fc992731042aa8ecf191f079c1de85f495cb3604276835715c9126e1af835d13b10bf62ab8d5307d2166c17e849a93cf0d7c1ab89e6991b0d7c1ae89d098ef2c6c44e8ba6937b2bcc50789118c124732188c9110622162c33180788e3f19944de410585de04120e3c8b3038d04de34881368b8b1c7c2e244998cf612621c3c02d070d224e2af8cda8b6f3fb42db48178a26205a1a3c669192d0c561a3889281c70c5407147db88be1f6a631c50b1b3d2ffe2858cc4900719ac4014bfd80b6495a5cec6ad19f105d62868174861b141418641678a16059a142c08705090e1e00f838697233dfc6cc4ac7958e41720f6c60703d906464308190862321841884b139efe366a588cf7f1b1d234e46982f88beb0a442fa8f62958f134482f492d925a0d841ac8a06925b2bac1ad89e28bdb17b44968ac695ff1ad48bd86471cd92bde57b8af106b22dfa57bc35d06ae2b8a570c9e906c22b3a55ac55515692b36598835b13d12b1e2f68b80957b4dbc51b4ab5889e436c68e4ab1954e2bec1ac8b88954f0d741ab8aea95472bc41b08a0c94ff29fc57d8361142d29fe1ae835f13c529f65328b8906b6285a532c35f06ae281a530ce3117d1297e6438d5923111b6e1de891e88df19a42aa8d8708de1b6a52cc6ab1f4e118c6d24a558a1a28ba50fc1e71da6160250dc6650fb626f24fec50d142527b62858b5e939714344e849bd9b5e21b24d1c5051739266e5f08a170e462f5a4bdcc8f179d25ce0128d5890b3143442c46178c2e26f41b08a5092bb2574502835f170925860f186de92bb0d5c1ad8a1292b714744b9494b8a1a28122dbc94b20b607f42db49318c223012487c1b306fd23de28689f282a70b840a948dd98f61d941b948d98d7231ec454c149114744a4063485d82aa217427e866520d521760aa84fe82a732ec1418764821b41ac69040eb85de119c086815301d506e61cb83990372358236fc6df133520fe2858bd28427148c10944c393f6130c5094217842e26fc1ae89b8907720ec4f0835d142920ee1af836115f11eee0ab8f028eb7055c7ef475985de318a1a4c34905e91d462858b608dc70bfc1cc81a709751b6636c835d06ae2b3236ccb3106b22b3a339c50b0a1a27b22a2c6b50a89173e1af835d164a276a2d4c5a915e116e62dc8ad70c0e2b6a2dcc6090c162dd22d4cb7f022a2f5a297c5a91c322fba08fc60b023d13567628f1887df3eec687416182c21fda0cfd01116221824619411f92b62972012c0250d22067c08f43e38d22078c0848004873706cc90c411f9236009426a839b023e27f41f186730b960fbc52a89310a5e33741b08b9087c70fbc5ab8b1307c62ffc33b84cd1f090e6e01284d507361a440cf44d58b82030438f439b8b921754012839b14be0d844e5439b873619dc01284d4873717242ea8025073514be0128a9f0b96307226ac5c90baa2b1c52f8e0913950e6e48d8a70833f042438f411f804a1c7a014cbf30c122be2012c91b0d2217040128029023e41b409b8051023e009448d80290d221704836813705c201e42e784d511b20e6c48d8691026e008c8c9819f103e466c29744d592361a442e0906d026e0b8403c80231a4e07c469784bd0b71067e1cd88d912361a4409b819f2326252466885d1103e14748cd84d48b9f1704836891b0d22485409b45b98a2e12022dbc1f51a5d159e2308d40823f00942e084a10052070c48d8691026e078c08f8b090cd223642b385d1118227022b3c56714410e6e48d8b550ba232d20e1c90f160a182460c419f950a29844a440298052170483680290b9e1754012858f0046047c0e181f703e234bc0cf84d1164a334435682e1156214742918da5157214446f041c39a4e047c2c7819f8b9e17541cd88d911ba13440e14029805200942e084a0820b054c08240298052067a15bcaf717de04545c2402983c613442e785d500520e6a0cfc11f09a2246c01285cf056e067c2cfc9df148a284c7628750833f173c0cf89fb09870d8457b42b78cd22b5c5ba8b4713e618244fd84d1036614346ed832d16cd06a62688962833f173c2ea8a5d07362b0c4e486090cee220208fc5e7004900a68c992050b6d009601285c120da00a401286911236047c0d4887a823f0094014811f0d22042448d81a9143619c4907881f1056466c3cb819f1612175410b419f833e17545e08f9915fd067e9b78aa2823f00a4012891b0d2206a443d891b004a00a40d48ec9077a) (ReplayFast.packedGroup 6 0x181c45c82e10b9d11f62d480250cee1a54410848f04420b8440f919b08fa173e2668cd32452325c51d851d0a26378452c447d8cee1a5423e88208b530cb433b80250d2a20ac3cb85a90c0e22e451645a98cee1a5441087e50b520d7c2868d588b530cb42e78a2c898719dc34a88210f06146c051921d06d20ec40c18133220a17a21f1c5e51b250ec6051851b0d5a1afc459801318fa236438588fa86d3181c1d842b7804a19dc001832d06d2130c15b88b107121a5463388210c121e0c56f82d90c122b7c1b785e506790ade15b84c306d2000c0128677065a0f8c45882e10d2a20843c085a918ce182469388250266221c289874315e9221e45986ad19a62bd4434c157193a1d022d4c6770d2a207c8cd806e87c72bc430483e289871a4408482b7856e0da4001832d0cee22c4297802507c6319c26191e716110f8e4588aa318cd0ade2d483690cee009434a88210f060adc8f383e28b53000c1b481e3065a00942d4891486d30da4391c1f903f70bdc0fd86631b1907ee0fc886105ee35d433181fa88c3143c3914369804a000c1b4832d116219dc01286690d2a208441387830fea118443488870d6624e45c2836f0bca3f8249cc2e10442334c5468be50a26041c52c85a717d9221e33b8695103e466c4108669100a2574170822119a63d945f28bed0a26041c52c48698cee1a54410866923ce0cb445886070b6a20122e7c20d12dd16d624b847d85c23472230c7e5065a2f4c303896f100a079c693862c86d348741b443b18d2a208493587e507610da66a681ab0cee00640fc8695104220a41b487df110e20fc2a743b18aaa361c647896e86d349ac3488f89192901be1c48cad0d5a22cc17086891d9237942ad83b100ae07d45ce4003800601bc25e8677004a1a54415879708c211f467c89b50de20da2230c461097a19dc34a881f233645bc768886888fb0644230c69110f50cde33b83119a761a52037c00300de16d423e850b066e009418886770d2a207c8cd88210cd2173c488846088fb0094001806f0b6a0cdc188867708fa319c3048939141a276a2e7d36f161911f62e78002862319dc34a882b0f2e209c3fa88210f7e1e0c0fc83811a5a27fc23e831103f237944988ba8862307e4188447d83f22e6c6f28b8d14f633a45d04337866e11f24a5c16b13b111f6012847d0d6a1ac48f1850b1986167e4e18e1b13b111f633b80250d2a207c8cd859f13f611f4633459f8cee1a5440f88210cd2181c0808d5906be126c55a89da866f00942cf83370cee1a54415879710421e0c8f189ff188217b60f38380866f19dc0128695103e466c2f6936f174e0cdc51944b98cee19a425c45ed8cee1a5440f88210cd2181c6ac862d156a17b22cfc677004a349c0f38c410b3e24e44b18a32927319dc49c48778cc60b94171858b079e0f5c01b45b58b6e21dc012800300de16d40f186770d2a20843c189bd004a000c03785b503c619dc34a881f1882079c17b82d708de331243bc025000601bc2da81e30cee1a54410878310ee319c30389bc90ef078c33b80250d2a207c41086690d662bdc4b08ab515c916d633b869510521f7c410926b1a9a32540d590430b6a17a40fc80188bd3318c5cf45b585c2347c66b8f49197e3532188c311203d12e61f985e90971167e33b8695103e466c1af89d488c34dbc514406f80de0e46455836b0a2e0f4c0fa81fd001108ee11d86091d8a2ba419bc1b3208508ee6ac8461129501be0128003072227f4037823b0cee1a5440f919b066e11f6304936f16350cde0128003072227f4037823b066d118633485b51182277a19bc0251986167a11dc51713fa1f6c037847d22de12041ea866508c20bdc0f880370112021c43b8337047511f64fe806f0cee11f434a4a0d836625fa23ec7db0a2e20ac3cb881f233620843c18a0d06fa0ae404c84830e3e36cc1ea847d023a00a42b88133220a4dbc5d34a0d8fb6145c41487df11664844170822109060474014847d0ae200dc0ab8951146636c4744406f8cee181c7678c411ab20ef40f3850300dd27f61af86770d2a207c8cd8c9313ab4dbc51943918cee000c012869510421e0c1c8805103c626f663b867712f7009449cc9510d2901467f687db0e3e0bd40288d4d024636b2465ce551cba17bc71b4869a6de134460347238a0e284217ec86912f500a60f88d748007462c0018677004a19a43498821104e207c41487f50f8e24e446588b113fa26f45068c670c1227545788aef0e460bf41de8ec9005128365518645161127f633b802523161a4c49c88270fea27f40fc8de517be169c54449fd927207e40018677004a462c34988211196207c3e388270fea379450689fd0e460c461de831093fb2f045ea8ce9150d232e50988cb03221e040128669137a27f452f4a139db2283e1e988989197064430488cb0acf0f4c45587db0ace03ea4fec191071222cc1708d27104a04cc9d58ac10a22055c6718d409273009433b918b12721a4c41087e513fa2f0c5ee8e03179d27f60018939116219dc8c585251f5524e633b800302d3462c01289fd02d214bc6338c93098505a6012816923162f0c5ee8a0f0c0e324c4404169804a27f48c58169127127f676c8899077a361c4fe4939804a2e0452f41698d2620a43ef88210f02324c49c8a1312ba05a49088d2704422f940f8893b023a))) (q (ReplayFast.packedGroup 6 0x2a02087c90f13c5041e1708677004a1a54415879710421ccc69388250266041c4b9810b0366203c13c8382821719dc012869510561e5c37889cc820f00941f189e2820b28bc58a839b1555036e00280df0006009c50b80db17122a440828107053a2fa2083c0031282001406f8afb004a19dc2b38bd7099a1a4c41087831712144c187810e820b37947df8bf281b7250417080db17ae349c412810519a62fa2082c6ad0a2621a206dc8ab07a6145c13b81f50011009e2db80058cee041c012869510561e5c06f8003000a009c5228b2903664864561402794fe19dc012869510561e5c40f877910421e0c085811f020a3c7c26e81ef05b244148c7909b06fe0c147a2816b01b6278c0a180270de21cac705888a83df1434503411f804a0f8c26a410594fe19dc082410b94fe19dc012869510421f94085904b0a063c7c08f81678a16295208fc45d143e349a085c677004a1a54415879711721352002c677020e009434a882b0f2e20843c180df0006078c5538005176e2ca4882918f1b0a0df4099826d0356319c281817e800b037c0018107000a042c2858677004a1a54415879719aa2aaa085c00301be041c00281e3154e19dc0829011099a047a082c0250209001628d80bb03c619dc012869510421e0c3b387e50d221f6c002871f09a20bd417b81e70542047c358810b0b0216ac1de9037090a023c7e18133220a2bac4798a80823f078c5538677004a1a54415879710521f7c40f8779233620846ac8101023e238446f8310820f000c5f780df0a5e2bec33b8025020e2f5c28584cd0d2620841e38b8903c629fc0b341078006037c2978afb0cee0094334832d1e361a4c4108107239a285a083c677004a000c5f780df0a5e0cb478d869310421f944a087db0e3e078c08582f7156216ac52f850517d1041634a92b11005037e39180df04ca000c0828107056e08b45328677004a1a5440f877910421e0c3348a45145e281c266850b05b244148c7909b03de0c147a280db048e4dec07e42b7865a08b433b80250d2a207c8cd8abc820f041400180df020e08b433b80250d2a20ac3cb88290fbe207c3bc919b10fa21fc5228a2f139a133428582b70d660c466c9922906fa0a6c8a68529058e0b2438691dd0f1a1874799886704120b6c34e8300856f28bc1708221116619dc0128695103e466c69381e703e2382c8d58a490aa20adc6458cd3147d0ade3448abc820f0b8411088b30006009408280df0a2e0cb49088d270fb607c46978037090204742b8875902660cdc51b8977147d041600180df0cee00943348a1717de143415b81051712041c5eb84cd02ce07bc3498be11042207c3c1919b06222fa4289846326c204cc67f86c486231efc1e04107865a2c945f041058006037c5f782b7128219dc012822105c21a5441087bf020a2f5c0b383111a4e079c0f88cd317d23214083864f10722f2a083cbd7004a1a5441087e50d5a25043348371020e36945f9855308e10dc65eb80250d2a20843348be11336113c2b98d1486232f5c5f78c8107862f2a082c2e1044225041968d270fb62f840f880371a5e0414690815714c10ade50b850d128219dc01286b314fa0b8434a882110521f943df87df056e2f5c266831102e24092188cbd708f2192c106857a856f145c081c103090508b633b80250621037e0018677004a037c34a88210f06146c0518d4d030606ac0999105045a1acc8d4422d8e4601446a681ab10521f7c41087e5004a08b415b84cd204908b66a681ab0a36028c0c188290fbe08b46138371098e26aa15bd21d18660adc5d143719746054461742b7a43a25d43568d2705c208840f381f11a86253465a8c3681bf000c06f921d17ae19dc01284cd0d2608b60518bfe81bf000c5f080030cee00942638693014601445ff8bd680df255404d40038cee0adc012869510561e5c0018487045a346c037837108de0e2423e849b235219dc34a881f0ef2208426681670366037c4e9449b921e276223ec6770d2a20843c18609113a27fc6ac446f8b6e08b206fc783220a410c0c480de86e31c8c11640df8f0619dc16c910509720c1406f8451194501be1168677056e009434a881f2336000c348810906e211bc285806f004a19dc633860905c21a5441587971a4e07f441288b9099a0b84669893113ba2784289815714b111be34881091a3619dc012849b0a8a319c30489d907c706cc8d443719a5a08b211dc7151c4508b615b80030cee0094116837107c60e24196846f18ce181c0cf84cd047511be33b869510421e0c40f91e313fe0b64882889d08de252c8d443e380060adc11683710cee009434a881f233620843c1847d0c0e18241f18ae888fb000c15b822d06e219dc012847d098625840b344c38cee1a448f380a688fb000c90e82b7045a0dc457b89730a8a0ada1b8c02503c60cb41b886b3033e351c7624371865a11f41b889fb23c635621b8c67723ce0dc40b3447d893635648f1850d0b3d08b623e802500060adc26186770d2a20ac3cb88210f061f9419685a90b9e16d43598607235206cc11643e387c6463a116c4cd045916d633b869510421f943c1882b0f2e0cb42d48d5912ba479c2da45cf804a1a5441587970c5a319c3038a2d116e2e7a2d4d1e313fe17b44b7447d804a000c15b84c30cee1a544158797103e466c11085a908fa) (q (ReplayFast.packedGroup 6 0x17f2061c663008a21b2038c525189d01162148602802701c448d80131ba6030a009c0c30662011400981090bba0332009d213025e0a0c0618331008a0b840de82f9066e049c1ce801309461af4029817f10da41642138f5e825f484c69188a10506030c198886d00a61b346b0800f03710336342885481870cc43908045241644dc19886cd19920b4c1ce8397025e058411886cd20320b4c09782d106620e740668971072e0664664816117560d8c8ea81cb018e0ac46b485c10356140c2f3819f03860da4061861709da29d45568a8310d6298a0e1c1c30d3220a43ef854e833f04a41398369033e0e62139c92d1cf20a8a061c6090186296c4dc829d14a105863668160819b0114366833105a60e5c80c839d025e06640d582d1143a332428185e707f63b248c382f924220bd405383750cc621b431182ad03ee257c1398d6b019a04a41c1819f89a24302066c0cd06d2067c0e1c31316f5067e496867109da1a4c698819e819b0d1c30b80cd03860bfc3048647190e29d4556886b150504be4598099025d0e0e268831306d30da44474313925a0a8e34b82a285ff0d1c30b80cd0386182417f84d109d90bfe55681ed15890b4e16982830662358417f838285a30cc402286cd20320b441ce91bf07110b461898331008a0bd4332865905a10dc62c185de85a30b4416986cd06e235821ccca7914d2270414e8a9887130bd4332865916750e0e17c8bfb242216ea1b8c2ff0dc6184c25d422d9a8a2054876822c86d71aa42b18348843f1a8c10f43498cb6119401b40b581ae02d2071c03307b501161988ca7008a0d2436580e2869327140228337866206f409840e3837a038a022c5e700890bc630f917d1bba0d0a166c5610b150ade155839f22110a0e459812e84f309e42c98595227109e68528591215d06ee0a088d507bd011602280718662329a022c04503760cc4038827884e710cc8be41bb84f206ec3668d25226e488491182730cc6097c21985fc84f31b340714227883a076e2ff8601011a01920e1c617019a29741f88a5682d30a1c1a940458662329c02283310d9a0bd432c820300e2038e19880e30731059e3948aa8808b0cc4653804506621b3431c839d00e3136c0dd9237056d011619882f90bba0cc4366807102d2059c31c839d0356076c911892d0386176c2ee81db066201c431c86cd072e0fac010849500a63f5413c922105e2197c332922323da1b341988397069241ec91a8501008a033419b8227059903364168a72808b0dac02292350a020a0c066436b9ff23fdc2048dec8387302c2d181c31bb50da61b4822711950da68698ca521f908c6169870b1b820a3a038c5dd0bb60cc4366837703b60a8489b8279244648841f58c910cca0bc4010803900a6125431c839d072e06ec893923506ea08c414a82b50a0201c4384874e819b3d6484e8ffd1dd603348484071918e0cdc03882cd9b8637c471b80cd1b4d01c60688227059a4cfc0384337a1ea43cc2048e4083b70cc416981db2442197c18a8d17064710f4147431188020eea15bcfa302590a8e5268c3b177e233c62d428389ca342213cc32324a20e5a123c2831ed5038e17a80e3024d00ee01e803b000108b640a8e72841b198432b83ee83e71fbc3de41ef878637ac40641e18cd60fc20b5c6811c0d05a62f3920b02d2302c25f8c0082d32684441411f8cda204c3f483c30af2192c66c400991560dac1e9851719c63dbc029800903e60292087c5c31856142451640279a9e0a4415181e08007000c0138b4b021e27dc28681b3023e2d8426681b306be00944bf411f804a0cb42118b6b0cea32da087c003004e1a44087921d0ea22d640848027000648745b084cd169600945ba83c30d3220843f287bf020220e456d864b0032079c2be410f804e000c5b5867512f5036e372882a804f036c01380030d220e4408486728217142c56940db804e1ad4001802501b6042c21189ed08e6009c00184230ce6078c08f80250d222b4c59a89a503d60b043b6410b804a000c01380db021627b42858ad319d629aa085c02500061a64410802701b61ac435a810b11ee272c6758a7682171f6c3b387e51fda078c38f82f703ce25bc5a38a6f15ae15d459c40db81b6108c33989ed0ce20da206dc5030d32036c41080510fca23dc42c891f020b0ef424140db8d32208493587e50d6219cc4f685551afe323c48f40c38c12293a013c0030d22009c1c8812900060094013872301861a4434c84ed105618243cb8acf0212243c4e840278006009434880db0216009c2dc810509d9009e08580db0006009408788e3004d047e2668b40821f036c00180250d3213b441586070f2e2d1c087890f13e5043e5a3882b0f2e35340d5837e8217036c0018025065a462434c84ed1052181c2dc87df168e2d9c0288a0113e5036e00180250d22030c06d81290d3220843f2810b18c6041c087835f13e62bfc4f5410f85c234745a3410b96822d7c1ab896f041a2cd2061c0c301bd036e19686b300a2036a083c9e7159904160138cef134a07ac43840df991a2b8206dc003004a036c4f3835f1a4e27bc4f981e707ed036e7b981688187078c36c4027899a2d7a002c0c302fd000e0028003004e036c1c8816681b7037c001802714fe001406d8391020e19dc012869510561e5c0878105099a042c0d992192086) (ReplayFast.packedGroup 6 0x1a442b685c48003004c001856d05ba000401c852b0c3e158c8be82670686072c20d8239026e004c9be88210fca025c35986b509a2245c31685170e3e040a04bd37d103e466c4108783012e041c8c78210820f13442e7892513e1025e9be881f233620843c080130006025c2f68f171705025e5a289e9166204ec2754039812e19c434a800105ba207c8cd80130006054c01c81071e2e0862108c5cf1e2e280a04bc6910ce21a5440f919b0026000c00082dd0ada177c0a980390d86183c0e581df0ce21a5440f919b0d86025c2e785e8812f0db48ea821a8073207c3e388210f7e004c01c8097170e285414e8be682a70b8412982850d4a054c3108c73020310d43004097903e466c009896515163efc5c1403980262d1459f858109320cb45a0400185ba004c00182110c3e158c8be834305e2106c11c82ab042e00041ae835f26fa208c4ee40018026000c2b1858f0026000c2f0856d26fa208440f882910561e048cd87df0f2e0ebc1be85ed2452364c14d837f0896063430e80d3100e1e3494e932502020fec693841d0fc200e404b80010ed613ac33a43fb91862314386410182020b0430b43af8c2639d435142178026085c6598ac0842f004c76c80030ac61aa49be85d71042207c414860b0f061e048cd87df0d462bd477d8fe10656372456f844d05c21672108c2dd002619c434a8821104e207c41487e50f7e1fd48cd87df042e08441ae883b06be25944ee421185ba0ebc34886710d2a20843f287bf104e1fd441487df042e20ac3cb881f233615b42ef8013000617849148d9306fa1f74225818d0c1e0a6c15c80d303961fdc8ea81df042213bc109861d03821e34515870d1cea236a108c013000615b42a9821b06da0844297825719422c6469381e7083a1f848d580390c161c1c77685971e39086e8a985972171077e10d8f2503be17fa1d7c6710d2a20843f287bf104e1fd441487df042e004c36d86a2842f19c400985c307f6085c1d743fb95ea2bbc57c8a530b02134434f8af1065a0fea16ec013000610ac8be86710d2a207c8cd851307760b7407290190db213243658106899319c434a881f2336004c00186cb102e12542b681370d22177c338869510521f7c40f919b0026000c8c4862309921a4c2e789f48d27004c1b683e922a5188e4f48b430a1a20dc3118982842f085c369883a85bb0b7400980030ce21a5440f919b0d950ebe30583af0da62f244408a14875f0ebc4df42dd8026000c215917d0ce21a5441087bf0fca144c06f85c30db62b644e88ad113961a4c0d98ad305ba20e428e898c8db719c434a882b0f2e20843f2860b0db61b4c90c81b313e91b6e1d789ba8b872d2456786d314cd0a2e1ce85c320c90a1612981c90516011404380a11ada0a1458846d98856144c7dc84631f4233d40d0862f1202031a365cd931baa48a2264c5cf13dd12665a48b4307d2132424c46a584a62372351c9d115a22b3c56a84d10a463a22349c00308ba213c67a468184b22c4233ac5cf13b9195e20d876e8c53028414943bf8a263ee407243af8a1a175a195c3af084a2412072c42b01ca0cac33083be8c27143430946238cc2311a30bc50d1de9184e28289f08bf3419467a860f206117b69be88210f060dbc6e88fe08bd327d478b8a3c8b030f0c2c0458985da16221f9c3f30685173e0d987dc8b87183c3c5884b1b250ba62b182e88b7b08e48b145bb818a0ab41f145b98db622622d8d1d10b6116662e385988b1315ac2c442ff8a2a0bfa014c01f005101162b480448b6b02ec5d8414b9166052a2d8c6a90c51054e459815280d3168c03445ab8cf61b82023c189008d16a60198d748b47022404684fc8b3f133c2de459591aa2e5a212c60f21c90fee57989db084a3a221a4c349006e19941fd84ba8b23096419d42a984a60aa20fdc1fb0a7a349c00982830006096c1fb82f68b03133c04d4283a3a20a0c00145798de22b5a2bac5c105e1019e35480668ae30d7c460456786ba09f481786f08ac33c0c0f28aba8a5f0b841a987651979142612b80c689db2e9425f8bac85c70b8c46944d99e722b7226ac3571169130e33b82d91ee912e61608d9686470b3c156832289371984187858a890b07ac097448184361b3c83a43f384720fca23ec1b3116900265078008856f086c15b81d288e7291c0d98bf088e30fa42d8446f8246049410f42278542089a232c5c1198200921f7c3ef14320d6c5c540c385ee146c33286590cc60b940618cf7013e10ac81b44238a1a291a1fbc66310da0f5c2c543f18cd631b2189c31318bd0fbe1af835714110f8e12f85fe87770eec18443c1806e10b41fa436986d203321ddc6611c8d0e768828397231d0e662858b7e872f08e4099842e83b71b043088fa9108506e60dc81db15f90e266108611183d097633588ee83b706e40ed41e5818a09743b241bb8aba07940dd438386ae201435b87910f160e02086c151021a40321bacbf706ae2efa1b4c03123dd0cde28b8d2485a70bd41694313977208f459542ff91ea321427d42f586b20d745c542d395da0d5c57e42d19876184461c42a38b261644858425b8ad2096c02242618bf20982139d1a309a2469a118c5530af9076e1af89e48387136424086bd0d4906e61b0835d1431067e12f81da82c30a745e240c385c221b412d80c2825f19ac6e640cda0e2))))) (q (q (q (ReplayFast.packedGroup 6 0x11145258281165a2b2416086eb0f221d9c4088c610f1e466c286869326de0f1c62c8c4d06d23172140c4451496004c5fa81cd86ae26cc0d988b70b7e1e443c78c4d0f06466c3498c59039a1474299866f0d8a32ec324833d04720a0414641cd80262fd413281cd02660d5c45b87910d2631640d985bf1d0231320e6c8b70f1e466c3c887830e9632a43218649039a15c445386c50bca149c49146938a4604ec4a344458212111462e86930c0e31840288c390146146c692801317ea0d5c6a68183035604cc1bf85bf0f2231343c086d90e863162349cc5d0cd611140098bf506ae1a4c61c850b18f21a8e0d58d4c8d270144222cac900262fd459686eb05821e443c787e50ece1e0c8cd881118c211140848c5d0c1617142bd468184960a3a1e0c1570781193633e8dee8c4b055c3a043698aba144c21584630b620da2212c5231a1a10943684317862e3c5a30bc1330e85002659686090bc22fd40048c5d0cd60b8c0f18a4a85c72b24160835d03660b8a004cb2d17ea18242f081e31496185c3c8848f18721784004461795922cb43788bf4870b1a9464182b5038d04de09b8342861b106c186430b85c22372158c2e10c490776158830b070a2eec0ee88dd06d9185626e85348c27004c00145fb80262cfa1e9c4d70ce9070e1e981c28beb488c37a42a98aba0aa40a043038cfa326c18145bfa1de4dba1f0c1f903f50f7e00983df0b7e0f841b643df87be0f861f0923687bf0f8454b83df18122d441048481214116fe90883e1864e004c5e183df07c22a5c6048b51066a30340018fbf0b961a545c7836f1056183c3cb86f1160226540e38001180d0f7e1ef860f0c3e16f4606802506dd0f7e0098a971786246c1ef8b0106ba0b042de801317863034001856306fa1e4c958857526f90f7e00983df000630342dec6830bb6080a1efc5630cfe12a415589931dee16fc6068013178617049be88210f060f7c5a880030cfe440c11c918f171d0f7e34885c126fa20843f2853d03ce07e460383df12de302a1efca97181a301c2e8937d103e466c91d851d19c21c221e9c665244100ee01d807285ff149430a4233950a16b44e0422b8cce475c0738d9c8453399c11482330456425a114ce430452389214cc061010a110497e4137826e0a6216bd1d504590a660f18c90826f0a6428d808b0212107415087e100ae34940c2843f0f92060c31785fb206e065409b42998d92488c6ae8c9084fb142c5b142618c0e19ac4a78cef10260ef40f388010be908fe484823f0b622ddc1e98b6308ba153211fc29904fa27e4286842b22fa2de417f8b6307a62ddc2f683df047e0b5c01885bd04c10f4e13e89f905322b741b0850d085645f45bc85530c161a4c1f883c316b50bfe13e89f905322b741b0850d085645f45bc8899077a0f4c5bb85530c161a4c1f8429984fa27e4286842b22fa2de414c83af169a2db40d985250c26127425e893b16c509f60838b3d02c604246ae86cd169a0bfc13e8adc8b7b11742318b6316da149425f883720662122222c64d0b7a111217fc9f916ee0ddc6ae8a750d52028c28d863b193a1a0463988fb16b64b541b682ab0ba6399a171d1cd1e590b5e30786110bda2dea13ec27d169a1aac30b427d94ea0d6437887910f1e1d9c3c1919b0d46458c13e834105ae19245bb813305ee1b1417181fd0a3a0bfa351ca750de21e3c8cd87910f0608f45bd86a302661d2c32486c31baa1b12351c23d16f608e4217427d8d26182c1ac827d058229d2349c1eb14e91a0663e82928657208440f878123360caa33ac6850d4d195e67d8431198118b695b92950926111c3bb869c8acf0b042b340e3803a038a312c34d054e23720adc1e502b63c0a311d0a5088e42aa30bc51b199117de5568ac914c623e456542618a2610ac8f7423f847e17dc13090128c2719e469e45ff8c1e17b62ae90648bd3191442445c38a46303a2cec58115962ab455086070aaa0f0c1f84597899216046778aca8b032a4c1af89ce8aa3106c1fa452f8a4600e409d89028a5714540a883530cae3e82264c50d139d13062858c3a8977142c55644998a0a2dc2242c5510bfd0c7618e86c488bf36bc19d43fb8a162f621f5c44f098239b208fc4cb023d0ebe36c90188757014c052421788be085a188c45705650a16285828485e318942ff42e98d520ba2128c25100d1085e1e684290621011628b8045079a10a4143843e8187000406180a30a36085c00181df8d5231f447d824d0b69030e10b80030d2215b406181b78b82089c2e240c38002085c00186910186006c1fd8e4d0c5e072c08383ab036e0ebc0ef91d50cc2198c21883eb20b6421443d84db230645dc8c090d10b2e084a113c56305e1030e2b68001042e000c28d86a9236e02ec31780c30542089c04f80570f9240da1fdc001042e42dc00143eb820e198433186550ad642144a68d650976045c7f443af8a3617f430091291aee08447f48064836f054c0db81368757158c1a1861f02a644a46bb41538a36054a16ec56b0bfd0a162828bd082a73fa4108815280d314547358068842f00042b681bd866206f417c8fe91a9a0faa108c14d02fd019e697806682a7072c2ff8259006d04de45185fe820f1aa428d842b201a054442e83aa82071a0457340978c16121201cc13b0e8500060008013000600e42b185748073) (q (ReplayFast.packedGroup 6 0x388c7a8803d1a5210d421984311dc2428c209839902c605bc0b690351fe60e3c43c43fd87fa01ca2a2c54507d516a608990348b0701747a880431ea60a542b2c75d214115167a88043073114de0898fac8a57127c855874509e73d4424384a5238a3eb2260c07f1ea2035c0c98ce702f20a5438e813f264a1cbc81a42ad9ea205bc0218fad01ae074c24382ad0e2603cc39786f9097e1e647c387f908933d1c85242ad9ea21bf439741d39ea2035c0b7804318d6414a023cf51083610c421a826f21463b8437e932500fe032c96e80471fe60ab408d89931f5a121c82940479ea212f406c80470f121b9c0e942ad9ea20ab40d084f50a6e121c2518321a0a63eb2156d0a500c23d448558623031a11149de8179052a3eb40ce8da2854f3d440b280d921520c8425d426f9ea210d40a1c72f1dc100466d18011212a0a9c85040119ea203640c4872b028613746d184c1215e42841568011214a0ed48f5826f1ad500460c4808100c2112400844c1856a428225dc431214504ae0d584bd025512663d78fd90641120e2728cf2888b122424981d321510fee0908e2287d7492c71143c7a15e0a6c84a43998fa2032441743978c7218ac84a90af05364c22111c295018d01de71180770fa21a2c111938d1dc1005600a822286cf3274856433d90f21f0213ec5df0c7209f218ec43b1dc10b8e20683fd0fa10a1641e8ff284fb160c7da42518316074e08d8fac81ab104c20b840d214642b406a90a48217128c7d6407583a63ec2031d0610ac90106031827d05f6004c020800300ea0a1489f83fa80c7018c0858251047a09f413182c105c609f417d80130082000c25d42e38216018c13e8251047a098c1608075227e1262128c27d05f6004c020800300ea3cac89f84c080c701d408582650082078c13e82fb0026000c1cb913f04a10106354827d05f6042c13280750a06018c08382e31e92030c68b804085c701d4114c6a9023d018e13e822905c609f4009810b0d6a0a141cb8f490cfa1264160826300c63d0a171c2e304fa0bec06180410d5213ca171c27d045308a4140c42b0d6a0a043078ce10c02147411c922927363f82114c27d0026042c1cc82290de2403c365427d923601d474386ab0a06345c084827d018627b2126c6eb0493392c36942298a1629ea0e6c42b20ca1804330824d039a4522085c10b00ea374c085850305c63a12085c2490a160c7448d8b6300821aac4bc83fb00ea042c05185030d6a08a2124c31d02160924148c91b018508a619e825105b21afc77e84bb06da0a440fb81f1006e3214213863b193a3f6c47d87a7238208a219ec041029601d2148c2911a9e08e415c937106790d561aa836711b10e769be87dd104220ac0d587830f2e37e41be82b90266256447d42498e460e7441f891b04910e762858c3484a3142c5d242498a8a27b2085c31d04a201d47428107049241341ce851d078e246c08543c785f6000c67a866105150e7618e82510ce201d474281070492413436288430f06246c085839d000509462858b16820f041c0f1409d85260a3404e8250872f142c4d1431d8a06345c138c65f244109262858ae280eb246c12491e3000209c403a42818cfa1ad436188430f063f841cb93608493092414042e38d563322140c91b0ce628ac458827100ea000c2ae828b0b6227fa138ca2b0d5613ca124ca2b0d56140c66441cd8a361dcc27c411f8a36345c0844009823e07345de8d2d0011047e62e801317ea047c5258249187219b41af827118c2181c46042718012092461c811f149607345de801317ea26cc12980e518b2148c2d68b7905ce05d468087d50c2d09261388c5d0cd60922138c1910011092662e81cd177a00240098bf5023e292c1af89b303660a043038c6101ca31641bf878f0f2a466c3ef8271049231ba140c01317ea047c2b88a4a80132cb41408c5d00262b2408f8a4b039a2ef45fa800918c216c40d98c592432307c29187950fbe3a24265839118710a060098bf5023e292c335860b05c5067e28c8482823f0c740e68bbd023e30e40cf831b18b1067e0cf8b2d00262fd41ae810918ba0f1c73a88430a460a021e3c31d039a2ef4282810718b1067e222811f983e146c285810918ba004c5fa85c5033e2cb41ae860b023d067e18e81cd177a26cc12982e1044205a43b2819e863b07345de89b318c2078c18e83c70d6a0b840848c5d183e17142d485ff18720fac40681ed189a1f8c62c87fb0a5517fe127822105c2484417b8d2f0fc23e2a2d4c1cd177a0b8435e83530266054462c8d7d189a07b40e08c3883db11440f6416984420b840a6907702d216a21e3c1cd177a078c63089b30212028c62e85ff18720f1c2828c5902a211743a6883506a6093c22f43c78aaa04241e345ff98c207345de81e3021231742aa850b078f1714130431d839a39345de4281a452246c5bc4271989a14b418e41cd95920a040e68a4b04e22cb40f5810918b909c60e68a4b0502079c0098bf504e21e446a893a084e30a040f381cd149609c462e83c70cd6004c5fa8357100a142c222c05118710f1e3038c610d52146c63e8d4e84e307340848a4a839b004c5fa8271039a2cb2138c28103ce2b240098bf506ae1bac0f587910f1e31743c1919b115630e486782710c1232a419e8c610276192462c85ff0d850a060098bf506ae) (ReplayFast.packedGroup 6 0x42e00890a7088634a406c84f301561c7207bc3a30e5e409c20f40d9887a1afc36484da80d700bc00890a7000e110c0c6808500c204fc9de405b9ea20054851804b000e0044853805b1fe603640b284e500d603ca043c8c702361114190405b9ea2016c0ce8fad01ae36f477080cf1ea2035c02e802f0022429c00a90a30746001c221818d010a339c9de8d190a5a107a02dc127005e3d4400a90a30096004485380070886063404280f70286021c77080cf0216388c02d92fd251a4b7403993cf118e42b4279840102df176c26d410b810e05b2067c0cf0475021e093802f0022429c0038443031a02147a880cb0216021a0a1c7b301f503de0a18163005e3d4400a90a3009600448538007088606340428e2300b6033c07b92fc828704cc0938011214e1c54770811b0559049e12090a88157346420f406b9b8a1eaa017c16f090e00bc7118449009b1114003402f80d605bc243801521460044694802f082a231c85684010b42169485784a9009a0a7c8508315211100be00a806b02de121c14a90a3000e06ac05590a523a600bc0638195024d02ae7a8804b015601cc3768011214e110c1ee84030c5a3eb40e990950c6609e40a141958022429c0ce912b050905be0558f51002a428c0258011214e06547d6816f1c46068c0d290a5118e0ff20d2c295094a474c0178ca12141068e0d5813082df06547d68f5102de03640d28ff282df06547d681d3212a05bc844829f0c6642ba0b7c1951f5a074c84a8295002a428c0038f51011642840d1881b214a05bc24c811b215105be7a8816302de472c77041d3852e0a6c8509089215e022c25741959ea2414c0ca8e2303a605b20cad1dd0de602ac00a90a3279e050e85680438c7218ac1e34015835600549258126802b050c00890a7000e110c0c680851ea2492c711803d019e00547f9819d031e42b412090a90086088c85284dd074e358c3ba819517fa0a6428f92f907f2163c13e869b1c9909062a180068447010c852924b002a3fcc0d28011214e492c71180cf00b6001c221818d1a2106960ce81958112088a0c7c417081e42a48528043894a1c0200ace23019e3d4401e805b008600448538007088606340428d2909ca26a43d592bb07521bfc1648739052a06d41bb82bf212a18e416a801504ca024c7704111890e1c02021cf5102de0c72003d0ab0086004485380070882429430281a5095a474c019891b0221035688590a2800f001c8504087a35e4ef2003c043035604c47a880432152035485184752156001c85785590e763b840448dbd01b23fca003cf5101aa428c02590ab034e35a484481ab053e001c6328089010e3fcc0be84ab1dc221347a940078022429c84485ef2146425496a90691ab61d8c1bd800681ab0fac85581a71ad2422402190a90022429c0428f51019e050c20680d5214a42bc3808395053e121c84c8fac82873d4421d8ee102de1512021c043215600448538047214a110403080851ea2050c85188c7080e094485686390c56425485780d305364ef4992872f02db1c547704143a156010c00890a7008e429422084bd1ea210e421d8ee10e5e1bf438992dd0286046c7d682ad20a612442c182431065050e6948e23081e0d9a021d0ab1ea2010c0b68e23007a033c03986ef264a10ec0a1416da496010e021813f8196033c11d8ee0808700448538047214a11041d38043214604fc3778f510096018404280731c4609449de829502da021c2b2416d80863d44851804b0022429c02390a508820e9c09f86ef00e6388c08d8fad1dc210fc0b782ad0a36218c2c1413f9a3200448538615083d010e02390a50022429c7a88487094644440218fac8257243429a4047893e474c6aa85350a261c4426d803b8bb60902008c011007604ac84f90aa807710d4770803b206a3d440b784312146012c0088047032a388a095c03b206a00444c984f30e3a4c94137410b80ba02de02d8fad0236388a021d1df20a500ee0218011024204ac243808f00fe10c485180111ea2388c064818f02da3fcc01d83b5093e129409f90ab1f5a0a5427980d70326477467386f308964f3c857838b215900ee71184870862428c0088f51214a231c01d86ed252a4adc0e780b70c4605e4085418f9c4603247a884312146012c0c78195918e0e620c7c12b1ea210c4851804b0a560042095c431002204840958993118d04ae00884311ea204ac7f9816d0242388c851804b073104ae03f80111ea2045c7d680d7236642ac0c9813f052a264c852862309260fec67340e98d3a124c39287ad039d00460088043886a3b82008c043206a09cc85580e9008640d413990ab1ea205bc854812b034a004438982a68087106c021838e81d31d1c7f94043a1523d4402183b52496428c23a91d3237a063c08984871f5a03a47f98833195e1b9a074d1eb0ac602340ca813f01d20bc412b8f9081d30ed48f0897113260234018801d01d2039c25a836b10a1010e25d90a52152044c7d68405214a0e847a88475008612342198f3f016e02d2219c47500862602139c5432151063e7a890a90862428c23a83b523c225c44c98463031e2c3c8558f512152428c23a8f69132e3b241398e050186300c20985430b52388a0c7c4dd1ea212b427a8fad1fe6063c38243fb81920fea1c7c38f214d0a167a88197033a0a1481a438fa152))) (q (ReplayFast.packedGroup 6 0x29419e86c9068e010436680030372262c4028791007e0b84278862f0c76470405581e703b23bdc2e280cf016d02ae00181390045007648d82e1014201dc80c81070a263ee436686c9003e02ac00e854d03ca031c31a863b23920c7c1a38041000606e44c588050f220b842788d2703ce013c05b80cf0b3a174c10f8a26819f165c677821f149902de5958bf108e6361200ec01d0c6a1d02055c01f05c202840438077020e144c7dc849b015610ac27b8f02815700840558d2681432264043c087014210c43c340a1810e144c7dc83d5079a35b483581c10a75021e49585131f72021c21580a110ba1422043c0b7010e00d41ed408780ee032c05b85131f7200dc46a859507660b84289901910ba01dc06581070d9a1b2428e83470a7629643a480030372262c04340cb80621d6a05bc0b700ee144c7dc85b1079e0f5c6b680cb070e1eec44940cb8a263ee41eb83cf1ada01dc2d88625104903260048ab707d22a8205bc6352031008e0118a92815b059c54e40ab9c920eac21f40a986c60d32050c51308560eec217860102aa097a043c0411032466c00486c1149a30ec5fb88eb04e901de80c83bf0d9a02dc05585131f7202a442e80770aee3b0400180a3014202b41f6812b090e32ec14681570a3a1aac68b84dd05c2021c0fc8c7b09e229641dc873b001219e41968041193a002421d90c30b8a1c54064822d097a413a064c389133245e205bc0ab0a263ee442e824b018d02b6381866521023212055c077011a02ac65d81a70f6d02ae055842700ee13d404680ad03ae0802056c293051a02841278036815701dc21384f5006200741778b9120d635a41a940778a26168c03b85131bc2168c38784fd09f2198433284690bc602a40508b13006e0e3405582cf0512455c46e81dd07cd02ae28984fd09f211a42d180a90142378404340a98a2621743558c7d0d02031a03bc5131bc2109c03b81551976021c0fb8628810f2c4c01b834b03e20a3203bc51305c2109c6f08353049e088401b407385ca35041fb406f8ac623c2035c23f16e50186269867480bb19ec292866d263d016e2f4936e80b3254434c404d88a20caa024cc850bf1011e228806e8087113467a403d8902001a00bc5570c22005a017c35d05823d0a011c1e31182273a00bc609047a0b6418c40118662004200ad17522450046019802b1b05001e00b8e23002a004485380851ea2008c8518007090e00f48558443005e105420990ad215212947d680d70326010c31c8ce701a24252017c03d005e42aa01ec007002e0054256849f0259001e0039035007a00bc3d190aa807b00548e983b70802008c85180171c46105420990ad215203ec0b7402f9ea2005c711803d000e40d4694802f217a1f440688ee1212a10f40bd8c9d00ed00be00890a70886008c85183a30dda1e64291841e804700540888059002e388c00a8011214e3d448568701238601247d6843b1dc2032401184172152011c8558443032613cc260871d1fe64a7424140239ea2035c8568023002e388c00887d10dda4adc07e80ff0dce064c17d8ff3214242ac39d8c65005e1a2c2548a9e809300548e190ad075a005c711818f214242b40118017000e40d400884af0e161dc4731888f0d16158c54f4017800e40d4090924b000e40d429b90a92146012496a906902da3d4406b805d08ea004485383a30096021402d804d002d016e00890a707463d4423a804b00b60f2c06b81e901ea1c5c968839680b73d4406b847500961e7c026c15d01e901260248f512152428c23a8011214e0e8c0258007206a42b401184110e2a3b841e4879b0f3e4adc0ae9117106642ac7f9819b08b21b346898627087d01267a890a9214611d400890a70746012c00390351a52058c0898fad01ae146c0798719193a1e848568411079100560248007206a005400890a7214a0e9c7a881131c46045c01e90a905c6103477080ad08761e7406a4049800e40d400a8197214a121c02490a9091214ec8554049800e40d408b8015a14a001c81a8fad002a01242468121215101268528011214e0e9c2208fad009a0fe4024871d1a3210842f0858f00b61dfc850405ba14a004485383a708823eb402683f900921c7468c84210c2242ba024c011214e42947d683a7088200547a880d700c202148d8869d0dce0bec8558ff321424b548348049005e10843da86d7038a1d7c844402f81121cec008802e809b3d4406b8011214e0e9c22087a50f5234648ee842123621a7437382fb21563fcc85080890e7600be3af888e802b3eb48528011214e3d44711803d009a00bc00a9110805f00bc71190a5081e42b402ccd2920f101367d690a5090e124c02690aa805f3d447118fad01ae004485390a50882001c81a90a3118e03a401790ab090e1e8a026c0070f4640d2017c04b039e00563d487ad23ba1bdc0548178800f049c01780070022429c7a8806b002a3b84065872f0dfa1be428f92dd00b2414c05b4015824e00bc00a8007031a00448538f5100b6429409f8299009a4b74043405b80b611b4093802f0022429c0038443031a021469480d9094a13cc7d691dd00ba033c164404d805e3d4400a90a30096001c0c68011214e04fc14c92f9251a0132035c05b08da049c00890a7002a428c1d18f51000e110c07b8ee102164294055806a809b01cc888804d1c45) (q (ReplayFast.packedGroup 6 0x7ec0f381a1118a304c44841a18f0607320afc5b70139039e024809d018631a443a40e58f06077403e815f01ce073448980e5034107360ec80488343039c3c08081010a13ac4b340e782be1e0404080850ec2080407381a1131e0a4404e41a183ba01f40f881f7203232148a48cf503421b6429d40e7810a02043c087610f06012404180e71952349c48c40e783ba01f407281cd01ce199417b40e78856144c8a491ef01ce0bda0e6c51303ba1aa435f80a30c620732100c15f07c202720afc78103ba020404282010aba057c0f3820b0ec2088c46b85ed012a0abc00e8d8a8447021404087810ec2079c3c18767009201fc041835d04f60b0410f420b8ece012403f808311a20d7413d82c1113d08063b3804900fe080410588d111e6227a105c2010f021e0c3b380490102021403f8761041623cc10fc0490102020c452801d19522242105c08501021e043b087830092020c46b8ca9003a2312100c7810f0601240408085010625ac3b0898f003a0796654891c83bb02740248377031d074e49e88ac83870274338891b013a1a5449e85c1004a089c27740498026027402481e7038624dc0e7c53d0185070e0f3815f83f60272024c04910be0274348815f127e00940e18109126d070e4b787ff1241057e04e815f052224da0afc0490452217a024c895013a01f4040808502be24dc0fd83e103ea07f40f388c906c214340e18609127e157449791950baa20843c084eb009224d20e1c09d0cd201fc0418dfe82bf070c04ec09d02be020404281dd10de13ac0e987d510ae1e2c0f281cf065248420eec09d039e004c0ee835f126a3f540e988ec83bb02740e7801303ba24d47ea922311da0a7448541e582be004c040808310b632a442f409d839e057c04e85131a2d07760d9873518d1073e009894502be221463487310f9607740e7899c83bb057c4428013128a31a4398933303ba007449341dd802625140ecc081010632a20afc15f03b2246c48341d98026057c4a28083117a074c4ce81d911ca0b0462b82630a3a14944938653131107660af8013128a074c4ce82fb0102052c49381d78d4613520afc01302bd074e040808509d61f3478b415fa446057a086c2e10219057e0af8fd5066a0db404190d682bf074c0af86c926d246da0e9c2c51fb9057e042815f00fe028c91180831de6146c8238f0c82bf057c05187852446074c9d388fa83a7028c0e9415f83ae488c89f80a302be1a14343868306da45540f2877503b1057e911913f03ba332c0f28d670416057c35484b283cb028c040807f1d7d0776911913f1ade1aa47ee41d980fe3c447858eaf0926148c4be41d783ae06840cd8df883af44fc29c41d380fe020c77841cf81020214275415f9ade36848d0409d82be0b12034c515013a2fe403441c985c213c20e2c2e10709016626380588387058c0d3c91b000106965138b5b0b5a2f320d1ca930366273a0cfca930ae2273a0cec5530b8e025a0cbc363069d065615582a5051901561ed80550525063e48d800282f707e4179417986ae31e20b7c753230905b67f6819e82d3092437840878c12021a017c67d005d02a678380a8805700ac0b44075873e01d20b3c0bf0b75057618483e28287141c39f402d90c20a0a014c02d005104fe34483488117022c2c8412d8cca1582093c3571bd104861ad847c82371574145401786b2005a08bcf5d108615cc83141138cfa34f2070c4d7223d018603080e1022309c47ee40638222018c070411181c2177444d81fd0226157c6c1406181c20444030811b00a6181c54f86a90d92326454a8113022d046e2ee80e0822f004c54289c101c21b2480c8a99242214bc53c4113866a0382030c0e1066a018454a89c1022603841e9849d07bd01864e0811300262a14070833500c20f7c2df921114f1044e00981b3150904460098a851382038436481b30a1a04449198a69046631c4292866b07be1a840294111938214340098a8506be038425e811107be14946ed85ad0cd629a44d880528223135c07040f785c204dc17b40e180262a8407080f58522014a070caa10ce22a1408489c103660e4454a84cd1daa16cc2918a79003a2a62029c0f500a6246c5aa405381ee2e4c029801d0b85014e0298b0518ae2a6a029c0f5123603dc5c9895306ee044460d800304ce094c59283df02261a9468087650c420b3c06c83e318ea072402986610caa15a467683c101c23e32089c0f717260ddc48d81111836000c13386631956183c2e2836e8223246c5aa80f717261ab400e8fdd1442170c2d6410b85c21ab468b8c7f06461a9207bc33901ee03fe48d80a681ef16f419c8013178e03dc7ea836d16aa1b241ab8a9b182e3ce437d82090ef61ba43be82b90f06212c3c9918f1b220e0411c860f0d9e0a3c31e8d2b1b8103de0098bc715362c1437587910f261e3c3c1877d233603fc07b8b5481ff0b648c78f33113a08e460b8343183103de364832f26de0f7a07ac013178d03ce1af8cb8808f1efc3c0804681d3176411340d9859e1a0206ac335038503462aa83f0819f0ae417f40cb8b3234fc3dc40b78556494414640ab8bba0422052c6110b4e211c6c940a199ca161a043c23d0acd01de33c8f42807f336c727401d8142021c03b9019020e144c7dc891b003a00fc2158427019600dc0528d410599029631a86cd05c2) (ReplayFast.packedGroup 6 0x7ec66082b72386037c08b811d241e20ac3cb80db0de2246c338920f10561e5c40f919b104e1d540f381dd024a05ac0038235218e08dc09182b9058e01b403e8f5b207a0eac337846f1dda111c249807e81b7045c48d8671039a028435e80df023a483c415879700060adc08480db03ba4344092816ba41e20a43ef816b03a627420b5c2091076173c4f041259172275a06dc67101b6483a08ec1fb03fa07d448d802d097a36e45638cdd0f621bc208bc91b032a183c48d86570005037e48d800319820ef42ae81cd0212037c03189bf151e143426885c9247a1614410815f0f7e167c04d8a8906d22a2a06fc1cd1236000c660855d077a037c59f8bc9127a3efc4108b7d0f7e00742c28bc502be3e2404d40df8baa4df441087811236000c2ae80df03ca183c83285fd0b0a2f9c20d8d0d02bd037e48d81cd021217549be88210f7e134408b804501bd045e0018cc1077a15744f4850d0b0a057c839809b16860da45a240df8baa07ec48d8003056e33048e181e710ca082423882351eb6434403e82b90246049406b85eb03b2186c08b40a181be02840b5855d09be047430781d900c6073c54741d983b207965e485d506dd037e050816b0aba137c08e860f1236065406f802f06de07762e585d5160d037e48d8671039a042406f81d916ae27d456c84d1097107662e5836e83a71344286901a832b018c0ca8a71039f1724268924c832b13446024187830e4e8c49e40a182d6157426f811d0c1e33048e1891b2332073400480a1039a042448d8195099229d40d18d9310921f7c2a784bd08fe43520cac1cd037201dc4f28add228622e203bc2c100ed02866608c890aba02848e886a9039a246c5e68a93169a157c2388d4110da2f8c23386670872255a0b5c1cd0212246c0018009039e19b40b58a1915fa2f345498b4d17ee173448887f10b4d05ae0e7846d008219b40e681091236000c0dc800902d606545658f2314c506560e6819515ba2cbc58585cd0149065616091bb039a182400e8b7b0d2e315a0b5c1cf08da01040e6891b0006002433c8109037246642fb836d03a605ac0ca41d38d8601dc42282c10efa136457641cf9236000c0e68cc702be2d8c1688aad005e2c5a0e6c5dd1a72080a0dac1b50345070e0c9800a836b00241048b4d036627e20d7c4d1099630c208fc6ab023d06860d78c45034226140fc83e110ee002419a817a835f06840098bdf035e181c62586a912362da40618009036a042c7ee884b175228d43cb88b6836b1b2c78b8c3e835f246c335801317be2da433e81af000600243648571146a44fc61f8def06ae39345d441af96d206bc914801317be19ac06182130ae2002489f8a34835f2da40d0801317be19ac4258797018622e40048a35021644fc5d48c3f06ae19320d0c1af163a0684622860b00262f7c7ea8ab316d207ac378802f0f22159c3078239036a174c1ef41b58fca2c740d08c4503d6182c8bf857b090a312a0d7c0090342311458e81af0ffa1ec20d0cb1d0342002455981af0f264ac48ca83de835f2acc00986f117bd068658e81a1146a004c5ef835d15660b0448d8b69202a44fc10941a1956606844d88b688343004c5ef81b324321e3c8cd879105820d740428c25202a19b410989110d96312a0cac2a3043505ae2af91d482bf2a1c0ca8bd10a4605ac5ec815f11762f520cac16b17b2057c5ea801d16fe2a1c7df891b168105ae0af8bd5150e3f540b5418b85b20c0a0b5c0831681057e2de891b02be2f4c5ec85d9044e000a0afc29117b1047616a863c8017002c290411780160e4a07dc00b1765039e0058ce681cb002c38640d580164ef2065c327242102e600989ac81671b3c0ca40b1889e14947ae40af85b219ac33e844f0a4a4dbc25f811702d5027630386110195024e34f81f3135d021669c80d481070824040c335007901fe005818b01ae414c673871d25ba4c9439e8093057a06d203ecfb7023a4342033c35d0339011e0238cde809304dc00440458a4e18641b2402b8a1a06bc2948548801b002c23b845508a64a4a005c91b00ce223403380450056210c410879103ba027402491931b2648a4307800b00fa265444485431b09002e0158821013a464c3bd81dd0bc2003400580b3015e02c430e880925ba4cd41078841060101f604e802b1042377c4564067805620840e14045808a012404e802b108648ec4108791199a150c39640458056210c4748d930c1e208404e937d018624740ee809d19f610c4232402b813a1e0c02283e100560a440ec402b8056011602281dd013a1a4403381e700fa042409b84ef1bbe074a03ec7810f061d9c39980490102021403f80830171019e04e81fb1a4e0792022c0451a4e019c02280e5103e466c3c087830ece1ccc0248081010a01fc04181e700fa02e605c835d04f60b04275821e81730124634885280fb077404e831b02be487491d82911b61019e022802b9a4e0774022825305c21d94072807918fe01f40f8921101ce14640e3802b1a4a0ad405c806681cf02741f087331236039a022c0e50f06027403e81cd07c207640d088910ba2073c0f881f71a5e079c3c181d90fca077404e807d008a030c07d82e9077a08c427741cf839e02720e6c1cd03cb1e0c0ec8767009201fc0d088c511e622420ecc0490102020c0f241cd8ece012404e807f0106)))) (q (q (ReplayFast.packedGroup 6 0x4092015cab9175e2c843758be4804b08e430785e50cfe314a006c1a70156246c009800d00022dba006c0131236014c008807d01d217040068a8b138e06a4536400d87c24df44158797001a27c45a2839b15a900360fd81e707c20044012800d058206a44ee400d802207ec0f3802526fa20a43ef88270eaa20843df83e114222bd44998ed917ce0aec16185d709a20114015820904da08dc036839102be024423b800d0c96193c0e84091a6fa207c3bc88270fea19c420484a70b3500969be882b0f2e08d41be8cf080230094008809106be004c5f2402581220d7c01281a701a502460128a410022069c51d40258b7a00940098a3d06be2f9a012c013016a009400886b50122284451d80670b8e27747ea89f1014a042c51f4091802602d4012801106be02445f285c71faa2d14052810b17d102d6545835f138d017e1048a3c80230044012c21900be0d6c012405f80262e0a008c0b50022017a05ac0910023004417083e103f205ec1548a3f18b60d7c1998be88023004405a835f039a034e0098bea816b00440e68a4081230d841af801315e9017e4ee835d004b004c50840118bc20b84356867103f60f8401281fd03ea056c0968695103e466c7b2805f1abe0044001405f96460d8451e400180be0bec00080910add02562b5803104b20bb405080951bad024602f82fb0002000c33b809117da158c30f90650aea2f9441186948123017c17d8001151a3efc5c2801d17ca334c196815e80bf0bec001805f0b821a442e282fb044d017e04882fb0002000c33b869506de421c410881f1056183c3bc879700be0df44fd895d06be440c521405f8f06017c4e482c113be290c1a1823904ce463c502405f8536112c2f0913d031a034c30e878d0fae039407d805f0601024617d8677000202d42e58091139102d6000867700061a54843881f1056466c3cb88b90a461b2c51d409186be045c0d98eb7227a1e443c9878f0e661df48cd86c30b26186c30c84e70602426c16d848b0326133429180e701fa1c7494e8145101e05cc04880b4822f0d7c4b140ffa42a246c1588a9314ea0b8400e88fb157e273c78b8175109503d6009891b002e2a4a053c2ab0cfd01ee3e0817c80c70b841a98061826640aa029c91b00a5011e291804680a7014c2de80a680a703d4020806316ae004c5e4807b00a619ac33e80a700c203fc5838119022e0d5c9118b948233018c5ab80a70c0e3074354810b1a2e3f745ca851314460a74608411780c6029c6f78571182244fc51140ff8cd6182c12a407b839a029a031c01300c6018448d81170b1e0494053406380c6210c7b24063a4d6246c03d811700c6029c0e680530aa603fc359849700c2171c08c86110be63ea411c82b0823328941af8bca81ff029c0e680530cd6246c08b80ff0b1e2014303814280f7246c053913f02322d4c29180a700c60584308858f00c2073402985c70aa602cc08e86b30cf217c40ed807b1fb90586053858f022e050e030812581062d6208ec0610232045c5ac855700c603fc05381cd00a6171c13041198b1e029c0418060822f045c03180a70d521b248db80131236042c80c8a0b167e05845be411786ee018435480630b1e029c48d86c90216045c1048b33236e406419b89eb16a614bc5a74063814e073403180ff0b1e029c029806100ce246c0418ad080c7004c031805315de03fc05380610bea0672031c58f014e246c0318083167d045e48d8081014d03fe28180a701fe0464009891b022e2b441b686c90d7e046e32f86d500f2470208cc06105f6163c04180a6822f029c48d80411f0636d207fc0ff00c2029c0e6805302d2246c2fd40ff80c2029c07f81cd00a503fe28180a70da61d5c3f187790d923ce4009896916f903d604280a68157004c0c740a79236029c30980ab01ea029a06fc50902b9036e1a788a9069902ae053891b002602ac59f806300fa17645e48fbf16fa00745e2839119a6057a055c0a700c60f84084807d0b824df44158797015501f61f0891b0026089c03e40ab8de20492053c91b0156029c60a8b5b01b6014c06f801305c2148c78b81a51086071417b87e50f0230840f38727077a04640b681431805037e5ad80db0cfa014c33580a7182a2c2c3058013179a0d746f740db8026029c60a81090a460692055c0db01562c2a06dc0a7182a004c48d8061179a2d6c060c52318ad029e0608b0b0026246c0308bcd16b60b0401786f10c1e1e443c1801d1732029c13181150472442461040c1803a02ae39180fe81430bb4667408782be118417e847680d701ac5bd40559c920152039c0a10cda37940f3855b0bb20bec1bb906d0942157c0558aad162e25e462b802f010e01cc292860f174a30a42788c2281433b246f28057077a17640fa80c10142128402040c1a0da156c250855f015618244738b0b158e2c5c039831700b62c9c58f8689191502ae2af906d165e2b2c4db8c570e8201cc038869708ce1aac2c640a18bb241b4055835d0142405a055c5d920da15c408489e481430ddc1ae88190d6e4ccc3cb889d0de2008c5414017801229d405080ab0e46298c0608abf003a2a0c00b811b159503061bb81a30b02378a050c0c10212002453183770346273c53a88b90b5a45b43c785230c22466c55f86cb159501fe160816f0de101f605086bd039a042448d80030ce2) (q (ReplayFast.packedGroup 6 0x1be1bb8bb900da291c45b878f23361e443c1835f0a260ebc62f806f0c9201a4362895b195101be8b1833f0bca04cc7e486c680db06f45f8806d00be1a8c624891b0b7e052c5dc406d837a2cac083803d1771017e48d8b7700be01b45dc405f80de0ddc01e8b2b00f6003428a846300be147427d813303ad017e914805f1d6d01ee1bb803d165601bc29186a31d6d01b65bb806f00da405475b8ac505821a8c595406f86ee0d5c1ae8bb916560b8490e8c3512362ddc0a582f7001a40ac03181330fc201ea036c51d0a4a327c3298c4880d32fc462f823906720c4c034800d00da0d5c03e806f05724e8417f8f430f2231242f28805243a0d1a03ecbf1047201b41ab8a4708e622dc45387910bca20141a38075824e3c12037c239067223ec189405f8356210c3c1805e80db108c020921d1892033c47d406989ba0ce41898bf106ae327c362884310961a4c3cb8a470d461cb201ecbf106ba099456282c10de20bfc3c8878f18921e0c8cd806900da0c94402803d148d01b65f88ac50de21e3c8cd87910f060b0417f8c4904ca262c036800d1e2e3c12036c463229233d4099851d059501a65f883390c7e190c1a386c522c6116c28e8c9f19ea0c4a02fc91b000a2dda02dc28f12360ac202cc04d00b2013402d85bd0341016e54482090b1e0bec040804c80b33f545a1404d97c6000648d8000805b095c05440118a260032000c001005a0e44008402d815600042e0807c80234df440f919b000200b4055855d002601640068011009a057a008c001015600b49be881f23360164006855d0d22014c008810909a220a43ef804d0a463a244e1405983f60c3c6854011a6fa20ac3cb800107c207ec05586710d22004c0f3855d00a60424074807d06e20f6400686f109a24df440f8779233605ac11a82c7057e00440268ad2802348a46c991f3089614b4298830105b6039a000c0c30001000e74682688003004400980030d2206dc02c805f00b600046d68671097a1a5440f919b00d235340d5904300d901a60098691000606dc02f80590002016c59c83570739016e00181c5000300044f981b300b5017e02c80130d22000c0db937d103e20ac8cd879700ea15e4537405980261a4400181b700222d1c000921d00b22f72008c013000617843488053036e017c0b1806902be2d1c54684cf0cee4df4410881f0f061efc3bc806f038a33445818b850c1e112c16c84c31e72081c0c98bed0cfe004411c86b5068a037430e88070a46459a037c81f0ef220843c184cf151a2d1c0018b030c1e01bc5c286df1fc23ce411c867f17d901be037800280d3004c02980030d2206dc03486770d2a207c8cd800300eb3c5c365800c80df0434669800c80db48a49b78523174e0ebc006406980be000c5af8a6f26fa133c415879716061bc4034860f15ae0d5c0e38b3880d33344581837f06fa1bc428e860f03560ae456b8c750a4601a4006405f8006178400089f311fa2d1c5af8a6f0a1e0d7c9be84cf05d620ac3cb805b036206b46688b0306fa1bc4225829b0c1a035202dc0010ce227cc0798b4680871474021800c809316bc053404580ea029a01ed21d008100ae0c08fd1051d00360158111001900ae01e800d1236016c0848b6f00be2ebc0158c511f7e2ae2015c03d00b6011448d800300920994006810900be00ac9be85c10686187c25485630e35017e022805b001a00f448d8003009209940848be516de34d44c8805f18a2187c2b1805309a225240d5815280bf003401e804512360124084805b16de2f941708ab905ee079c0c340498092017c02d803d008a246c00183e1001a07145d74049807a011448d8003001a017c02d806d00922dbc5928c3d157248747df8c2b18a213341f9406d80b601143918be480bf016c0068109164100ae4158797008a00aa02dc91b018600f2022c04502120032024c3e1007901160de800c80234df4410878306de00447f0403d801a00f40848c54807b00f45da800d0a36246c5b9801317d6011459380a30092135409981828093003402286a3164d011601e8bb500262fac48d8b73008a04548c78c5b04720d0c0048757157d01163c187910de22afa01ec00d0212315401e8045164e18dc5f582e1157e246c5b982f70eae0122022c63706aa071201ec00d007a267c0f180a301b218ec06388fb029237e438586b8807b393400640258786014a008c60f00dd0036029800d004a011462a801317d6246c5b98a41002200f4618832d0dba310a01ecabf099606cc048402580a600942658335010a246c01e4025866a021448d8025007b00ec5528b5d010630b2012c33500a6009436483ff00b62aba012c335123600944f8803b00be00f2012c053004a0cd400980110a1e01b404380910d920ffc5ed809300762f9a048c67d0a1e174c1e18eb7227a1e443c987e50f7e1df44d7847b08ee03b4077864b0c9e114c2be8305060e07a40e1408780da014c19a801312362d1490886c9166e0ffc3968b650c8a1e52036c053004a0f0c19a8085002606cc36483ff010e1ef48cd801326de2f6a012c085002601140088a3b17ca043c0d9801317ca246c5b78ab90cda31c489e87910f261e3c3c1877d2336364c9118baf1fc23ce40128c50808b1c8c00681cd164e290455f80531236004c5b98beb18ae1bc40d98f7b0f2a1f7c68d8c31035e) (ReplayFast.packedGroup 6 0x3e8429c410d803a06ba080c3e5027d0176285805c81ff0c240a940b9920613a205bc05f123648a4083405f830e08f41a0401d803a05ec5078040803b05ec00e80010082014c0bd86b5035206c42e9891b00be0a046f3800f0fc616e202fc50d0169002e00981a300a603bc0ca800b001e02dc00085d3017214942a18059065a057c0f0817103dd002e0098195123604940058001015e0e447c48cb10fb2151a005c05f0026246c09280ef0c16018c057800b001a0a740b580d980b631fa02fc013015e01c4000866b0026065448d812501de014c005800d053a05ac02f8059065a057c71d8cb10f79017e02f8cb1034a206205cc01312360494077800b001a0a740b581a300a602dc00085d30c0e155469381e70af632c43f140b7802601c4391860900c5002e009891b024a19f428980b70382057c00e81a702d61b140058df2816f004c48d8053009a02dc007842b024a00748be816b036a062a05bc195016e210c424864502d20e44000801d0cd6181c0d38804816f48a409240af8a3a05f429284b700b101c600981a31236014c39181a500c601c40778125032a19f41c8815f0cda433c35b883110861e2c32280590d8a14740be8e81003a04cc9b0816a80e306cc16080b5202a1bc429285230a821e44061800d100a19b490b80a880c7056c0d981168017004c02984cb00e2002c092835f1d1206cc918400b899611b4020867d24521aec69e8843109205d4069818902ca1efc322847900c6193c22a8453078a0c0c79b8205001501c605a80ef02c248a462b884302b61efc031872307860002031c4cb08da01048f8809b08ee11ec323864f1a7a05944d38f370169005e00b80d280b7016c00780630322000423680b7003a014c07f8d271236174c0f3896f00e21f8c8cd80af0d89018e02080b700c6004c00e800d05c203fc693835303f200041a380b91ac6016c0078607014e114402992d50ba64e74736405b816e016c14782e10eca22cc12f810080b7004c693828900b502e647d8355056102de12980b7048e349a05bc01300a6094c007834b00c637e448d80b70e4600043358607044247040cf87230002094c007801d001a148c35685d303da02bc36288430fca25bc0f382931b8204e2057c67d0a7e0cb408e40a782be15c405440718a460032031c06324ea02e2031c0b90026018c0cc82e1064e0dcc3e0817701b1018e0cc8013037d00f60a7800c801f018c007803d00a20532031c063029a00f601e8013028a16b4038818080c704440848001031e19ac031800d03c6043428281bc80c704240c7811102120004335801d021a06f40078013028a246c053813d18ae1504093400f80c602bc0c78109001e003400e810d002605140a681b30b7e04b4090803c815f246c09e80630d621acc007800d0286004c0a281a1029a14540a5811f021a000405786a3025a070c44b84d4834304f4007800d002605142d6807180e2048600981450b5a147400e8e81021a04cc0904063828619b400981a100c605120d0c1a10222050c3368013028a010412a80a6837b004c0a2835d100a1e4437580a6834301040a181bd0026051408681a1001e003428a866d005720648dd8c7926660ae40d580a3005506f60078d1f0019003e0a181bd1236003a031c5710299003e3368013028a04f433e8571205637bc0a681330342078c17082f70d72018c6908287001d06f60a18507037a063c0e288eb008d071635984dd0302004c0a2814d036600f40e1c0131d6e05120dec72309ba06040888013028a029c62b803d923604f2000c001007903fe00080fe81eb000407a406b800201aa039c00100e506d600081b4802f000400b41b9800242fa0d1c0010345067e000819e8193000406440238002008a004c001001106c600084c880e3000403841af800216720d6c00109d906a600088be834f00041f741a5800206e20d0c00106e906560008eca83270004168418f8002262a0c6c00105a5061e00082f48303000434b417d80023f4a0bdc0011e1105d6000894282e70004614416f80022db20b6c001175905ae0008b8a82d300045ec41618002273a0adc00113c905360008a4c828b00045fb4143800230ea09ec00116f504b60008c4e824b00045a6411d80022d8a08cc001162d045e0008afc82230004597410f8002239a086c001177d042e0008aec820f000459e40fd80022e9207dc001125103ce0008adc81df000450c40ed80022822073c001150503960008b1e81bb000455b40d58002298a069c0011525033e0008a748187000451c40b5800227e2055c001155902a60008a30814f000456540939cd60032048c45d0019021e35682e70ccd020e2b18309018a095c178408185ae014a03ec51d00f712dc0064075892a264c8be406f89f20032036c419001901a6099814d069615443b0403d807a004c5f8405f85c204f4680403d80da291c01e800d06ee327c02f8c490a6a246c33d845726de2ddc42188450f061e04482841b00de2ee41b683571fc20b646bc823900d2456c405406f80da291c037805f189200f4789800d1afa04cc48d837705c21f046fc406f958a00f45958c9f18ae3c12036c03d193e16b47824029806a00a201ec01d06ee01b45dc803d189211cc2df403d977201bc5958377007901be1bb8bb900da291c23988b70f2201bc24780751869))) (q (ReplayFast.packedGroup 6 0xd60c6816b022e3ce408a8fe1001223fc0074017803e00b40ad80e50a4a004c08b85ad0101002e00b80010c0e003c022800b0a36028c0ef400b9236004c02a80170002181c007800b02be02a408e829d0b5a1b7428e807b02e5002e00980551236005c0008607004a05dc00786b1006a0494057800b022500d6007804300d602d409d803480871ac435980630f8a212c04d8477008648a2031c2d90f2e1ba43c5872d23e63f8447f81b4808b015400b80010c0e003c30586b102322b1c012806322fa00242a9867900f2233407286791236011203cc2d900f1018e20d83a502ad015600b80010c160154563810b005a0394009808280ab246c03140478d52146c02391b70146055c63e8055087d018e009805b01fa05dc00b8001004a181c00786a9020e0c5c008815700c603b48db8f6318fa015631781cb00a9018e009805b01fa05dc08380170002009418b816b0c0e003c031807d0d75020e000860b003e056c29281170d76020606580f280c7016c0b6867b02d61ac40d681b9036634f2022c0f301aa0b6435786b304123ce4181877b0a3a138c03d4017823e0114009891b0e4600b403180e90102005c041816b01de0a74092408381061bc43c880c10f02047405a8039020d020e08c810b0a5e056a031c7230d66003c304810b022e035407980630cfa0b6403980218042139a040c55d00d10116022800f0c12004c03fc11f0e4604640728063093901e648d80f280ef055c67d855d0c060abc008858b087e362c00f83aa808b136c43d8723008a04242f0891b0026072407480170012100403b90c5041206d4079816f00d6049412289aa80ef004c48d855d0d6605f4072804d02de01dc62b860f0a46055c2fe404589b621ec391825b00ea246c00980e9008a005c1b68009216a453c104817d02dd01a609c808680cb04cc0a08169028600da02dc06500b61ae40aa8c7b04963dfc063406780b63dfc63d824f00ca1ae40a682e100f2340a032c91b027a04cc1d8806700d201fc032815f08a23e2400582b280cb0cb4032881d00160c4203fc01d06be35f48158065065a02a2034c0b506be0492033cd2d000219ac09e81330762007406c800f0c0e016c63d82390aaa341c03385230c81019e32384e1263d019602c835f018500b600f802c8067019c0ad402d8d5a00cc016917d123641ec113402d802601a40198065005a157445986ad065a069469381e705be002407a80cd00fe002c7c4812518de148c65887d880ff020403f8077023a04a430784510a4606cc1868cfa810302d403f80ee80d300cc032855d005a22cc356815b0a46004c08b85ad01e60b7c29e4065a42201940008009003a01a40b0819d02b501a61968d272422000400481e700d20204000860b0012154c00e85c5025d0206012811880d3154c027860b01aa171c2be87ed0f2e0cc4033c8b9022d019619881a48067349c00786ad11660b84019806500020cb400981a5003a079c6778181021901968148de50ab6196c6a0403380260cb40d2800900ca03d4066891b034a01940078611014a00ca032c00f003a0d1c0c78f2080af0344007404f803a0fc201ac5050a460d5c05c89470063191c67e40218412002200fc10900370ec400f80bd0012006c0ff8d26803f0ec40f180f7013e008428d86ad05c20bdc0c2804f00ae484464e81230101006e0418067011a18dc1d8801b03c60194000860b0cd6007c0188035014209641fa81030266106c03480bf0f9e0d743f386d301a5020e72683b10036078c041845b0c5e36bc0e5845f01160b72041c3b103c6020c2b580a104b205240ae40838762078c04181210036117c19d86610cca027c06d8167024d020e1d8801b03c6020c1a1917d04b210a419d8d771fd102fe2838d7280cb0ec408781e31c9a0424000808d0a461af448d80f32452211442487f30fbe152c0d58fe90422019407f860f0c3e00242cc80d480cf0ec408c80ab021202f402080010012019c009815e817b0ec407b81e2811b052c046401b828e006a046c13f0222023405e80bf0aee03aa088c3b103c60444894835306a2198c8e34111827e05fc09f814501d6066c0884145827e031c10a819921f200320a0c14502a605a2023c50502ee011a09ec05b0d7103ae0a5813f02e1037e09e806e809345f41a1837900923dda066c0090b8a061c07a408782ae0044066816900de00c48ac402d84ee00b2019c1cd034a03cc03b8124805b0b848e88033005a065c0aa80c68067157409c8087008a474401980eb0282055406f414182720d4c0ea8257006e031c0a9906b02c903ae09c91d1028216240dd88d504ae031c0aa814f02c900ce2ae8139010e47440194017839a005a019c14d00661ae4075826a810f1a3404341a190321f2c2128d0d0cf2106c8be800882f714940bd8e8880a710240294195881a014a0c8c40f00a5062e20980528313102c02941878b9a014a0c0c5d300a505f61f4805282f7131402941778996014a0bac4dd0a71003627d800c82e313f4006416989fe00320b2c5010019055e215800c82ab05540064153885a00320a8c4270019053e299800c829b055c006414b82a200320a2c4690019050e235800c827f1454006413d8a22003209cc463001904b6355800c824f14642da409d8b8e0272090c569042d011602282b6823f073408441118a76) (q (ReplayFast.packedGroup 6 0xc727800b032a014c0c8911f224618e401f84d700020214056400b8012163c10e8007000a002c20090e70c560052004c009000b004c002836c80130014000800d010a0024062800f223e135c00880010006393c0e685bd0802446c029911901c610e4218815902e1003e0018013001a472425e8130801b000400691211e1e0042006c0012442198c32c8665001204fc17c812d0a3a01bc006822b223200ec7b8804b0a3a058c0078d5722aa3f0406b80f124e6446c38e869c801f000491086590cca135c4b884b080173c3c0004009818a05d42919121002648441b640038006329a002d2230001000e19a8001800a0e44002832d0006148c30a8009002e246c3ed800100b60db48e991508003246c00d80030a46005c00081a5001e182c005400f802e056c08b85ad01e5002e002832d0a7e000c291801b003a0004335931e8007005c00d801d000a145c000832d025a02440058067034a246c4598d270392079c45082a100063a3401b86550d1e107404a8c7b0616003c15a8cef0b82398a005c0010cd6006c00e8017034e0064007860710261fa42aa80050a2e0cb448d819f0a7e009c0c08025263e247c04481050015006600c80048037001428b8001065a007c010818f001e155400d812d012236bc82d83bd079a3fb448d83d11aea079c15080030afe1a3c3f1802323364dbc072401b800a0cb40c7801700360634000866b123614fc6f74021803e001400c8005065a148c30a801b0012005c12d807521d64542004c029004200040028fed001200ac016891b01e6286c17b82d9000a0cb4072866b0cf64dbc3288137108612444c3800e805b007c010402b8052008400d810b003f01440024009801200840be800500360cb407280090002001419680dd0b8e005c48d85df003d00a6010801b0002005c002832d005200240be805902da093406e4029800a008413283d11fda14641ee891b14360bdc15080230cba3274106402383ce000413280050036146400b832d1b5e416c7c5921b083a0f941de84371f86180c099800f0e4e1f8c8cd9333016e017c0dc4021802e0084000866b0046063c01481170ae2056a014c0210046063c00780010aaa005c0d2801d0cd6067c013c181012d008e00b81a5000a0074000832d004e008c014800902fa1b4c06e40298002182c335917d0836055c2918e75006246d2011c005065a0394011817d0cf61f64004919b22fa1b142918156804f1fac3ef87e7002e069400e80010cd622bc011c005002e0cb408b80e502f6056a010c021031200040c08023000a0cb406e4023803a16aa010c021002e016c002851712360db408d8c9c8043005c02d81a7003a0f7401080230011009600280910a2e19ac03681690a3a055c98f8607001d008e000891b026a0bdc0f38cef0092003a010c01700b60014196858f02fa246c064801f81660db4794816e8033145c196809102ae04ac0ab809101bd005e2f380048023031429d400b8a4a0392002c013002e016c3918347000a05ac008801d034e03b400587368023005c02d800501fa146c020801100b61a8c24e816d0272028c07d891b020e006401481830cfa07dc01e803702a201bc0bb8fe48023016c28d80a31236041c0308182800b246c00b805b0e46001400881a7068e002c00e88190f960d1c00580a70072193405a4011802e001439183470002002c008815f024a114429182d90c9a19f47ae85550042003a008c0410016146c1ab802a800b005c39183470002002c020801102be05e41ab80a70356206428d93331236001408e40118cda005c020800b0ada007c48d8021100a20644219333004646ec15c80990bc200440358157070644140f881f700c9008e09280af2451008600b805b008e069a00fc025001e19b400b8041025a016c005891b003e201402b894f0ef61e440f3802105ee199432c8026803f016c00785550cda04b40d383570a3602ec06981250cfa0b6404e80b10012013409c8689004e079c0f881f70e4e1f8c8cd87792452007c1824021833e089411793a1024a19f484d401f8a3a03e40498100802f01540058041002e0464336880510321e444219333123603cc914936f00663c5c28e80e50a36007c09c810b12da003200bc01700aa002c01080ab0046246c06740238cda003c435802301cd008601680170082002c12a866d068e008448d811c804300bc0398192802f010401680550016005c08c80ab006a18fc32183470212246c03880e90042047201ac0ab0016095200bc04100aa002c336805d0082002c02a866d10321f2c0048679006a010c00081090aba005c03f842500d1010e2b68042806b0024020800b00aa19b44028791005a00d4021c001004a246c0db825c806b042407a8071243100b602a800b022e057c33680430002010441887d3005a3b2400486791e46003c2ae842500ed00b6336805510324ccc41887c3100a1dec06983bd123605dc092901f006a00b4026404381a6057c08b8055001607ac031800f0aaa010c012804e80870154031800f008a023c08b804302d608f406981eb0016146c020800f10e6015c20d8fd680c7057c33680d3022e01540058041033a002402ed17d0ac606840ab4043808601560d2801f0319011608b80d303d6057c005804302d608f413f87690fce0094393404382be002c016805d00b1) (ReplayFast.packedGroup 1 0x419a80011faa000401d8001000a000c727800722361004004911903160382004c005000e470c88d40078002002410e8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42265 : (runProg 6 (evenMask 217) (s42265,get4 s42265 0) p42265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h48 h63 h64 h74 h76 h84 h90 h94 h102 h104 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42265 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R Z7333 u28 28),(R u1 Z4 1)⟩,⟨Z917,Z4970,Z917,Z917⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5668 u100 100),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2769 u118 118),Z6781,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4108,Z7540,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1102,(R Z5111 u84 84),Z1102,Z1102⟩,⟨(R (R Z2185 u74 74) u122 122),Z6008,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z3034 57),Z6870,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4352,(R Z7701 u31 31),(R Z518 u12 12)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5249 u100 100),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2347,Z6308,Z2347,Z2347⟩,⟨Z3378,(R (R Z6992 u28 28) u31 31),Z3378,Z3378⟩⟩,⟨⟨(R Z702 u94 94),Z4602,Z7849,(R Z702 u94 94)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5512,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2586,Z6604,Z2586,Z2586⟩,⟨Z3589,(R Z7146 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,Z7377,(R u65 Z23 65)⟩,⟨Z971,(R Z4996 u100 100),Z971,Z971⟩,⟨(R Z1894 u38 38),(R Z5703 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 Z2855 120),Z6807,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4154 u84 84),(R (R Z7588 u28 28) u31 31),(R u102 Z292 102)⟩,⟨(R u7 Z1148 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2221,Z6072,Z2221,Z2221⟩,⟨(R Z3118 u122 122),(R Z6893 u74 74),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z590 76),Z4403,(R (R Z7738 u28 28) u31 31),(R u76 Z590 76)⟩,⟨Z1392,Z5286,Z1392,Z1392⟩,⟨(R u48 Z2403 48),Z6396,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,Z7023,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4674,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5546,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z6716,Z2645,Z2645⟩,⟨Z3641,Z7182,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7428,(R u1 Z39 1)⟩,⟨Z1038,Z5034,Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z5792,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2936 57),(R Z6829 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4196,Z7611,(R u71 Z327 71)⟩,⟨Z1193,(R Z5178 u84 84),Z1193,Z1193⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6925,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z620,Z4456,(R Z7763 u28 28),Z620⟩,⟨(R (R Z1471 u31 31) u61 61),Z5433,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u48 Z2458 48),Z6464,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3479,(R (R Z7073 u31 31) u74 74),Z3479,Z3479⟩⟩,⟨⟨Z811,(R (R Z4909 u84 84) u100 100),Z811,Z811⟩,⟨Z1720,(R Z5588 u100 100),Z1720,Z1720⟩,⟨Z2666,(R Z6737 u74 74),Z2666,Z2666⟩,⟨Z3710,(R (R Z7248 u28 28) u31 31),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4072,Z7472,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z5069 u84 84),Z1074,Z1074⟩,⟨(R u121 Z2119 121),Z5864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z6850 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4239,(R Z7650 u28 28),(R u65 Z424 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5223 u100 100),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2306,Z6244,Z2306,Z2306⟩,⟨Z3326,(R Z6961 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z4508 u100 100),(R Z7793 u31 31),Z651⟩,⟨(R u62 Z1520 62),Z5469,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2542 121),(R (R Z6536 u28 28) u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7110 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z854 65),Z4932,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,Z5621,Z1767,Z1767⟩,⟨Z2719,Z6757,Z2719,Z2719⟩,⟨Z3763,(R Z7297 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3821,Z7340,(R u1 Z10 1)⟩,⟨Z926,Z4977,Z926,Z926⟩,⟨Z1822,(R Z5675 u100 100),Z1822,Z1822⟩,⟨(R u62 Z2781 62),Z6786,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4123 u84 84),(R Z7568 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5118 u84 84),Z1114,Z1114⟩,⟨Z2194,Z6028,Z2194,Z2194⟩,⟨(R u121 Z3058 121),Z6879,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4364,Z7712,(R u76 Z526 76)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5254 u100 100),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 Z2358 62),Z6324,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,(R Z6999 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z4615,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1639,Z5517,Z1639,Z1639⟩,⟨(R Z2610 u122 122),Z6644,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3595,(R Z7152 u74 74),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z7398,(R u65 Z27 65)⟩,⟨Z977,Z5012,Z977,Z977⟩,⟨(R u102 Z1903 102),Z5759,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2909 120),Z6811,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4165 u84 84),(R Z7593 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5152 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2230,Z6088,Z2230,Z2230⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6898 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),Z4416,(R Z7744 u28 28),(R u76 (R Z594 u74 74) 76)⟩,⟨(R u90 Z1424 90),Z5299,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6412 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3443,Z7034,Z3443,Z3443⟩⟩,⟨⟨Z754,Z4688,Z754,Z754⟩,⟨(R u1 Z1677 1),Z5554,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,(R Z6722 u31 31),Z2649,Z2649⟩,⟨Z3647,Z7200,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,Z7438,(R u1 Z43 1)⟩,⟨Z1049,Z5047,Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z5805,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z6833,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4203,Z7619,(R u7 Z335 7)⟩,⟨Z1203,(R Z5185 u84 84),Z1203,Z1203⟩,⟨Z2250,Z6188,Z2250,Z2250⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6933,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z628,(R Z4474 u100 100),(R Z7770 u31 31),Z628⟩,⟨Z1485,Z5438,Z1485,Z1485⟩,⟨(R (R u48 Z2477 48) u64 64),Z6484,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3500,(R Z7080 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z825 1),(R Z4915 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1734 u38 38),(R Z5593 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2674,(R Z6742 u74 74),Z2674,Z2674⟩,⟨Z3722,(R Z7254 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4086,(R Z7491 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1078,(R (R Z5090 u84 84) u100 100),Z1078,Z1078⟩,⟨(R u121 Z2126 121),(R Z5960 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6855 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4315,Z7672,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5229,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u61 61),(R Z6256 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3339,Z6965,Z3339,Z3339⟩⟩,⟨⟨Z655,Z4560,Z7801,Z655⟩,⟨Z1591,Z5476,Z1591,Z1591⟩,⟨(R u121 Z2550 121),(R Z6560 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3530,(R Z7120 u74 74),Z3530,Z3530⟩⟩,⟨⟨Z868,Z4953,Z868,Z868⟩,⟨Z1773,Z5628,Z1773,Z1773⟩,⟨Z2726,Z6762,Z2726,Z2726⟩,⟨Z3780,Z7303,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R Z7355 u28 28),(R u1 Z15 1)⟩,⟨Z941,Z4983,Z941,Z941⟩,⟨Z1832,(R Z5682 u100 100),Z1832,Z1832⟩,⟨(R u63 Z2836 63),Z6792,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z258,(R Z4135 u84 84),Z7575,Z258⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5123 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2204,Z6044,Z2204,Z2204⟩,⟨Z3071,(R Z6885 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z545,(R Z4376 u100 100),Z7720,Z545⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6348,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7006 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),Z4628,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R Z5524 u100 100),Z1649,Z1649⟩,⟨Z2619,Z6664,Z2619,Z2619⟩,⟨Z3615,(R Z7159 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,Z7405,(R u65 Z31 65)⟩,⟨Z986,Z5019,Z986,Z986⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5766,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u120 Z2913 120),Z6816,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4170 u84 84),(R Z7598 u31 31),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5159 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2236,(R Z6108 u74 74),Z2236,Z2236⟩,⟨(R u62 Z3191 62),Z6909,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R Z4424 u100 100),(R Z7748 u28 28),(R u76 (R Z598 u74 74) 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5418,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u63 Z2417 63),Z6425,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3451,(R Z7047 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z772,Z4703,Z772,Z772⟩,⟨(R u65 Z1694 65),Z5561,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6727,Z2658,Z2658⟩,⟨Z3661,Z7219,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u84 84),(R Z7451 u28 28),(R u65 Z65 65)⟩,⟨Z1056,(R Z5059 u84 84),Z1056,Z1056⟩,⟨(R u57 Z2089 57),Z5823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6840 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4215,Z7628,(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),(R Z5210 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2259 48),Z6204,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3318,Z6939,Z3318,Z3318⟩⟩,⟨⟨Z635,(R Z4490 u100 100),(R Z7779 u31 31),Z635⟩,⟨(R Z1497 u94 94),(R Z5445 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2507,(R Z6500 u31 31),Z2507,Z2507⟩,⟨Z3506,(R (R Z7097 u28 28) u74 74),Z3506,Z3506⟩⟩,⟨⟨Z833,Z4922,Z833,Z833⟩,⟨Z1746,Z5609,Z1746,Z1746⟩,⟨Z2681,(R Z6747 u74 74),Z2681,Z2681⟩,⟨Z3738,Z7265,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4092,(R Z7512 u28 28),(R Z162 u12 12)⟩,⟨Z1083,(R Z5097 u84 84),Z1083,Z1083⟩,⟨Z2145,Z5976,Z2145,Z2145⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6860,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4322 u100 100),(R (R Z7688 u28 28) u31 31),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1316 90),Z5237,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2325,Z6272,Z2325,Z2325⟩,⟨Z3353,(R Z6973 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z664,Z4571,Z7820,Z664⟩,⟨(R Z1603 u127 127),Z5484,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2563,(R Z6576 u31 31),Z2563,Z2563⟩,⟨Z3546,(R (R (R Z7128 u28 28) u31 31) u74 74),Z3546,Z3546⟩⟩,⟨⟨(R u90 Z895 90),Z4958,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1787,Z5641,Z1787,Z1787⟩,⟨(R Z2740 u61 61),(R Z6769 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3786,Z7320,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R Z7364 u31 31),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4989,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1839 u40 40),(R Z5694 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 Z2842 63),Z6799,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4142 u84 84) u100 100),Z7580,(R Z271 u38 38)⟩,⟨(R u7 Z1135 7),(R (R Z5130 u84 84) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z6056,Z2210,Z2210⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6889 u74 74),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4391,(R (R Z7733 u28 28) u31 31),(R u76 Z580 76)⟩,⟨Z1386,Z5277,Z1386,Z1386⟩,⟨(R u126 Z2393 126),(R Z6364 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3420,Z7016,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z739 71),Z4636,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u94 94),(R Z5530 u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2635,Z6708,Z2635,Z2635⟩,⟨Z3620,(R Z7170 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z7416,Z35⟩,⟨Z1023,Z5027,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5781,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z6820 u31 31),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4176 u84 84),(R Z7603 u31 31),(R u7 Z316 7)⟩,⟨Z1182,(R Z5166 u84 84),Z1182,Z1182⟩,⟨Z2240,(R Z6144 u74 74),Z2240,Z2240⟩,⟨(R u126 Z3195 126),Z6919,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z606,Z4448,(R Z7753 u28 28),Z606⟩,⟨Z1447,Z5425,Z1447,Z1447⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z6448,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,⟨Z3469,(R Z7060 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z787,(R Z4904 u84 84),Z787,Z787⟩,⟨(R u65 Z1701 65),Z5575,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,(R Z6731 u74 74),Z2662,Z2662⟩,⟨Z3668,Z7232,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z4064,Z7461,Z88⟩,⟨Z1067,(R Z5064 u84 84),Z1067,Z1067⟩,⟨(R u57 Z2100 57),Z5830,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2957 121),(R Z6845 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4224,(R Z7644 u28 28),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5217,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),Z6228,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3322,Z6948,Z3322,Z3322⟩⟩,⟨⟨Z646,(R Z4496 u100 100),(R Z7785 u31 31),Z646⟩,⟨(R u62 Z1509 62),(R Z5450 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2521 57),Z6524,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3517,(R Z7104 u74 74),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z847 65),Z4927,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5615,Z1758,Z1758⟩,⟨(R u120 Z2693 120),Z6752,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3758,Z7276,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4102,(R Z7523 u28 28),(R Z166 u12 12)⟩,⟨Z1092,(R (R Z5103 u84 84) u100 100),Z1092,Z1092⟩,⟨Z2159,(R Z5992 u28 28),Z2159,Z2159⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6865,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,Z4336,(R Z7693 u28 28),Z493⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5242,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2342,Z6292,Z2342,Z2342⟩,⟨Z3372,Z6985,Z3372,Z3372⟩⟩,⟨⟨Z687,Z4584,Z7832,Z687⟩,⟨Z1620,Z5501,Z1620,Z1620⟩,⟨Z2581,(R Z6589 u31 31),Z2581,Z2581⟩,⟨Z3572,(R (R Z7135 u28 28) u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u90 Z908 90),Z4964,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1791,(R Z5663 u100 100),Z1791,Z1791⟩,⟨Z2761,Z6773,Z2761,Z2761⟩,⟨Z3800,Z7325,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R Z7334 u31 31),(R u1 Z5 1)⟩,⟨Z918,Z4971,Z918,Z918⟩,⟨(R Z1817 u103 103),(R Z5670 u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2770 u118 118),Z6782,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4114,Z7546,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5113 u84 84),Z1103,Z1103⟩,⟨(R (R Z2187 u74 74) u122 122),Z6016,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z3046 121),Z6871,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,Z4355,(R Z7703 u31 31),Z519⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5250 u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2348,(R Z6312 u28 28),Z2348,Z2348⟩,⟨Z3382,(R Z6994 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4603,Z7851,(R (R Z703 u74 74) u94 94)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5513,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2602,Z6616,Z2602,Z2602⟩,⟨Z3591,(R Z7148 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,Z7385,(R u65 Z24 65)⟩,⟨Z973,(R Z4997 u100 100),Z973,Z973⟩,⟨(R Z1895 u38 38),Z5755,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u120 Z2858 120),(R Z6808 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4156 u84 84),(R Z7589 u28 28),(R u102 Z293 102)⟩,⟨(R u71 Z1158 71),(R Z5148 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,Z6076,Z2222,Z2222⟩,⟨(R Z3119 u122 122),(R Z6894 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z591 76),Z4404,(R (R Z7739 u28 28) u31 31),(R u76 Z591 76)⟩,⟨Z1393,Z5287,Z1393,Z1393⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6400,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3428,Z7024,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),Z4675,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5547,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,Z6718,Z2646,Z2646⟩,⟨Z3642,Z7194,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z7432,(R u1 Z40 1)⟩,⟨Z1041,Z5042,Z1041,Z1041⟩,⟨(R u7 Z1992 7),Z5794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2937 57),(R Z6830 u31 31),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4197,Z7612,(R u71 Z328 71)⟩,⟨Z1194,(R Z5179 u84 84),Z1194,Z1194⟩,⟨Z2245,Z6176,Z2245,Z2245⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z6926,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,Z4461,(R Z7767 u28 28),Z621⟩,⟨(R Z1472 u61 61),Z5434,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u48 Z2461 48),Z6468,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3489,(R Z7075 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R Z4911 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z5589 u100 100),Z1726,Z1726⟩,⟨Z2668,(R (R Z6738 u28 28) u74 74),Z2668,Z2668⟩,⟨Z3713,(R Z7250 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4076 u100 100),Z7475,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,(R Z5071 u84 84),Z1075,Z1075⟩,⟨(R u121 Z2121 121),Z5886,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),(R Z6852 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4240,(R Z7654 u31 31),(R u65 Z427 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5225,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2308,Z6245,Z2308,Z2308⟩,⟨Z3328,(R Z6962 u31 31),Z3328,Z3328⟩⟩,⟨⟨Z652,Z4554,(R Z7795 u31 31),Z652⟩,⟨Z1581,Z5471,Z1581,Z1581⟩,⟨(R u121 Z2544 121),(R Z6544 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3525,(R Z7112 u74 74),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z856 65),Z4933,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1768,Z5623,Z1768,Z1768⟩,⟨Z2722,Z6758,Z2722,Z2722⟩,⟨Z3775,(R Z7298 u31 31),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,Z7347,(R u1 Z12 1)⟩,⟨Z928,(R Z4979 u100 100),Z928,Z928⟩,⟨Z1826,(R Z5676 u100 100),Z1826,Z1826⟩,⟨(R u62 Z2790 62),Z6787,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4124 u84 84),(R Z7569 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5119 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2196,(R Z6032 u74 74),Z2196,Z2196⟩,⟨(R u121 Z3059 121),Z6881,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4371,Z7714,(R u76 Z529 76)⟩,⟨Z1372,(R Z5256 u100 100),Z1372,Z1372⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6328,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3388,(R Z7002 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4616,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z5519,Z1640,Z1640⟩,⟨(R (R Z2611 u118 118) u122 122),Z6648,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3596,(R Z7154 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z7399,(R u65 Z28 65)⟩,⟨Z980,Z5013,Z980,Z980⟩,⟨(R u102 Z1905 102),Z5762,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6812,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4166 u84 84),(R Z7594 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5153 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2232,Z6092,Z2232,Z2232⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6899 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),(R Z4421 u100 100),(R Z7745 u28 28),(R u76 (R Z595 u74 74) 76)⟩,⟨(R u76 Z1426 76),Z5301,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2412,(R Z6416 u31 31),Z2412,Z2412⟩,⟨Z3445,(R (R Z7043 u28 28) u74 74),Z3445,Z3445⟩⟩,⟨⟨Z758,Z4695,Z758,Z758⟩,⟨(R u1 Z1678 1),Z5555,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2651,Z6723,Z2651,Z2651⟩,⟨Z3649,Z7209,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,Z7442,(R u1 Z44 1)⟩,⟨Z1051,Z5049,Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z5807,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6835,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4204,Z7620,(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),(R Z5188 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u48 Z2253 48),Z6192,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u126 Z3303 126),Z6935,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z629,(R Z4478 u100 100),(R Z7772 u31 31),Z629⟩,⟨Z1487,Z5439,Z1487,Z1487⟩,⟨(R (R u48 (R Z2478 u40 40) 48) u64 64),Z6488,(R (R u48 (R Z2478 u40 40) 48) u64 64),(R (R u48 (R Z2478 u40 40) 48) u64 64)⟩,⟨Z3501,(R Z7089 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),(R Z4916 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1737 u38 38),(R Z5594 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2675,(R Z6744 u74 74),Z2675,Z2675⟩,⟨Z3733,(R Z7255 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4088,Z7495,Z141⟩,⟨Z1079,(R Z5092 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z5964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6856,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z436 u74 74),Z4316,Z7675,(R Z436 u74 74)⟩,⟨(R u121 Z1277 121),Z5231,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u61 61),(R Z6260 u31 31),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3341,Z6968,Z3341,Z3341⟩⟩,⟨⟨Z656,Z4567,Z7802,Z656⟩,⟨Z1600,Z5477,Z1600,Z1600⟩,⟨(R u121 Z2551 121),(R Z6564 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R Z7121 u74 74),Z3531,Z3531⟩⟩,⟨⟨Z877,(R Z4954 u100 100),Z877,Z877⟩,⟨Z1776,Z5630,Z1776,Z1776⟩,⟨Z2729,Z6764,Z2729,Z2729⟩,⟨Z3782,Z7305,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨Z942,Z4985,Z942,Z942⟩,⟨Z1833,(R Z5683 u100 100),Z1833,Z1833⟩,⟨Z2837,Z6793,Z2837,Z2837⟩⟩,⟨⟨Z268,(R Z4136 u84 84),Z7577,Z268⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5125 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2207,Z6048,Z2207,Z2207⟩,⟨(R Z3092 u64 64),(R Z6886 u74 74),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z4383,Z7721,(R u76 Z577 76)⟩,⟨Z1378,Z5272,Z1378,Z1378⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6352,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3415,Z7009,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),Z4630,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1651,(R Z5526 u100 100),Z1651,Z1651⟩,⟨Z2620,Z6668,Z2620,Z2620⟩,⟨Z3616,(R Z7160 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,Z7412,(R u65 Z32 65)⟩,⟨Z989,Z5023,Z989,Z989⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5775,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6817,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4172 u84 84),(R Z7599 u31 31),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),(R Z5160 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2237,(R Z6112 u74 74),Z2237,Z2237⟩,⟨(R u62 Z3192 62),Z6910,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z599,Z4437,(R Z7750 u28 28),Z599⟩,⟨(R u90 Z1433 90),(R Z5419 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2440,Z6428,Z2440,Z2440⟩,⟨Z3452,(R Z7051 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u48 Z774 48),Z4704,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u65 Z1695 65),Z5562,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z6728,Z2659,Z2659⟩,⟨Z3663,Z7220,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R Z7454 u31 31),(R u65 Z67 65)⟩,⟨Z1058,(R Z5060 u84 84),Z1058,Z1058⟩,⟨(R u57 Z2091 57),Z5824,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2954 121),(R Z6841 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4216,(R Z7633 u28 28),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),Z5212,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2271,Z6208,Z2271,Z2271⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨Z637,(R Z4492 u100 100),(R Z7780 u31 31),Z637⟩,⟨(R Z1498 u94 94),(R Z5446 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2509 57),Z6504,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3510,(R Z7099 u74 74),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z840 65),Z4923,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1755 102),Z5611,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2682,Z6748,Z2682,Z2682⟩,⟨Z3739,Z7266,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4098,Z7516,(R Z163 u12 12)⟩,⟨Z1084,(R Z5098 u84 84),Z1084,Z1084⟩,⟨Z2147,Z5980,Z2147,Z2147⟩,⟨(R u57 Z3020 57),Z6861,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4324 u100 100),(R Z7689 u28 28),(R Z462 u12 12)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5238,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2334,Z6281,Z2334,Z2334⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨Z675,Z4574,Z7821,Z675⟩,⟨(R Z1604 u127 127),Z5486,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2566,(R Z6577 u31 31),Z2566,Z2566⟩,⟨Z3547,(R (R Z7130 u28 28) u74 74),Z3547,Z3547⟩⟩,⟨⟨Z897,Z4960,Z897,Z897⟩,⟨Z1788,Z5643,Z1788,Z1788⟩,⟨(R Z2741 u61 61),(R Z6770 u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3787,(R Z7322 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R Z7366 u31 31),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z4992 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R Z5696 u100 100),Z1871,Z1871⟩,⟨(R u63 Z2843 63),Z6800,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4144 u84 84) u100 100),Z7582,(R Z272 u38 38)⟩,⟨(R u7 Z1139 7),(R (R Z5132 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2213,Z6060,Z2213,Z2213⟩,⟨Z3114,(R Z6890 u74 74),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z581 76),Z4392,(R (R Z7734 u28 28) u31 31),(R u76 Z581 76)⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6368 u31 31),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3422,Z7018,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),Z4642,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1656 u94 94),Z5542,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2637,(R Z6713 u74 74),Z2637,Z2637⟩,⟨Z3632,(R Z7172 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z7417,(R u1 Z36 1)⟩,⟨Z1028,Z5030,Z1028,Z1028⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5784,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6822,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),Z7605,(R u7 Z317 7)⟩,⟨Z1183,(R Z5167 u84 84),Z1183,Z1183⟩,⟨Z2241,(R Z6148 u74 74),Z2241,Z2241⟩,⟨(R u126 Z3198 126),Z6920,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z609,Z4451,(R Z7755 u28 28),Z609⟩,⟨Z1464,Z5427,Z1464,Z1464⟩,⟨(R (R (R Z2452 u103 103) u112 112) u127 127),Z6452,(R (R (R Z2452 u103 103) u112 112) u127 127),(R (R (R Z2452 u103 103) u112 112) u127 127)⟩,⟨Z3470,(R Z7062 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z790 76),(R Z4906 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1706,Z5577,Z1706,Z1706⟩,⟨Z2663,(R Z6732 u74 74),Z2663,Z2663⟩,⟨Z3670,Z7240,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,Z7462,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5065 u84 84),Z1070,Z1070⟩,⟨(R u121 Z2112 121),Z5833,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2958 121),(R Z6846 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4233,(R Z7646 u28 28),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),Z5218,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6232,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3323,Z6953,Z3323,Z3323⟩⟩,⟨⟨Z647,(R Z4498 u100 100),(R Z7786 u31 31),Z647⟩,⟨(R u62 Z1510 62),(R Z5452 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2535 121),Z6528,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7105 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z849 65),Z4928,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1762 u100 100),Z5617,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u120 Z2697 120),(R Z6754 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3759,Z7288,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4103,(R Z7525 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1097,(R Z5105 u84 84),Z1097,Z1097⟩,⟨Z2162,(R Z5996 u31 31),Z2162,Z2162⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6866,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z514 u12 12),Z4340,(R Z7695 u28 28),(R Z514 u12 12)⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨Z2344,Z6296,Z2344,Z2344⟩,⟨Z3373,Z6986,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4590,Z7837,Z693⟩,⟨(R (R Z1627 u28 28) u31 31),Z5504,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨Z2582,(R Z6592 u31 31),Z2582,Z2582⟩,⟨Z3574,(R (R Z7139 u31 31) u74 74),Z3574,Z3574⟩⟩,⟨⟨Z909,Z4966,Z909,Z909⟩,⟨Z1805,(R Z5664 u100 100),Z1805,Z1805⟩,⟨Z2764,Z6776,Z2764,Z2764⟩,⟨Z3801,Z7326,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,Z7337,(R u1 Z6 1)⟩,⟨Z919,Z4973,Z919,Z919⟩,⟨Z1820,(R Z5672 u100 100),Z1820,Z1820⟩,⟨Z2771,(R Z6784 u31 31),Z2771,Z2771⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4115,Z7554,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5115 u84 84) u100 100),Z1105,Z1105⟩,⟨(R (R Z2188 u74 74) u122 122),Z6020,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z3047 121),Z6872,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z520 76),Z4356,Z7706,(R u76 Z520 76)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5252 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6316 u31 31),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4604,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1637,Z5515,Z1637,Z1637⟩,⟨(R (R Z2607 u118 118) u122 122),Z6620,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3593,(R Z7150 u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,Z7386,(R u65 Z25 65)⟩,⟨Z974,(R Z4998 u100 100),Z974,Z974⟩,⟨Z1897,Z5756,Z1897,Z1897⟩,⟨Z2864,(R Z6809 u31 31),Z2864,Z2864⟩⟩,⟨⟨(R Z294 u72 72),(R Z4159 u84 84),(R Z7590 u28 28),(R Z294 u72 72)⟩,⟨(R u71 Z1161 71),(R Z5149 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z6077,Z2224,Z2224⟩,⟨(R Z3120 u122 122),(R Z6895 u74 74),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4408,(R (R Z7740 u28 28) u31 31),(R u76 Z592 76)⟩,⟨(R u90 Z1421 90),Z5288,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6404,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3430,Z7025,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z4676,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1668 1),Z5549,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,Z6720,Z2647,Z2647⟩,⟨Z3644,Z7195,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,Z7436,(R u1 Z41 1)⟩,⟨Z1044,Z5043,Z1044,Z1044⟩,⟨(R u7 Z1993 7),Z5802,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6831,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4199,Z7614,(R u71 Z330 71)⟩,⟨Z1196,(R Z5181 u84 84),Z1196,Z1196⟩,⟨(R u48 Z2247 48),Z6180,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6928,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,Z4463,(R Z7768 u28 28),Z625⟩,⟨(R (R Z1473 u31 31) u61 61),Z5435,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u48 Z2467 48),Z6472,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3491,(R Z7076 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),(R Z4912 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1727,(R Z5590 u100 100),Z1727,Z1727⟩,⟨Z2669,(R Z6740 u74 74),Z2669,Z2669⟩,⟨Z3715,(R Z7251 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4082,Z7477,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5088 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5918 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),(R Z6853 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4247,(R Z7656 u31 31),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5226,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3333,Z6963,Z3333,Z3333⟩⟩,⟨⟨Z653,Z4556,Z7797,Z653⟩,⟨Z1582,Z5473,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z6545 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R Z7116 u74 74),Z3527,Z3527⟩⟩,⟨⟨Z859,Z4935,Z859,Z859⟩,⟨Z1770,Z5626,Z1770,Z1770⟩,⟨Z2723,Z6760,Z2723,Z2723⟩,⟨Z3776,Z7300,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,Z7349,(R u1 Z13 1)⟩,⟨Z938,Z4981,Z938,Z938⟩,⟨Z1827,(R Z5678 u100 100),Z1827,Z1827⟩,⟨(R (R Z2795 u38 38) u56 56),Z6790,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4131 u84 84),Z7571,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5121 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2198,Z6036,Z2198,Z2198⟩,⟨(R u121 Z3060 121),Z6883,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z532,Z4372,Z7716,Z532⟩,⟨Z1373,Z5268,Z1373,Z1373⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6340,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3390,(R Z7003 u31 31),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4626,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1641,(R Z5522 u100 100),Z1641,Z1641⟩,⟨(R (R Z2612 u118 118) u122 122),Z6652,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3613,(R Z7156 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z7400,(R u65 Z29 65)⟩,⟨Z982,Z5015,Z982,Z982⟩,⟨Z1914,Z5763,Z1914,Z1914⟩,⟨(R u120 Z2911 120),Z6814,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4167 u84 84),(R Z7595 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5155 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,Z6096,Z2233,Z2233⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6900 u74 74),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),(R Z4422 u100 100),(R Z7746 u28 28),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1427,Z5305,Z1427,Z1427⟩,⟨(R u63 Z2413 63),Z6420,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3446,(R Z7045 u74 74),Z3446,Z3446⟩⟩,⟨⟨Z761,Z4696,Z761,Z761⟩,⟨(R u65 Z1689 65),Z5557,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6724,Z2655,Z2655⟩,⟨Z3651,(R Z7217 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3898,(R Z7446 u28 28),(R u65 Z62 65)⟩,⟨Z1053,Z5052,Z1053,Z1053⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z6837,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4206 u100 100),Z7621,(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),Z5208,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 Z2254 48),(R Z6196 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6936 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z631,(R Z4482 u100 100),(R Z7776 u31 31),Z631⟩,⟨(R Z1495 u94 94),Z5441,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6492,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3503,(R Z7095 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z828 1),(R Z4917 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1743 102),(R Z5596 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2676,(R Z6745 u74 74),Z2676,Z2676⟩,⟨Z3735,(R Z7258 u31 31),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z157,Z4090,Z7499,Z157⟩,⟨Z1080,(R Z5094 u84 84),Z1080,Z1080⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6857,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z447,Z4319,Z7676,Z447⟩,⟨(R u121 Z1279 121),Z5233,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2320 u61 61),Z6264,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩,⟨⟨Z657,Z4568,Z7813,Z657⟩,⟨(R Z1601 u127 127),Z5479,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2560,(R Z6568 u28 28),Z2560,Z2560⟩,⟨Z3534,(R Z7122 u74 74),Z3534,Z3534⟩⟩,⟨⟨(R Z885 u26 26),Z4956,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1777,Z5638,Z1777,Z1777⟩,⟨Z2731,Z6766,Z2731,Z2731⟩,⟨Z3783,Z7314,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R Z7358 u28 28),(R u1 Z17 1)⟩,⟨Z943,Z4986,Z943,Z943⟩,⟨Z1834,(R Z5685 u100 100),Z1834,Z1834⟩,⟨(R u63 Z2839 63),Z6795,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4139 u84 84),(R Z7578 u28 28),(R Z269 u38 38)⟩,⟨Z1129,(R (R Z5128 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2208,Z6049,Z2208,Z2208⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6887 u74 74),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4384,Z7722,(R u76 Z578 76)⟩,⟨Z1379,Z5273,Z1379,Z1379⟩,⟨(R u126 Z2384 126),Z6356,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z7010,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),Z4631,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1652,(R Z5527 u100 100),Z1652,Z1652⟩,⟨Z2623,Z6672,Z2623,Z2623⟩,⟨Z3618,(R Z7161 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨(R Z992 u28 28),Z5024,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5777,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u120 (R u104 Z2921 104) 120),Z6818,(R u120 (R u104 Z2921 104) 120),(R u120 (R u104 Z2921 104) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4173 u84 84),(R Z7601 u31 31),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5161 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2238,(R Z6120 u74 74),Z2238,Z2238⟩,⟨(R u62 Z3193 62),Z6911,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z602,Z4439,(R Z7751 u28 28),Z602⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5421,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R (R Z2448 u103 103) u112 112) u127 127),Z6440,(R (R (R Z2448 u103 103) u112 112) u127 127),(R (R (R Z2448 u103 103) u112 112) u127 127)⟩,⟨Z3456,(R (R Z7058 u28 28) u74 74),Z3456,Z3456⟩⟩,⟨⟨(R Z779 u12 12),Z4714,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),Z5564,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z6729,Z2660,Z2660⟩,⟨Z3665,Z7221,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4056,(R Z7455 u31 31),(R u65 Z68 65)⟩,⟨Z1060,(R (R Z5061 u84 84) u100 100),Z1060,Z1060⟩,⟨(R u57 Z2093 57),Z5826,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),(R Z6842 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4222,Z7637,Z387⟩,⟨(R (R Z1229 u72 72) u84 84),Z5214,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u76 Z2272 76),Z6212,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3320,Z6942,Z3320,Z3320⟩⟩,⟨⟨Z641,(R Z4494 u100 100),(R Z7783 u31 31),Z641⟩,⟨Z1499,(R Z5448 u100 100),Z1499,Z1499⟩,⟨(R u57 Z2512 57),Z6508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z7100 u74 74),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z843 65),Z4924,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1756 102),Z5612,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2686,Z6749,Z2686,Z2686⟩,⟨Z3741,Z7268,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,Z4099,Z7520,Z164⟩,⟨Z1086,(R Z5100 u84 84),Z1086,Z1086⟩,⟨Z2151,Z5984,Z2151,Z2151⟩,⟨(R u57 Z3021 57),Z6862,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4332,(R Z7690 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5239,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2336,Z6284,Z2336,Z2336⟩,⟨Z3357,(R Z6982 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z676,Z4576,Z7822,Z676⟩,⟨(R Z1605 u127 127),Z5495,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2572,(R Z6580 u31 31),Z2572,Z2572⟩,⟨Z3548,(R (R Z7131 u28 28) u74 74),Z3548,Z3548⟩⟩,⟨⟨(R u90 Z899 90),Z4961,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1789,Z5645,Z1789,Z1789⟩,⟨(R Z2744 u61 61),Z6771,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3789,(R Z7323 u31 31),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z7370,(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R Z4993 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1885,(R Z5698 u100 100),Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6804,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z290,(R Z4150 u84 84),Z7585,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,(R Z6064 u28 28),Z2217,Z2217⟩,⟨Z3116,(R (R Z6891 u28 28) u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z582 76),Z4399,(R (R Z7735 u28 28) u31 31),(R u76 Z582 76)⟩,⟨Z1390,Z5280,Z1390,Z1390⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3424,Z7020,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z4643,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u94 94),Z5543,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2642,Z6714,Z2642,Z2642⟩,⟨Z3633,Z7180,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,Z7421,(R u1 Z37 1)⟩,⟨Z1032,Z5031,Z1032,Z1032⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5790,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u120 (R Z2926 u118 118) 120),Z6823,(R u120 (R Z2926 u118 118) 120),(R u120 (R Z2926 u118 118) 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4183 u84 84),Z7606,(R u71 Z324 71)⟩,⟨Z1184,(R Z5168 u84 84),Z1184,Z1184⟩,⟨Z2242,(R Z6160 u74 74),Z2242,Z2242⟩,⟨(R u126 Z3202 126),(R Z6922 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z615,Z4452,(R Z7756 u28 28),Z615⟩,⟨(R (R Z1469 u31 31) u61 61),Z5429,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6456 u28 28),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3471,(R Z7064 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z796 76),(R Z4907 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨Z2664,(R Z6733 u74 74),Z2664,Z2664⟩,⟨Z3707,Z7241,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,Z7466,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z5067 u84 84),Z1072,Z1072⟩,⟨(R u121 Z2115 121),Z5855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2959 121),(R Z6847 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4235,(R Z7648 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1254 57),Z5220,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z6236,Z2295,Z2295⟩,⟨Z3324,Z6959,Z3324,Z3324⟩⟩,⟨⟨Z649,(R Z4500 u100 100),(R Z7791 u31 31),Z649⟩,⟨(R u62 Z1515 62),Z5465,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2538 121),Z6529,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,(R Z7106 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z851 65),Z4929,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨(R u120 Z2703 120),(R Z6755 u31 31),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3760,Z7292,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,Z4105,(R Z7529 u28 28),Z194⟩,⟨Z1098,(R Z5107 u84 84),Z1098,Z1098⟩,⟨Z2164,Z6004,Z2164,Z2164⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6867,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4345,(R Z7696 u28 28),(R Z515 u12 12)⟩,⟨Z1355,Z5245,Z1355,Z1355⟩,⟨Z2345,Z6300,Z2345,Z2345⟩,⟨Z3375,Z6989,Z3375,Z3375⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4591,Z7838,(R (R Z699 u74 74) u94 94)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5509 u100 100),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2584,(R Z6596 u31 31),Z2584,Z2584⟩,⟨Z3575,(R (R Z7141 u31 31) u74 74),Z3575,Z3575⟩⟩,⟨⟨(R u90 Z910 90),(R Z4967 u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5666 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2766 u118 118),Z6777,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3803,Z7329,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,Z7339,(R u1 Z7 1)⟩,⟨Z922,Z4975,Z922,Z922⟩,⟨Z1821,(R Z5674 u100 100),Z1821,Z1821⟩,⟨(R u62 Z2777 62),Z6785,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4116,Z7555,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5117 u84 84),Z1108,Z1108⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R u121 Z3048 121),Z6878,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z523 76),Z4363,Z7710,(R u76 Z523 76)⟩,⟨(R Z1365 u28 28),(R Z5253 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),Z6320,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,(R Z6997 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z705,Z4614,Z705,Z705⟩,⟨Z1638,Z5516,Z1638,Z1638⟩,⟨(R (R Z2608 u118 118) u122 122),Z6632,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3594,(R Z7151 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,Z7387,(R u65 Z26 65)⟩,⟨Z976,(R Z5000 u100 100),Z976,Z976⟩,⟨(R u102 Z1902 102),Z5757,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6810,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4160 u84 84),(R Z7591 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5151 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,Z6080,Z2226,Z2226⟩,⟨(R Z3121 u122 122),(R Z6897 u74 74),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4415,(R Z7741 u28 28),(R u76 (R Z593 u74 74) 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5290,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6408,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3441,Z7026,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),Z4680,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5553,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,(R Z6721 u28 28),Z2648,Z2648⟩,⟨Z3645,Z7196,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,Z7437,(R u1 Z42 1)⟩,⟨Z1046,Z5045,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5803,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6832,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4200,Z7616,(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1199,(R Z5183 u84 84),Z1199,Z1199⟩,⟨(R u48 Z2248 48),Z6184,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z6932,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,Z4464,(R Z7769 u31 31),Z626⟩,⟨Z1484,Z5437,Z1484,Z1484⟩,⟨(R (R u48 (R Z2475 u40 40) 48) u64 64),Z6480,(R (R u48 (R Z2475 u40 40) 48) u64 64),(R (R u48 (R Z2475 u40 40) 48) u64 64)⟩,⟨Z3498,(R Z7078 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R Z4913 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1732,(R Z5592 u100 100),Z1732,Z1732⟩,⟨Z2670,(R Z6741 u74 74),Z2670,Z2670⟩,⟨Z3716,(R Z7253 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,Z7490,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5089 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5956,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6854 u31 31),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4248,Z7667,(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5227,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2316 u61 61),Z6252,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,Z6964,Z3337,Z3337⟩⟩,⟨⟨Z654,Z4559,Z7799,Z654⟩,⟨Z1590,Z5475,Z1590,Z1590⟩,⟨(R u121 Z2548 121),(R Z6548 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R (R Z7118 u28 28) u74 74),Z3528,Z3528⟩⟩,⟨⟨Z864,Z4952,Z864,Z864⟩,⟨Z1771,Z5627,Z1771,Z1771⟩,⟨Z2725,Z6761,Z2725,Z2725⟩,⟨Z3778,Z7301,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R (R Z7353 u28 28) u31 31),(R u1 Z14 1)⟩,⟨Z940,Z4982,Z940,Z940⟩,⟨Z1828,(R Z5681 u100 100),Z1828,Z1828⟩,⟨Z2825,Z6791,Z2825,Z2825⟩⟩,⟨⟨Z247,(R Z4132 u84 84),Z7572,Z247⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5122 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2202,Z6040,Z2202,Z2202⟩,⟨(R Z3069 u127 127),(R Z6884 u74 74),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z535,(R Z4374 u100 100),Z7719,Z535⟩,⟨Z1374,Z5269,Z1374,Z1374⟩,⟨(R u62 Z2367 62),Z6344,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,(R Z7005 u31 31),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),Z4627,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R Z5523 u100 100),Z1642,Z1642⟩,⟨Z2613,Z6660,Z2613,Z2613⟩,⟨Z3614,(R Z7157 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R Z7402 u31 31),(R u65 Z30 65)⟩,⟨Z983,Z5017,Z983,Z983⟩,⟨(R Z1923 u103 103),Z5764,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6815,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4168 u84 84),(R Z7596 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R Z5157 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2235,(R Z6104 u74 74),Z2235,Z2235⟩,⟨(R u62 Z3188 62),(R Z6908 u31 31),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4423 u100 100),(R Z7747 u28 28),(R u76 Z597 76)⟩,⟨(R u76 Z1430 76),Z5308,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2415 63),Z6424,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3447,(R Z7046 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u48 Z762 48),Z4702,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u65 Z1692 65),Z5560,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6725,Z2657,Z2657⟩,⟨Z3658,(R Z7218 u31 31),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R Z7447 u28 28),(R u65 Z64 65)⟩,⟨Z1054,(R Z5058 u84 84),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z5812,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R (R Z6839 u28 28) u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4208 u100 100),Z7622,(R u7 Z339 7)⟩,⟨(R u120 Z1212 120),Z5209,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2256,(R Z6200 u31 31),Z2256,Z2256⟩,⟨Z3317,(R Z6937 u31 31),Z3317,Z3317⟩⟩,⟨⟨Z632,(R Z4484 u100 100),(R Z7778 u31 31),Z632⟩,⟨(R Z1496 u94 94),(R Z5444 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R u48 (R Z2480 u40 40) 48) u64 64),(R Z6496 u28 28),(R (R u48 (R Z2480 u40 40) 48) u64 64),(R (R u48 (R Z2480 u40 40) 48) u64 64)⟩,⟨Z3505,(R Z7096 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z830 1),(R Z4919 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u102 Z1744 102),Z5608,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2680,(R Z6746 u74 74),Z2680,Z2680⟩,⟨Z3737,(R Z7259 u31 31),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z160,Z4091,Z7506,Z160⟩,⟨Z1082,(R Z5096 u84 84),Z1082,Z1082⟩,⟨Z2141,Z5972,Z2141,Z2141⟩,⟨Z3018,Z6859,Z3018,Z3018⟩⟩,⟨⟨Z458,Z4320,Z7677,Z458⟩,⟨(R u121 Z1280 121),(R Z5235 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2321 u61 61),Z6268,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3352,Z6971,Z3352,Z3352⟩⟩,⟨⟨Z663,Z4570,Z7817,Z663⟩,⟨(R Z1602 u127 127),Z5482,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2561,(R Z6572 u31 31),Z2561,Z2561⟩,⟨Z3545,(R Z7126 u74 74),Z3545,Z3545⟩⟩,⟨⟨Z887,Z4957,Z887,Z887⟩,⟨Z1779,Z5639,Z1779,Z1779⟩,⟨Z2735,Z6767,Z2735,Z2735⟩,⟨Z3784,Z7316,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7359 u28 28),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z4987,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1838,(R Z5693 u100 100),Z1838,Z1838⟩,⟨(R u63 Z2840 63),(R Z6796 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4140 u84 84),(R Z7579 u31 31),(R Z270 u38 38)⟩,⟨(R u7 Z1132 7),(R (R Z5129 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6888 u74 74),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4388,Z7728,(R u76 Z579 76)⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6360,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3418,Z7014,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z736 71),Z4632,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u94 94),(R Z5528 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,Z6704,Z2632,Z2632⟩,⟨Z3619,(R Z7162 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7415,(R u65 Z34 65)⟩,⟨(R Z994 u28 28),Z5025,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u102 Z1957 102),Z5779,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2922 120),(R Z6819 u28 28),(R u120 Z2922 120),(R u120 Z2922 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4175 u84 84),(R Z7602 u31 31),(R u7 Z315 7)⟩,⟨Z1177,(R Z5163 u84 84),Z1177,Z1177⟩,⟨Z2239,(R (R Z6136 u31 31) u74 74),Z2239,Z2239⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6915,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z605,Z4447,(R Z7752 u28 28),Z605⟩,⟨(R u76 Z1439 76),Z5423,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6444,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3458,(R (R Z7059 u31 31) u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z785 76),Z4716,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1700 65),Z5573,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6730,Z2661,Z2661⟩,⟨Z3666,Z7225,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,(R Z7459 u31 31),(R u65 Z71 65)⟩,⟨Z1064,(R Z5063 u84 84),Z1064,Z1064⟩,⟨(R u57 Z2095 57),Z5828,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z6844 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4223,(R (R Z7643 u28 28) u31 31),(R u1 Z389 1)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R u76 Z2278 76),Z6224,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3321,Z6944,Z3321,Z3321⟩⟩,⟨⟨Z644,(R Z4495 u100 100),(R Z7784 u31 31),Z644⟩,⟨(R u62 Z1504 62),(R Z5449 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R Z7101 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z845 65),(R Z4925 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1757 102),Z5613,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2689 u56 56),Z6751,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3756,Z7270,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4100,(R (R Z7522 u28 28) u31 31),(R Z165 u12 12)⟩,⟨Z1088,(R Z5102 u84 84),Z1088,Z1088⟩,⟨Z2157,Z5988,Z2157,Z2157⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4334,(R Z7691 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5241,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2339,Z6288,Z2339,Z2339⟩,⟨Z3359,Z6984,Z3359,Z3359⟩⟩,⟨⟨Z680,Z4582,Z7828,Z680⟩,⟨Z1606,Z5497,Z1606,Z1606⟩,⟨Z2576,(R Z6588 u31 31),Z2576,Z2576⟩,⟨Z3550,(R (R Z7133 u28 28) u74 74),Z3550,Z3550⟩⟩,⟨⟨(R u90 Z907 90),Z4962,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1790,Z5648,Z1790,Z1790⟩,⟨Z2758,Z6772,Z2758,Z2758⟩,⟨Z3799,Z7324,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7371,(R u65 Z22 65)⟩,⟨Z969,(R Z4994 u100 100),Z969,Z969⟩,⟨(R Z1893 u38 38),(R Z5700 u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2852 120),Z6806,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4151 u84 84),Z7586,(R u102 Z291 102)⟩,⟨(R u7 Z1145 7),(R (R Z5134 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,(R Z6068 u31 31),Z2220,Z2220⟩,⟨Z3117,(R (R Z6892 u31 31) u74 74),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z589 76),Z4400,(R (R Z7737 u28 28) u31 31),(R u76 Z589 76)⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨(R u48 Z2402 48),Z6392,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3425,Z7021,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z4644,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5545,Z1659,Z1659⟩,⟨Z2643,Z6715,Z2643,Z2643⟩,⟨Z3637,Z7181,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z7427,(R u1 Z38 1)⟩,⟨Z1034,Z5032,Z1034,Z1034⟩,⟨(R (R u102 Z1975 102) u118 118),Z5791,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2933 57),Z6826,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4184 u84 84),Z7610,(R u71 Z325 71)⟩,⟨Z1187,(R Z5170 u84 84),Z1187,Z1187⟩,⟨(R u48 Z2243 48),(R Z6168 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R Z6923 u31 31),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126)⟩⟩,⟨⟨Z618,Z4455,(R Z7757 u28 28),Z618⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5431 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u48 Z2455 48),(R Z6460 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3472,(R (R Z7072 u28 28) u74 74),Z3472,Z3472⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R Z4908 u84 84),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1714,Z5582,Z1714,Z1714⟩,⟨Z2665,(R Z6735 u74 74),Z2665,Z2665⟩,⟨Z3708,Z7242,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4071,Z7468,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1073,(R Z5068 u84 84),Z1073,Z1073⟩,⟨(R u121 Z2117 121),Z5858,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2960 121),(R Z6849 u31 31),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4237,(R Z7649 u28 28),(R u1 Z405 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5222,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2304,Z6240,Z2304,Z2304⟩,⟨Z3325,Z6960,Z3325,Z3325⟩⟩,⟨⟨Z650,(R Z4506 u100 100),(R Z7792 u31 31),Z650⟩,⟨(R u62 Z1516 62),Z5467,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2541 121),Z6532,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7107 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z853 65),Z4931,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1766,Z5620,Z1766,Z1766⟩,⟨(R (R Z2716 u84 84) u100 100),Z6756,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3762,Z7293,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4107,(R Z7533 u31 31),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1101,(R Z5109 u84 84),Z1101,Z1101⟩,⟨(R Z2183 u122 122),Z6005,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3033 57),Z6868,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4348,(R Z7699 u31 31),(R Z517 u12 12)⟩,⟨Z1361,(R Z5248 u100 100),Z1361,Z1361⟩,⟨Z2346,Z6304,Z2346,Z2346⟩,⟨Z3376,Z6990,Z3376,Z3376⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4592,Z7842,(R (R Z701 u74 74) u94 94)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5511,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2585,(R Z6600 u31 31),Z2585,Z2585⟩,⟨Z3579,(R Z7145 u74 74),Z3579,Z3579⟩⟩,⟨⟨(R Z913 u84 84),Z4969,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5667 u100 100),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2767 u118 118),Z6780,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3805,Z7332,Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42265 ok42265)
