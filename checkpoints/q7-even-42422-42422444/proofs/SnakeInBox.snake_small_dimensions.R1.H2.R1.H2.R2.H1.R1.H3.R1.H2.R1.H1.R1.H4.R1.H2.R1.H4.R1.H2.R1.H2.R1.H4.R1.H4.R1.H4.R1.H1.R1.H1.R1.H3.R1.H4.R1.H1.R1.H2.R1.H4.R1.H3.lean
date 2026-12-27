import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s22400 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963856087936303132) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 8486511197877514797142) (lf 103915460010125) (lf 103915460010125)) (lf 122610110881991) (lf 140753462083774)) (node (node (lf 14161191059) (lf 864790090139303988) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1103500666968145956) (lf 1499191) (lf 1499191)) (lf 122610245099679) (lf 3178801)) (node (node (lf 18143888236565) (lf 8412724203990356328502) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 828753600967917590) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1108012517094375590) (lf 3441003)) (node (node (lf 11476983971) (lf 119852807913544) (lf 11476983971) (lf 11476983971)) (lf 13624713357) (lf 1657386792661942320) (lf 131950724382792))) (node (node (node (lf 1409392645) (lf 8855446047466539712540) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 8855464099248444571744) (lf 4228243495) (lf 4228243495)) (lf 66526426882133) (lf 3482023)) (node (node (lf 1237015) (lf 1035926877187506228) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 134704671424600) (lf 136902151184567) (lf 136902151184567)) (lf 141302345490641) (lf 3440955)) (node (node (lf 720662262378037388) (lf 136347495497786) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 828755800930730020) (lf 15235342531) (lf 15235342531)) (lf 1630363545429098570) (lf 3424633)) (node (node (lf 1026919682631049378) (lf 1053962166686400584) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5302214727) (lf 1859795) (lf 1117012563684425818))) (node (node (node (lf 1155085) (lf 1026915279751938092) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 9150666050922397696102) (lf 62126769446957) (lf 62126769446957)) (lf 136354476007638) (lf 3227925)) (node (node (lf 1237141) (lf 8855464075059188760628) (lf 1237141) (lf 1237141)) (node (lf 1414164371814563866) (lf 828743704692031500) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15369789635) (lf 3211591)) (node (node (lf 10805829783) (lf 1117018059967332410) (lf 10805829783) (lf 10805829783)) (node (lf 127008023044291) (lf 828759099868315690) (lf 127008023044291) (lf 127008023044291)) (lf 16175177957) (lf 1035913683047514123)) (node (node (lf 1450151) (lf 1117021358502264904) (lf 1450151) (lf 1450151)) (lf 1712209) (lf 16712130775) (lf 8486276978811053899804))) (node (node (node (lf 1433759) (lf 8855464070661142249516) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1103490770289606676) (lf 3959873587) (lf 3959873587)) (lf 696349) (lf 3244321)) (node (node (lf 1777849) (lf 1035927976699035702) (lf 1777849) (lf 1777849)) (node (lf 12819292319) (lf 828753600296828940) (lf 12819292319) (lf 12819292319)) (lf 1099008066820014244) (lf 3178841)) (node (node (lf 106113677910173) (lf 1080969471202066496) (lf 106113677910173) (lf 106113677910173)) (lf 1663051) (lf 16175194343) (lf 9328721978)) (node (node (lf 8633859947400709554314) (lf 1080987063388209236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14430134467) (lf 2105589) (lf 85767544586268)))) (node (node (node (node (lf 548875) (lf 1035913683047972892) (lf 548875) (lf 548875)) (node (lf 8707655931444491223180) (lf 8412724223781565628506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135804250415255) (lf 2105569)) (node (node (lf 14161240211) (lf 9150449850652492824628) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1103500667102363686) (lf 105015777091751) (lf 105015777091751)) (lf 14967038111) (lf 3326257)) (node (node (lf 18143888187405) (lf 8486529194683838267446) (lf 18143888187405) (lf 18143888187405)) (node (lf 9445602264933327044768) (lf 828753601236353050) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8121016421) (lf 3285391)) (node (node (lf 1351717) (lf 128649974677576) (lf 1351717) (lf 1351717)) (lf 15906513037) (lf 1085498367919390896) (lf 123154631229524))) (node (node (node (lf 188423) (lf 9150611967044938924060) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 9150621011627589025888) (lf 11879702695) (lf 11879702695)) (lf 53332287332425) (lf 3195149)) (node (node (lf 10256777044239291965446) (lf 8265123228703135580212) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526453) (lf 1103496271069052996) (lf 12953526453) (lf 12953526453)) (lf 123709622460577) (lf 3375425)) (node (node (lf 846764701413179532) (lf 126450682986554) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953868501719538221060) (lf 828755801064947750) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407546245323) (lf 3219847)) (node (node (lf 10847144912193109417990) (lf 1035951066443415624) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7449731143) (lf 2040053) (lf 1080987065200279648))) (node (node (node (lf 94568470126730) (lf 981879282807242796) (lf 94568470126730) (lf 94568470126730)) (node (lf 11879702701) (lf 1103469879031496716) (lf 11879702701) (lf 11879702701)) (lf 122610245066907) (lf 3211543)) (node (node (lf 12416458903) (lf 9150620987438333214772) (lf 12416458903) (lf 12416458903)) (node (lf 12953559197) (lf 7453151215494289850380) (lf 12953559197) (lf 12953559197)) (lf 15504007331) (lf 3342663)) (node (node (lf 12819095707) (lf 981890277923422272) (lf 12819095707) (lf 12819095707)) (node (lf 126458200178887) (lf 972878685991010346) (lf 126458200178887) (lf 126458200178887)) (lf 15906676909) (lf 1116987274916986924)) (node (node (lf 1515685) (lf 1026938369496236116) (lf 1515685) (lf 1515685)) (lf 12396716465226540187664) (lf 2023607) (lf 8264952078723155656732))) (node (node (node (lf 2214731789) (lf 9150666019036560490540) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 1103500666028621846) (lf 12282388643) (lf 12282388643)) (lf 12913153249393488019486) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 1008906378532257846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 7010555458514021908492) (lf 175926223028272) (lf 175926223028272)) (lf 6912794663) (lf 3342681)) (node (node (lf 12953329821) (lf 9150566950839874437184) (lf 12953329821) (lf 12953329821)) (lf 14698537163) (lf 16040943847) (lf 136348770959418)) (node (node (lf 1417261) (lf 1117018059967332436) (lf 1417261) (lf 1417261)) (lf 981902380672499858) (lf 2007229) (lf 864776895194464284)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265105201110486532124) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 8855464095949909688410) (lf 1433647) (lf 1433647)) (lf 8191327264458147414166) (lf 17249018049)) (node (node (lf 46732801187861) (lf 1026919677798449204) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1103489672254357546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690018337) (lf 3473717)) (node (node (lf 88521223397517) (lf 9150620988537844842550) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 828753601639006240) (lf 5033730115) (lf 5033730115)) (lf 8121016393) (lf 3482023)) (node (node (lf 10773348923200854310916) (lf 1008923970718318664) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 129756332376204) (lf 811059) (lf 131950724382804))) (node (node (node (lf 106507) (lf 810742495758942252) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 8634112179761805312100) (lf 12819226795) (lf 12819226795)) (lf 12691792317210438565960) (lf 3162383)) (node (node (lf 12282224791) (lf 8855419039062914973748) (lf 12282224791) (lf 12282224791)) (node (lf 16711622837) (lf 1103512763877933126) (lf 16711622837) (lf 16711622837)) (lf 1153045214564843680) (lf 3522881)) (node (node (lf 4228128799) (lf 1026940568519524410) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 855785095410728998) (lf 15369543875) (lf 15369543875)) (lf 1071986469458690250) (lf 819740903416971292)) (node (node (lf 15503581351) (lf 1035953265466703944) (lf 15503581351) (lf 15503581351)) (lf 14966989007) (lf 8121147495) (lf 1053968763756265483))) (node (node (node (lf 647179) (lf 1116987273641623596) (lf 647179) (lf 647179)) (node (lf 132504104607919) (lf 134702523580428) (lf 132504104607919) (lf 132504104607919)) (lf 122060489179290) (lf 3326231)) (node (node (lf 14564139159) (lf 100061195747382) (lf 14564139159) (lf 14564139159)) (node (lf 864795044384964764) (lf 8781316788803793485836) (lf 864795044384964764) (lf 864795044384964764)) (lf 1876069) (lf 3260747)) (node (node (lf 14966841503) (lf 1080969471201968192) (lf 14966841503) (lf 14966841503)) (node (lf 4899528773) (lf 972881985465417790) (lf 4899528773) (lf 4899528773)) (lf 62129856897071) (lf 1116991672963498036)) (node (node (lf 58827831877675) (lf 1008926169741606996) (lf 58827831877675) (lf 58827831877675)) (lf 16174948559) (lf 2039929) (lf 9150395794262824747036))) (node (node (node (lf 5436219409) (lf 8486322028001467220020) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856916) (lf 134702523744288) (lf 169328347856916) (lf 169328347856916)) (lf 15101321435) (lf 3260711)) (node (node (lf 120407060603027) (lf 1116992771199762486) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691421873) (lf 828747003763834900) (lf 106115691421873) (lf 106115691421873)) (lf 127008828350631) (lf 3277151)) (node (node (lf 1008911880453079196) (lf 8855446067257749012544) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 15772377291) (lf 16040911055) (lf 1008911878976176192)) (node (node (lf 26941055082509) (lf 1080992560946430036) (lf 26941055082509) (lf 26941055082509)) (lf 48933972254741) (lf 17248805055) (lf 85767544700956)))) (node (node (node (node (lf 1335443) (lf 9150566931048665137180) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 9150639022727563657306) (lf 7449485359) (lf 7449485359)) (lf 9076798001593970114710) (lf 3195139)) (node (node (lf 12147925139) (lf 1116991671688036404) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719541) (lf 134702926594110) (lf 106115288719541) (lf 106115288719541)) (lf 53332287299617) (lf 3424567)) (node (node (lf 88521223348365) (lf 123151745351738) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 7969885240535582031904) (lf 14161584323) (lf 14161584323)) (lf 8121098313) (lf 3539315)) (node (node (lf 125905692565667) (lf 1117010363385823304) (lf 125905692565667) (lf 125905692565667)) (lf 5436465227) (lf 2007251) (lf 1080981567642140758))) (node (node (node (lf 1155211) (lf 864785692092792876) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 9150639028225121796196) (lf 16040583343) (lf 16040583343)) (lf 136904298930391) (lf 3293455)) (node (node (lf 118209782145171) (lf 8634085131775761973300) (lf 118209782145171) (lf 118209782145171)) (node (lf 2039993) (lf 6051198665889813790732) (lf 2039993) (lf 2039993)) (lf 7181475939) (lf 3227973)) (node (node (lf 6375596059) (lf 1080987063388209210) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 936849888703545382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177963) (lf 85771235786780)) (node (node (lf 11879637157) (lf 1053968763756265544) (lf 11879637157) (lf 11879637157)) (lf 16040714443) (lf 7986798647) (lf 1117024658312331376))) (node (node (node (lf 81605370723245044590002182) (lf 8412724198492798189612) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174817457) (lf 1103478675661520916) (lf 16174817457) (lf 16174817457)) (lf 745557) (lf 3277083)) (node (node (lf 1777813) (lf 100061195862070) (lf 1777813) (lf 1777813)) (node (lf 12953575607) (lf 7969687071156861091852) (lf 12953575607) (lf 12953575607)) (lf 1099008066820260036) (lf 3244369)) (node (node (lf 10625756950164884652048) (lf 1008911876090396736) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 48933703852101) (lf 132507192090855) (lf 981884783653765174)) (node (node (lf 129204361732267) (lf 1117012562409111636) (lf 129204361732267) (lf 129204361732267)) (lf 5839167571) (lf 1153058410315284664) (lf 8264961085922410414108))) (node (node (node (lf 1812127763) (lf 1008905279020417076) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1103478676735262756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123710025162911) (lf 3195179)) (node (node (lf 981871590655615114) (lf 8412697182392592056374) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 141300197744817) (lf 7010483405318030360596) (lf 141300197744817) (lf 141300197744817)) (lf 135805189808295) (lf 3424613)) (node (node (lf 2886000675) (lf 9150611986836148224064) (lf 2886000675) (lf 2886000675)) (lf 14027415749) (lf 7584211025) (lf 119856096297032)) (node (node (lf 103915460059301) (lf 8486484176279750525014) (lf 103915460059301) (lf 103915460059301)) (lf 52232775720983) (lf 16040845503) (lf 1026906483658915868))))) (node (node (node (node (node (lf 155655) (lf 981870486714220572) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 9150593984532266614870) (lf 130303739076749) (lf 130303739076749)) (lf 122610110881943) (lf 135255903944894)) (node (node (lf 10403111059) (lf 8265006135112823734324) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 134702523793446) (lf 34638307581975) (lf 34638307581975)) (lf 14967070927) (lf 3211569)) (node (node (lf 18143888236557) (lf 8486511180285328752694) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 828750302701420570) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1108016365720617126) (lf 3457387)) (node (node (lf 12013887651) (lf 123151745450056) (lf 12013887651) (lf 12013887651)) (lf 15906463885) (lf 132507191877809) (lf 136348770959432))) (node (node (node (lf 4630618117) (lf 9150593952646429409308) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 9150612004428334268512) (lf 7449468967) (lf 7449468967)) (lf 53332287348809) (lf 3547567)) (node (node (lf 10256632915856606773254) (lf 1053941275965423668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515703) (lf 1103489673596534846) (lf 1515703) (lf 1515703)) (lf 123710025113761) (lf 3473723)) (node (node (lf 846764701413228692) (lf 119852807913530) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15235375299) (lf 7010528450110397169700) (lf 15235375299) (lf 15235375299)) (lf 1630363545429098538) (lf 3449251)) (node (node (lf 1368103) (lf 1080983764853276744) (lf 1368103) (lf 1368103)) (lf 6375989323) (lf 1859763) (lf 1026943869671735392))) (node (node (node (lf 80999653353768227677749252) (lf 1035922479140896812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 9150666053121420951658) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1794139) (lf 3277077)) (node (node (lf 12416376981) (lf 9150611980239078457396) (lf 12416376981) (lf 12416376981)) (node (lf 1414162721943142426) (lf 7010429357724455305228) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15369789603) (lf 3227975)) (node (node (lf 12819112095) (lf 1080990361923141690) (lf 12819112095) (lf 12819112095)) (node (lf 117661570228418) (lf 7010555475006696325162) (lf 117661570228418) (lf 117661570228418)) (lf 1974509) (lf 1080949681804935196)) (node (node (lf 1515687) (lf 1117024657037197384) (lf 1515687) (lf 1515687)) (lf 53331750412361) (lf 16712130743) (lf 9150359765465805717532))) (node (node (node (lf 1695903) (lf 9150611975841031946284) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 1103500665894404116) (lf 12282405043) (lf 12282405043)) (lf 1826911) (lf 3277089)) (node (node (lf 972878685320429716) (lf 1080963973643829302) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 864796144030826654) (lf 828755799320117260) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892455) (lf 3211609)) (node (node (lf 123705863954589) (lf 1116998268757901376) (lf 123705863954589) (lf 123705863954589)) (lf 12175256455500754599946) (lf 132507192058031) (lf 9328820282)) (node (node (lf 1053937981860438154) (lf 1117015860944044116) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 14430134419) (lf 2105581) (lf 981870486714007580)))) (node (node (node (node (lf 286739) (lf 1053928081825890332) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 8486511200076538052698) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 118211661586583) (lf 2105537)) (node (node (lf 7748434236364146507923) (lf 98961684234292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1103512761730449446) (lf 105015642841239) (lf 105015642841239)) (lf 8265145767599913156766) (lf 3375413)) (node (node (lf 2214830101) (lf 8855464076158700388406) (lf 2214830101) (lf 2214830101)) (node (lf 9445602263833815416992) (lf 855785094605422618) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 6913040457) (lf 3309935)) (node (node (lf 29140078338053) (lf 131948912214088) (lf 29140078338053) (lf 29140078338053)) (lf 15906414733) (lf 9445818464107209818288) (lf 125353654517844))) (node (node (node (lf 319495) (lf 8855473069064303984668) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 8855491120846208843872) (lf 12819243183) (lf 12819243183)) (lf 66526963769429) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 8412697181293080428596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184565) (lf 1103500669115629636) (lf 136902151184565) (lf 136902151184565)) (lf 1153045214564909264) (lf 3408193)) (node (node (lf 1302559) (lf 131948912214074) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 8781415882289246978086) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 131407411962059) (lf 3416479)) (node (node (lf 88859811120685952352403462) (lf 1053965465221333064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449862223) (lf 2007269) (lf 1117015862219309152))) (node (node (node (lf 253969) (lf 1008900880974118956) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1103472078054785036) (lf 106114751783085) (lf 106114751783085)) (lf 122610245001371) (lf 3227927)) (node (node (lf 14563942551) (lf 8855491096656953032756) (lf 14563942551) (lf 14563942551)) (node (lf 12685058221) (lf 7674512144379207122956) (lf 12685058221) (lf 12685058221)) (lf 15772442819) (lf 3162443)) (node (node (lf 14966579355) (lf 1008911876090298432) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575865442498) (lf 8781541985277836836906) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1941677) (lf 98965375107124)) (node (node (lf 1515697) (lf 1035945568885194836) (lf 1515697) (lf 1515697)) (lf 12396716473473078771728) (lf 16577781975) (lf 8486313007608072929308))) (node (node (node (lf 5435957261) (lf 819754093060210740) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1103469879971020826) (lf 12282388627) (lf 12282388627)) (lf 12913148743045081579550) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 1026920777310175286) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 855785093665898508) (lf 175926223028256) (lf 175926223028256)) (lf 61029808136231) (lf 3473755)) (node (node (lf 15100813469) (lf 8412724209487914467392) (lf 15100813469) (lf 15100813469)) (lf 15772278987) (lf 131407411994799) (lf 105562444988480)) (node (node (lf 26941055131685) (lf 1053968763756265556) (lf 26941055131685) (lf 26941055131685)) (lf 5704933397) (lf 1941693) (lf 864776895999770652)))) (node (node (node (node (lf 1204363) (lf 9150548916650155622428) (lf 1204363) (lf 1204363)) (node (lf 3288719403) (lf 9150612001129799385178) (lf 3288719403) (lf 3288719403)) (lf 9076798002144061571222) (lf 17248952545)) (node (node (lf 46732801122309) (lf 1035926877187407924) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 1103490771766001706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332689952801) (lf 3522869)) (node (node (lf 86322065875085) (lf 105557948629050) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 855785095008075808) (lf 5033746499) (lf 5033746499)) (lf 8121098341) (lf 3359091)) (node (node (lf 11611185315) (lf 1026938369496236104) (lf 11611185315) (lf 11611185315)) (lf 129755929673868) (lf 1666396739890462770) (lf 136348770959444))) (node (node (node (lf 221195) (lf 8486313016404165951532) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 8855473108646722584676) (lf 16040452267) (lf 16040452267)) (lf 12691900403601495457864) (lf 3211535)) (node (node (lf 14429708439) (lf 9150566944242804670516) (lf 14429708439) (lf 14429708439)) (node (lf 1581241) (lf 5534689831825006821388) (lf 1581241) (lf 1581241)) (lf 1153045214162190496) (lf 3547567)) (node (node (lf 6375612447) (lf 1117012562409111610) (lf 6375612447) (lf 6375612447)) (node (lf 15302435010) (lf 882806693175001126) (lf 15302435010) (lf 15302435010)) (lf 1071986469458690218) (lf 85771235573788)) (node (node (lf 15503646887) (lf 1053967664244621384) (lf 15503646887) (lf 15503646887)) (lf 16040730831) (lf 8121147479) (lf 1117019159478976523))) (node (node (node (lf 385031) (lf 9150548925446248644652) (lf 385031) (lf 385031)) (node (lf 12953460909) (lf 1103469879568367636) (lf 12953460909) (lf 12953460909)) (lf 120410617757850) (lf 3162395)) (node (node (lf 1319061) (lf 981884780365168694) (lf 1319061) (lf 1319061)) (node (lf 1564735) (lf 6125012663782550487052) (lf 1564735) (lf 1564735)) (lf 6778806309) (lf 3342667)) (node (node (lf 1318945) (lf 1116998268757803072) (lf 1318945) (lf 1318945)) (node (lf 48933703852103) (lf 1071965575314260038) (lf 48933703852103) (lf 48933703852103)) (lf 13503521126143666995278) (lf 100064886734902)) (node (node (lf 58827831894059) (lf 1026940568519524436) (lf 58827831894059) (lf 58827831894059)) (lf 16175079633) (lf 8121147481) (lf 819740898920677404))) (node (node (node (lf 1204243) (lf 8855256909476329340980) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 1103489671583268896) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 123710025195679) (lf 3309863)) (node (node (lf 120407194820755) (lf 8043744286519220420662) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691421857) (lf 7010456383720266088468) (lf 106115691421857) (lf 106115691421857)) (lf 135805726941383) (lf 3318163)) (node (node (lf 1335331) (lf 9150593972437638709312) (lf 1335331) (lf 1335331)) (lf 129207314800843) (lf 16040911023) (lf 1035933474257109003)) (node (node (lf 1351106279510458404) (lf 1117021358502264916) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 5704818709) (lf 16577847519) (lf 963856087936204828)))) (node (node (node (node (lf 1597587) (lf 8412724189696705167388) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 9150666044325327929434) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3260675)) (node (node (lf 99516339626131) (lf 981883680853753908) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 134703329247300) (lf 12416639157) (lf 12416639157)) (lf 123710025179345) (lf 3522871)) (node (node (lf 103914654638229) (lf 125351037042746) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235326147) (lf 7969930276531855818784) (lf 15235326147) (lf 15235326147)) (lf 1621361844068057160) (lf 3252619)) (node (node (lf 12148121765) (lf 1008926169741606984) (lf 12148121765) (lf 12148121765)) (lf 5436465223) (lf 2023651) (lf 1008926172627337306))) (node (node (node (lf 1269899) (lf 94563637723180) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 9150666049822886068324) (lf 1450033) (lf 1450033)) (lf 15101272279) (lf 3326223)) (node (node (lf 118209782210711) (lf 8855446060660679245876) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 6124985642184786214924) (lf 34638576050203) (lf 34638576050203)) (lf 7181492323) (lf 3260741)) (node (node (lf 4228112407) (lf 1117015860944044090) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 972878685722574886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906726117) (lf 981870490002604060)) (node (node (lf 12416508069) (lf 1080990361923141704) (lf 12416508069) (lf 12416508069)) (lf 14966972615) (lf 7986667575) (lf 774704903452196892))) (node (node (node (lf 1302667) (lf 8855446056262632734764) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 134702523645972) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 745501) (lf 3326235)) (node (node (lf 14564139157) (lf 981884780365283382) (lf 14564139157) (lf 14564139157)) (node (lf 12953575599) (lf 828750301761896460) (lf 12953575599) (lf 12953575599)) (lf 1099008066820260004) (lf 3260753)) (node (node (lf 10625756967207516225552) (lf 1026926274868314176) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5436416069) (lf 16175194347) (lf 1008906381418037302)) (node (node (lf 129204227498147) (lf 1026943867054456916) (lf 129204227498147) (lf 129204227498147)) (lf 6107603027) (lf 9445854497302812229816) (lf 8486322014807327686684))) (node (node (node (lf 10134659219) (lf 1035926877187293236) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 134702523777060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101321423) (lf 3244331)) (node (node (lf 981870491076804746) (lf 8486484158687564480566) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197744801) (lf 828753600833699860) (lf 141300197744801) (lf 141300197744801)) (lf 1108016365720846534) (lf 3457381)) (node (node (lf 11476967587) (lf 8855473088855513284672) (lf 11476967587) (lf 11476967587)) (lf 15906513099) (lf 7584210993) (lf 123151745351687)) (node (node (lf 95119232770189) (lf 8855419057754612645974) (lf 95119232770189) (lf 95119232770189)) (lf 48934106488855) (lf 140753999085790) (lf 1035913683047874588))))) (node (node (node (node (node (lf 155659) (lf 1008892084881096732) (lf 155659) (lf 155659)) (node (lf 6936768500368374268044) (lf 8855464093750886432854) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 135804250415303) (lf 2105593)) (node (node (lf 14161207443) (lf 8486367063997741006900) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1103489671985922086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14967070879) (lf 3244337)) (node (node (lf 2214830107) (lf 8855446061760190873654) (lf 2214830107) (lf 2214830107)) (node (lf 9445602264933595545760) (lf 7010483408616565243930) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 9076870067985174806694) (lf 3539307)) (node (node (lf 15235113123) (lf 125351037141064) (lf 15235113123) (lf 15235113123)) (lf 15906513093) (lf 1153054011731837136) (lf 117657073008724))) (node (node (node (lf 4630683653) (lf 8486529180390187106332) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 8634112177562782056544) (lf 7449600047) (lf 7449600047)) (lf 66526963769431) (lf 3383707)) (node (node (lf 10256777031044682629126) (lf 1080962874132299828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711622839) (lf 1103500668712976446) (lf 16711622839) (lf 16711622839)) (lf 141302345490593) (lf 3522875)) (node (node (lf 846764701413228684) (lf 123151745450042) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1613893) (lf 7010555471708161441828) (lf 1613893) (lf 1613893)) (lf 1630363545428901930) (lf 3539321)) (node (node (lf 10846928735012479320070) (lf 1117012562409111624) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7449731147) (lf 1728691) (lf 1035951066443415563))) (node (node (node (lf 9887580933094851559428) (lf 1080958476085690412) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124826914795126800) (lf 1103463281961631756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 52232909840411) (lf 3326229)) (node (node (lf 14563860629) (lf 8634112153373526245428) (lf 14563860629) (lf 14563860629)) (node (lf 12953559221) (lf 7231790286609372577804) (lf 12953559221) (lf 12953559221)) (lf 15772475619) (lf 3260743)) (node (node (lf 14966595743) (lf 1117019159478976570) (lf 14966595743) (lf 14966595743)) (node (lf 126457663250626) (lf 855785095679164458) (lf 126457663250626) (lf 126457663250626)) (lf 16175177901) (lf 1116978478823964700)) (node (node (lf 12416589989) (lf 981902372551442516) (lf 12416589989) (lf 12416589989)) (lf 12396716473473078771784) (lf 2023655) (lf 810733699665920028))) (node (node (node (lf 1695919) (lf 8855473077860397006892) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 134702523662358) (lf 12148170915) (lf 12148170915)) (lf 53332690034775) (lf 3326241)) (node (node (lf 1269787) (lf 1116992771199664182) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7010528436916257636364) (lf 1581121) (lf 1581121)) (lf 7449927751) (lf 3227993)) (node (node (lf 12953329823) (lf 8265123235300205346880) (lf 12953329823) (lf 12953329823)) (lf 12175328513094792527882) (lf 16175194319) (lf 123154631229498)) (node (node (lf 1053936882281627786) (lf 1035953265466703956) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14698569923) (lf 2105533) (lf 1008892084880883740)))) (node (node (node (node (lf 548883) (lf 1080949679992766492) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 8855446081551400173658) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 122609976533143) (lf 17249018097)) (node (node (lf 1220629) (lf 981883680853655604) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 1103478677137915946) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3391797)) (node (node (lf 1946329101) (lf 9150611981338590085174) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 972878684917268506) (lf 1597507) (lf 1597507)) (lf 8121098343) (lf 3342703)) (node (node (lf 55528894341157) (lf 136347495596104) (lf 55528894341157) (lf 55528894341157)) (lf 129756332376260) (lf 1153054011731607728) (lf 126450682986507))) (node (node (node (lf 581639) (lf 9150620974244193681436) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 9150639026026098540640) (lf 16040468655) (lf 16040468655)) (lf 66526426865737) (lf 3260685)) (node (node (lf 12282159251) (lf 8486484157588052852788) (lf 12282159251) (lf 12282159251)) (node (lf 1515701) (lf 1103496271203270726) (lf 1515701) (lf 1515701)) (lf 1013431976446263456) (lf 3440961)) (node (node (lf 2214846491) (lf 136347495596090) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 828759099599880230) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 131407411765419) (lf 3383707)) (node (node (lf 12282290339) (lf 1080987063388209224) (lf 12282290339) (lf 12282290339)) (lf 14027448523) (lf 2007221) (lf 1035953265466703883))) (node (node (node (lf 385041) (lf 1026915279752036396) (lf 385041) (lf 385041)) (node (lf 12953460911) (lf 1103475376589717516) (lf 12953460911) (lf 12953460911)) (lf 122060489244874) (lf 3277079)) (node (node (lf 1515671) (lf 9150639001836842729524) (lf 1515671) (lf 1515671)) (node (lf 12685058205) (lf 7969660049559096819724) (lf 12685058205) (lf 12685058205)) (lf 15772442787) (lf 3195211)) (node (node (lf 12819095703) (lf 1026926274868215872) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 972878686393663536) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 1053941278180196404)) (node (node (lf 101166882275492) (lf 1080981565829988436) (lf 101166882275492) (lf 101166882275492)) (lf 101553901350691461298454544) (lf 16577781943) (lf 8633886960198017777692))) (node (node (node (lf 3288604689) (lf 819754093865517108) (lf 3288604689) (lf 3288604689)) (node (lf 819754100241744018) (lf 134702523695130) (lf 819754100241744018) (lf 819754100241744018)) (lf 123710025195735) (lf 3211559)) (node (node (lf 85232590957989897410068490) (lf 1035927976699134006) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 972878683977744396) (lf 175926222913568) (lf 175926222913568)) (lf 131407143526599) (lf 3539291)) (node (node (lf 123708011454621) (lf 8486511185782886891584) (lf 123708011454621) (lf 123708011454621)) (lf 14698504387) (lf 16040943823) (lf 105562445086784)) (node (node (lf 26941055131661) (lf 1080990361923141716) (lf 26941055131661) (lf 26941055131661)) (lf 5973385285) (lf 140753864851644) (lf 8043645193033766928412)))) (node (node (node (node (lf 1335435) (lf 8265123215508996046876) (lf 1335435) (lf 1335435)) (node (lf 3288719399) (lf 8855473103149164445786) (lf 3288719399) (lf 3288719399)) (lf 9076770979996205891734) (lf 17248952513)) (node (node (lf 10182981046450943836164) (lf 1053941275965325364) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 1103500667370799146) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288929) (lf 3359031)) (node (node (lf 103914386186389) (lf 5637734458) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277955) (lf 972878685319921696) (lf 13356277955) (lf 13356277955)) (lf 7584129097) (lf 3391859)) (node (node (lf 12148056227) (lf 1035945568885194824) (lf 12148056227) (lf 12148056227)) (lf 129756332327052) (lf 2023669) (lf 981902375839809622))) (node (node (node (lf 352267) (lf 9150395803058917769260) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 9150621013826612281444) (lf 12819226791) (lf 12819226791)) (lf 12691900407449987498056) (lf 3244303)) (node (node (lf 14429905047) (lf 8412724202890844700724) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 5682263784414951669772) (lf 16711688377) (lf 16711688377)) (lf 1859683) (lf 3178821)) (node (node (lf 2080595991) (lf 1026943867054456890) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 891813892429758502) (lf 1630279) (lf 1630279)) (lf 1071986469458493610) (lf 864776899690758172)) (node (node (lf 127005875298467) (lf 1080989262411497544) (lf 127005875298467) (lf 127005875298467)) (lf 13893198023) (lf 8121147447) (lf 1117019160754192486))) (node (node (node (lf 647199) (lf 8265123224305089069100) (lf 647199) (lf 647199)) (node (lf 16174686381) (lf 1103472078591655956) (lf 16174686381) (lf 16174686381)) (lf 999919527894007962) (lf 3195163)) (node (node (lf 14563942549) (lf 1008906378532044854) (lf 14563942549) (lf 14563942549)) (node (lf 35738356244535) (lf 828747003226963980) (lf 35738356244535) (lf 35738356244535)) (lf 6778560549) (lf 3178833)) (node (node (lf 53330676293661) (lf 963875879145603136) (lf 53330676293661) (lf 53330676293661)) (lf 5436416071) (lf 110620845065368920025317422) (lf 100064886849590)) (node (node (lf 90067113590792198824411146) (lf 1035947767908483156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 131956429430990) (lf 206716307161176) (lf 819740899725983772))) (node (node (node (lf 1543675923) (lf 98960878813236) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 1103500666699710496) (lf 169328347742228) (lf 169328347742228)) (lf 123710025162959) (lf 3326247)) (node (node (lf 711654513434574986) (lf 8855401025763917086774) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 7969687075554907602964) (lf 106115691389105) (lf 106115691389105)) (lf 135805726941351) (lf 3342687)) (node (node (lf 2617548835) (lf 8486529200181396406336) (lf 2617548835) (lf 2617548835)) (lf 129207314768067) (lf 8855513644349823500462) (lf 1116998270033264704)) (node (node (lf 97318390292645) (lf 1117024657037197396) (lf 97318390292645) (lf 97318390292645)) (lf 1761367) (lf 16577847487) (lf 981870486714122268)))) (node (node (node (node (lf 1597603) (lf 8486511165991677591580) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 8486529217773582450784) (lf 4228243499) (lf 4228243499)) (lf 53332287348821) (lf 3318163)) (node (node (lf 12147990677) (lf 1008905279020630068) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 134703463465030) (lf 12416639157) (lf 12416639157)) (lf 141302345490649) (lf 3359035)) (node (node (lf 103914654638221) (lf 126450682888250) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 828753601907441700) (lf 13624729795) (lf 13624729795)) (lf 1925227) (lf 3375481)) (node (node (lf 15369347237) (lf 1026940568519524424) (lf 15369347237) (lf 15369347237)) (lf 6376005711) (lf 2023635) (lf 1035947767908483083))) (node (node (node (lf 1400971) (lf 981879282807144492) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 8855491124144743727206) (lf 62126769446959) (lf 62126769446959)) (lf 16711885015) (lf 3178773)) (node (node (lf 963870386419851410) (lf 9150593965840568942644) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414164371814629418) (lf 6272559594774731063308) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15504023779) (lf 3342661)) (node (node (lf 6375596055) (lf 1035953265466703930) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 999900283486847014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941739) (lf 1008892087766876188)) (node (node (lf 1368229) (lf 1117019159478976584) (lf 1368229) (lf 1368229)) (lf 16040714439) (lf 2040055) (lf 8043555121041219354652))) (node (node (node (lf 1433739) (lf 9150593961442522431532) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 1103486372243030036) (lf 3691421747) (lf 3691421747)) (lf 794709) (lf 3178785)) (node (node (lf 1515681) (lf 1008906378532159542) (lf 1515681) (lf 1515681)) (node (lf 12953575583) (lf 7010483400919983849484) (lf 12953575583) (lf 12953575583)) (lf 1099004218327990436) (lf 3293521)) (node (node (lf 10625756967207516209168) (lf 1035933474257272896) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 5973286981) (lf 132507192090831) (lf 1116992772475125814)) (node (node (lf 129204361715875) (lf 1035951066443415636) (lf 129204361715875) (lf 129204361715875)) (lf 6107619411) (lf 1121531563521802424) (lf 8855256896282189807644))) (node (node (node (lf 10403094675) (lf 1080962874132086836) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1103489671851704356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101321375) (lf 3440941)) (node (node (lf 981871590588432522) (lf 8855419040162426601526) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557105825) (lf 7969759133148945661972) (lf 106115557105825) (lf 106115557105825)) (lf 1108016365720846502) (lf 3228009)) (node (node (lf 12013838499) (lf 9150620994035402981440) (lf 12013838499) (lf 12013838499)) (lf 14027415693) (lf 62129856716849) (lf 123154631229512)) (node (node (lf 97318390243469) (lf 9150566962934502342742) (lf 97318390243469) (lf 97318390243469)) (lf 52232641372183) (lf 140753999085758) (lf 1080949679992668188))))) (node (node (node (node (node (lf 286731) (lf 1026906483659014172) (lf 286731) (lf 286731)) (node (lf 8707709976289488486564) (lf 8855473100950141190230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311441649815) (lf 2105585)) (node (node (lf 12013756563) (lf 8855301945472603127860) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1103490771497566246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14967038159) (lf 3309873)) (node (node (lf 15944730714125) (lf 9150593966940080570422) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595480224) (lf 7969714100451206758426) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7584145509) (lf 3162479)) (node (node (lf 8338730055520019054755) (lf 126450682986568) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027366541) (lf 1153054011731837104) (lf 119856096297044))) (node (node (node (lf 4630814725) (lf 8855464061865049227292) (lf 4630814725) (lf 4630814725)) (node (lf 11879702699) (lf 8855473106447699329120) (lf 11879702699) (lf 11879702699)) (lf 66526426882121) (lf 3178765)) (node (node (lf 10256777044238822162438) (lf 1116991671688134708) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526453) (lf 1103490773510832196) (lf 12953526453) (lf 12953526453)) (lf 141302345441489) (lf 3350935)) (node (node (lf 846763051944411276) (lf 125351037141050) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042054213) (lf 855785095276511268) (lf 55531042054213) (lf 55531042054213)) (lf 1630361895557480490) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 1026943867054456904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6375989319) (lf 1108019663920054450) (lf 1035951068926492768))) (node (node (node (lf 11611119757) (lf 1116987273641525292) (lf 11611119757) (lf 11611119757)) (node (lf 11216124835161333678096) (lf 1103466580496564236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 12765570287405265141786) (lf 3162391)) (node (node (lf 1319063) (lf 8855473082258443518004) (lf 1319063) (lf 1319063)) (node (lf 12953559213) (lf 7305577262904345001996) (lf 12953559213) (lf 12953559213)) (lf 15504007363) (lf 3293511)) (node (node (lf 10671579287) (lf 105558754000960) (lf 10671579287) (lf 10671579287)) (node (lf 126458200121538) (lf 891813892698193962) (lf 126458200121538) (lf 126458200121538)) (lf 1941733) (lf 810742500255236140)) (node (node (lf 1450149) (lf 1008923970718318676) (lf 1450149) (lf 1450149)) (lf 12396644407632502259728) (lf 2023639) (lf 810733700471226396))) (node (node (node (lf 113261375897738) (lf 9150620983040286703660) (lf 113261375897738) (lf 113261375897738)) (node (lf 12148170899) (lf 1103489670912180246) (lf 12148170899) (lf 12148170899)) (lf 105784551419033653416149022) (lf 3195173)) (node (node (lf 50031738724379) (lf 981884780365381686) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 7969759128750899150860) (lf 35738356162593) (lf 35738356162593)) (lf 7449927719) (lf 3277145)) (node (node (lf 15100813471) (lf 8412697187890150195264) (lf 15100813471) (lf 15100813471)) (lf 99740291233317385788735498) (lf 16175194287) (lf 126450682773515)) (node (node (lf 1053937981793255562) (lf 1080989262411497556) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 14698569875) (lf 2007277) (lf 1035913683047759900)))) (node (node (node (node (lf 548899) (lf 1116978477548601372) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 9150593986731289870426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 9076798002144061571270) (lf 17249018081)) (node (node (lf 46732801122323) (lf 1008905279020531764) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 134702523826218) (lf 135801968320663) (lf 135801968320663)) (lf 53332690018385) (lf 3424565)) (node (node (lf 88521223397525) (lf 8855473083357955145782) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 7969849208440028119066) (lf 4765294659) (lf 4765294659)) (lf 7584145481) (lf 3457393)) (node (node (lf 10773132750418740527108) (lf 981902372551442504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 114362766885004) (lf 1153054011597390000) (lf 126453166162004))) (node (node (node (lf 1138699) (lf 9150666010240467468316) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 9150666047623862812768) (lf 11745452199) (lf 11745452199)) (lf 66526963769417) (lf 3326221)) (node (node (lf 14429642899) (lf 8634058110177997701172) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 1103500669249847366) (lf 16711622837) (lf 16711622837)) (lf 1153045214564909216) (lf 3473729)) (node (node (lf 2214846487) (lf 1008926169741606970) (lf 2214846487) (lf 2214846487)) (node (lf 11953940565910847266820) (lf 8781442903887011250214) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 129207851638955) (lf 85771235328007)) (node (node (lf 12282355879) (lf 1117015860944044104) (lf 12282355879) (lf 12282355879)) (lf 14027448519) (lf 2023543) (lf 1117018061242564708))) (node (node (node (lf 385035) (lf 1035922479140995116) (lf 385035) (lf 385035)) (node (lf 16174686383) (lf 1103478675124649996) (lf 16174686383) (lf 16174686383)) (lf 122060489244826) (lf 3293463)) (node (node (lf 1777815) (lf 9150666023434607001652) (lf 1777815) (lf 1777815)) (node (lf 12684992669) (lf 8191020978444014092300) (lf 12684992669) (lf 12684992669)) (lf 8634112179769926238370) (lf 3244363)) (node (node (lf 14966579351) (lf 1035933474257174592) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 891817192172601406) (lf 48933166964805) (lf 48933166964805)) (lf 62129856929895) (lf 1080962875944468532)) (node (node (lf 1400875) (lf 1117010363385823316) (lf 1400875) (lf 1400875)) (lf 15101206735) (lf 16577650871) (lf 8855247889082935050268))) (node (node (node (lf 5436088337) (lf 8264961099116549947444) (lf 5436088337) (lf 5436088337)) (node (lf 169328347856932) (lf 1103472079396962336) (lf 169328347856932) (lf 169328347856932)) (lf 123710025195727) (lf 3227943)) (node (node (lf 120407194837147) (lf 1080963973643927606) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691421881) (lf 7969849200743446724620) (lf 106115691421881) (lf 106115691421881)) (lf 131407143526567) (lf 3211615)) (node (node (lf 15101075617) (lf 8634085138372831739968) (lf 15101075617) (lf 15101075617)) (lf 15772246211) (lf 16040943791) (lf 981890281211904064)) (node (node (lf 24741897609229) (lf 1117019159478976596) (lf 24741897609229) (lf 24741897609229)) (lf 5973385237) (lf 17248936127) (lf 8486367050803601473564)))) (node (node (node (node (lf 1597579) (lf 8412697168098940895260) (lf 1597579) (lf 1597579)) (node (lf 4228259887) (lf 9150621008329054142554) (lf 4228259887) (lf 4228259887)) (lf 9076798002144061472918) (lf 17248821441)) (node (node (lf 10537312403) (lf 1080962874132201524) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 1103500667773452336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510223393) (lf 3408183)) (node (node (lf 103914386186381) (lf 119852807815226) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 7674737335355692335136) (lf 13624713411) (lf 13624713411)) (lf 8121000009) (lf 3424627)) (node (node (lf 15369281699) (lf 1080981565829988424) (lf 15369281699) (lf 15369281699)) (lf 1695823) (lf 2007267) (lf 1035945568885194763))) (node (node (node (lf 614411) (lf 94562832302124) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 8855491123045232099428) (lf 16040452263) (lf 16040452263)) (lf 12691900407449987481672) (lf 3260687)) (node (node (lf 118208171532435) (lf 8486511179185817124916) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711688377) (lf 5903624713299868942348) (lf 16711688377) (lf 16711688377)) (lf 6913040483) (lf 3195205)) (node (node (lf 4228112411) (lf 1035951066443415610) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 909828290939273254) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1062978719843958954) (lf 85771235688476)) (node (node (lf 1035927981531652258) (lf 1117018059967332424) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 14966972619) (lf 7986798679) (lf 1117021359777448042))) (node (node (node (lf 647215) (lf 9150566939844758159404) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 1103475377126588436) (lf 132504104607917) (lf 132504104607917)) (lf 794715) (lf 3244315)) (node (node (lf 1515669) (lf 864791189650931766) (lf 1515669) (lf 1515669)) (node (lf 35738356211759) (lf 7010456379322219577356) (lf 35738356211759) (lf 35738356211759)) (lf 1603336999258325028) (lf 3211601)) (node (node (lf 10625612834976808796176) (lf 981890277923520576) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5973286983) (lf 13503521126143398363182) (lf 100064886947894)) (node (node (lf 90068884478223274941366282) (lf 1080983764853276756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728595) (lf 1153058410315284696) (lf 8043600157037493141532))) (node (node (node (lf 1812111379) (lf 98961684119604) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1103475378200330276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101321431) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 8265123229802647207990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691323553) (lf 828750302298767380) (lf 106115691323553) (lf 106115691323553)) (lf 131407143297191) (lf 3391845)) (node (node (lf 2885984291) (lf 8855464081656258527296) (lf 2885984291) (lf 2885984291)) (lf 8634058124478159274122) (lf 1974385) (lf 9328820296)) (node (node (lf 97318390292621) (lf 8412697199984778100822) (lf 97318390292621) (lf 97318390292621)) (lf 52232775721031) (lf 16577716415) (lf 1008892084880998428)))) (node (node (node (node (lf 106663500726410) (lf 8634085118581622439964) (lf 106663500726410) (lf 106663500726410)) (node (lf 7449468971) (lf 8634103170363527299168) (lf 7449468971) (lf 7449468971)) (lf 48934106603593) (lf 3350935)) (node (node (lf 98966516703378) (lf 1026919677798547508) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953526455) (lf 134704134553680) (lf 12953526455) (lf 12953526455)) (lf 123710025179297) (lf 3391803)) (node (node (lf 103914386137229) (lf 131948912115770) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 6494019616045590200356) (lf 14161600707) (lf 14161600707)) (lf 61030076604459) (lf 3408249)) (node (node (lf 15369412773) (lf 1035947767908483144) (lf 15369412773) (lf 15369412773)) (lf 7449747535) (lf 2023603) (lf 1080983766665396314))) (node (node (node (lf 1663115) (lf 1008900880974020652) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 9150639029324633423974) (lf 35737416605713) (lf 35737416605713)) (lf 16711950553) (lf 3195157)) (node (node (lf 10805764245) (lf 8486529193584326639668) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629402) (lf 6493920523659648335884) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15772459235) (lf 3162439)) (node (node (lf 10805829787) (lf 1080989262411497530) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 1071957877524906022) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726061) (lf 1026906486276390940)) (node (node (lf 12416589991) (lf 1080992560946430024) (lf 12416589991) (lf 12416589991)) (lf 16040845519) (lf 16712130791) (lf 8264916049926136627228))) (node (node (node (lf 1695883) (lf 8486529189186280128556) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 1103489670777962516) (lf 3959857203) (lf 3959857203)) (lf 794653) (lf 3211553)) (node (node (lf 1777825) (lf 1026920777310076982) (lf 1777825) (lf 1777825)) (node (lf 12819292335) (lf 7010501415318493364236) (lf 12819292335) (lf 12819292335)) (lf 9003074083391570215076) (lf 3342673)) (node (node (lf 10805829789) (lf 1053947873035190336) (lf 10805829789) (lf 10805829789)) (lf 5973352521) (lf 132507192090799) (lf 105562444922938)) (node (node (lf 783720904639398026) (lf 1053965465221333076) (lf 783720904639398026) (lf 783720904639398026)) (lf 14698602707) (lf 1153058410180837560) (lf 85766739279900))) (node (node (node (lf 12013707411) (lf 864790089333997620) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 1103490771363348516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14967070935) (lf 3457325)) (node (node (lf 1286173) (lf 9150566945342316298294) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 7969849205141493235732) (lf 141300197630113) (lf 141300197630113)) (lf 1071983720075411622) (lf 3391851)) (node (node (lf 15235063971) (lf 117653516222536) (lf 15235063971) (lf 15235063971)) (lf 15906463941) (lf 7583965233) (lf 125353654517832)) (node (node (lf 103915728511117) (lf 8412724221582542372950) (lf 103915728511117) (lf 103915728511117)) (lf 119311441748167) (lf 140753998954686) (lf 1116978477548503068))))))
set_option maxRecDepth 524288 in
private def p22400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5dc33b472786360c642d347238c12171c23b85fa8cf719a433d471b8c52011238cc02b179919de10986768e2f00ac395471380562f72208c41108251c4610b8c0e86cf00dc1b3470d805a2ffa385c3a317c9069601581a483af00d40eb40eb806603aa076c03301d90cee016833a867300b419c40438062010a1b2c03706c90cde0168336867f00b419f433d805a0cf20d5c02b035506a601581a8815700a405540a580520292053c029014d02a601480a8814700a40514363806e0d8a022c03100891c2639187168d331c8c34c46f98e461be237ec71b0df91b9638d86e48cd31c6c33446418e361902383c72717a11b2e39387068d671c9c36546b18d661ac2352c6b30d491a4e35986928e071c4438146fb8e221bea30dc72d0c351a9e353870c8deb1a9c37a46e98d4e1ba236fc6a70dbd1af635386bc8de71bcc38546f18e121bc2373c7090dcd198e38486628c331ca430c46b78e521ada333c7290ccd164e38c85928c371c4c2c940118c36004230cc619002130760158c1c81d304b40744ba9807a2ea25d5c03d17552c6e2d48b1a8bbf16a42ef4b898b522e220fcc03d03f12e2e2d48b8a89b716ac26d427b8b5a09ea13ec5ad04f9079e01e81e683bf00f40ef41e1807a07820f1c03d03c52d8e01e8b6283cb00f40f244d98b561362270c5ab09c113762d584dc89bf16ac26f42798b5a09e213fc5ad04fd09de2d682768bb316a42ec45dd8b5217722edc5a90bb503de01d80f681eb00ec07a40fb807603ea2ebc5bf0bad2e6618e8b9898730e242f64c378c1217b261ac239180519de33b81d69867151c2f640e9806601dc08080e89863132c00f4c2f8d2219fe388867e8d07085c03682e7048519e6341867896bf185c1638b5e985b152c1c64bdb8ab60c26303860086030c242f283008da71a9c36946538e4e194a5e6cbcd03a22f6a5b2c315066518de01e8b64834f00ac0d340598c6e01625f7c06917dd30ae015828317b930a61d78066984f0ec40334c25849a019a611c24f00cd190e384864298330b9c0ab4c11806a2fea318c059182218c2319c059183218ca610c03f0721307e604815a86cf0c4c1b34bdd97ba016260ec21b17991b3639486cc983700f4113806698331ca4366836297bf01645ef80a486ef00fc1bb4c178452019a60ac3d30b1d304e2be83c88fd30b9c3f4463b8c7601621b3c51f06cd2dee2498b7a98231c9c36a83c897a318c402c472b97a2069a38ac72b0e2a164a607c2e7048d2f765ee81a88d731c6c35c46c98d4e1b22606c63300b12f6615d805917b203a25bdc059079a2dec3184c0b845a16120eac03503a91a7e395869e9813192c3304c078dbe1a9c3174049807207f402447218e421ab230fc61f0dbd1c8639187208c7318e402c4ba384be09c233bc6771746090a34ec2e90c4b189434e4bc5978a09ba602c25f04dd300e1d9806697f3097c5fc4c0182a2019a5ffc17909d606aa337c71b0cdd2ff6080815697f700a402c8bdf01552fe61378bb7057d2fde396869c97eb0c5c1ca46298e5218a2340c68104892fce394867897bb2f743374bf182da0c2a5f3c02b17cd2fbe096810300b2011431887270c4d2fb601c804897d71f043e5818d1049187e02c861f0c7518d631a805897d3016419c86350d871c6c3614be782f2069a5f2c31307fa0cfa341c7290d052f8e01f83ad00cd2f865ef80588d0f1a1c02c464b8e36192a5efc64b17bb1c6c31a46878c6e2e6c051461d8c3a1a1a323c7270c8d1966384865897b719ac12146558e52195235fc7270d7d2f6632a87290c652f5e32e815881f300ec07c464d8c9a1c243384bd58cbe18fe394863e96bb097c5ae871d0e5a1c4a5e7c03d179d2e5e01f8b968ce718743394bd382da12c237fc72b0dfd2f4633980590c3a18e25e7c23103c503f601d80fc979b05e40d240fd810603f2387c2430d03016434087270c611886310870e977700ec07e469b8c0e15842fe46238c461a6a5dbcbbb0d3921665db8858979702d414a4bb197621a725e4c25f178f17541388bc58e3e1a36395868c978316b45e04bc3859a17b25e0c26304f12efe2d4860d0bb1175e2d4860d0bad1aa60bf801e8c4b18943544bbd85d60a1c35486958e5a1a525ddc72d0d152ee612e8270976f117442647178e2e164a5dac5bd0bf92ece04480870b4d2ec6396871c975f16a42eb468f8e461a3a128c25100cd2eb62cb8b66975708c40ef4ba9845e07825d3c53d06e20e3258dc6050bb107e60bd81f903bd2c6601f83b5063a0dda58bcb1716320d5458d4b1786be0d5c58b45df8c1e177a5d2c2450cd719ac5d1c7270d012e8630582c70bd92e7e1a285cb06852e763628b9b8e1219320bfc17d02fe169a208c5cb08220ed41a24b99876a0d0a5cbc3b706ed2e562c2858f172708b45c8c3bf00cd2e3e2cd85a108252e360a2848a971718442ef4b898b7e17725c3c39907952e162d485bd0bb52e0e2518b8187620f525bfc06102e12df635f8b7b8e4e1b5220bc4170b3a1042250c4a10bd92de62d6819f09c12dde1d78b75862a0d125b9c3af07a92dc61d7834496df0ebc1a14b6d8a9616645b5c2cf0bd92da62cc8b67859217b25b2c23303c52d8e0c081de8def1cac37b4b618b322d7e2a585ec96bb12e42c94b5b8b6a17525acc26105aa0af25abc181045e06da5aac24103e5) (ReplayFast.packedGroup 6 0x2c9a399c03900761ccc3a5c0bf024d1cce01c803b02491a4e009805b017a00e401d875f0e662c2c3b280c3017e1a4c3b485c10bca0492349c75f0e661d9405f8039007604943af87330026016c3b2809d0e961d4c12e808d017a1d8c02e82c904e20b8c349872516b610ac68b47658ebe1ccc3b18039007604840b5845d0ec917062e085da961700e401d80c5019604823afc01300b602f43af843b16151d7e589875f0c16016c00980bd16261d7c6928d271a421d92693c477095d348668f87691a422bb601c803b161a2bb40818b149a4b2c4c3af816f1615348e2ad858a9a4310ac3b14d1f8b8210f430885da96270acc5894d1d95e6042456b4d1b8202040c5614b1380b601741718013017a31e4585c45f0ec917762e0843d0bb91d7e3af87530026016c05e805d05c62c4c5854d1987be11fc22a4b1381fe016c00980bd00ba0b8c63c8170961700e45858b1305aa3462589caeb02062c4a68ccb0b007231e43b2815515b6041c0608af6961700ec5818b0b02aa0b5468bcc790ec934560c181850b4d344e1d2831309d60cfa688c07917bd343e01b83a30e0d34360a480f49a1705140334d09877a0d220fac22703ea341e0bd81de9a0b050c6704cf999f227ca681c5170a2626ea680c50d0a2214244da4cff942e11644f74cfd88b2286a67dc4591425267622c899c89af12e426b4cf988b22862390c72116b510e62e0843899ef0ef42fd4cf588020c842fd84ed068933ce222836299e30c541c74cef8cb233b63168044887310e466e4ceb8a8e13625ffc02517fd33a601e823100cd339e58c8ce58a7a14ca671c07500f22ad2670c22b05c52f7e0148bde99bf18242fd4cdd8c1e2eba33cc4c70b9a169a121c213048619e40ea4cdb8752139419c4cd9828e020c05e4cd788020eec1a44cbd876a32f25f0c12f17c202a266ac263059a09e2669c14904620b8a668c68f0d59333e02381289997332c1854ccd887e177a665cc670965332604e8278998f066c13b4cc58c2217b2661c3df089d330603e80f498c716a43068c6283f308cc0fc4cbf8a7217b265ec31d068932ee2a0858e9973168c26f4cb7833e09ea65ac0b51963173c20c4cad8c2a09642c347ad858a17b23d2c26304f51e761b884528f2f1a843478ba28f1b12fc298476782da0c12382c37108991bb6261801e8dd7185412c830a8a4f1c7c2ea45258b5630ca160c4c30982007a017c02f0c1232c43d2402f99621e94382879d08e200bc2928cb10f4a1c143ce847105821bb43528033006a1bac65b8600805f32c43d287050f3a11c401785268e83167422646eb85821bac3818cac888f058c25842c18f2e32c43d28447058216742fd85650ace17fc01783d3096217d60a1806685831e5c65887a5088e00bc3c687ad0e8211643ce844f058203bc3d8860085830b4c3d687410f2e32c43d28447005e00cc01a844f01de1d9c3d885fb0b2a17d416047b18ace159403347ad88c21e323b9c56700cd1c8639082ea82c7058c03345f58f2e1a8c38187ad0d3e1aac16985f50bda161c164823b05d21dca3cbccb10f4a111c01785250e0a1e74293c37108a232e42264447806600dc231847108ee1e743cb83dd088d149629385250b3a11343ce870588b21e32292c7b1006600dc01a85ff0bf60b4c2a685250e0a1a9465a45278f62149c2ff85fb07721ece11c85748a4f16bc2e385bd0f2e1ecc3c684210baa1c7c34f86ff0a4d32e62ce85ff029217ec11c8caf8ada019a293c037006a149c2c88caf0ecd32de1698cb585821d9a659c25f058532c622e878c995f00cc01a82c2995b00dc01a854d0ab632b23d6c037006a150429c87ad0f6212e42934cad8a4a1ec2655c3b90ae932a601586c70d8619cc31a8007034d329e01b83a50e0d329601c806699470c541a14bf597ea0dda650c6290d811c2e01483fd0e162e740554c9f8212010a64ec4c50a61326e1168583076615d264cc3df0899325e0a3808301e932562a58392992715e427285549923021c07a4b8b9716177c0b84c8f82760a0c0514c8d87be11b42264c8b80fa04fc08780f498930c542068c48989f14ec6274c8981ea03e4044844c990f011c0924c31899a30c2642c4770955320e190831f0b4d2f6601a821d17b10bfe166827685fb0bfc17e85ec990315942fd4c7f88ca056263ec26304ed31ee1ce870698f3171c30484770bfd31de29e853685eb0bd41714c75897e1362639c53918e3156c29a4c6f894605c2636c60b0bf931ae0a882e298d3181c2f64c67845631960a88c2698c7150c2f6467b82a2314a0ebc17703ae19ec0c84c6189320f1a62fc30f066d30d60a68c3498bb138c1a24c5b82b231660228c578c52197a62ac7270665314e11c8b9098a30eec2068348989f12fc29b4c4d8c8218aa625c64d035131261dd8342988f097c15e4bb7980a2edc15e4c458666151c1c84c4384de1a3435582e8988312640ac4203814a2e6c0084201840608042f64c3f8c8a135435e832e981312441fc8159181202925d2c21509ce15ec5d281a68c7b191c31e4c3d87fa02aa5ebc70717ad30ee3528592981f065400f4bff87e202525e6cbcd05c52f9629b84bf099a06825eec4e306952dd61de8b7497a30b8c2e38bcd847217ea396c30f067108262e385fa840b08242f582048e5714f42f6472984720b8a33bc03503d6)) (q (ReplayFast.packedGroup 6 0x340628385150a2626f24d8c9b71a0226c2224c0890891356632680a89aaf05d411081a49983052c6604d558992007a6a9c31516dd2ea630a858a830306045d44d51804e0d6c26a832a85630ac42ec4d4f8a7a132c1b785309a9b07dc5f64b0f89d62c3a20cc5990b2a106269ac0211a69352e33681a69a93042c0ac4d478936110c2454d45825e01b45ef44a7894e17b26a1c6090965350609e83fd0149047608e85ec9a7f2eec22583909a7b042469e4619806a05e430c4d3d80d2011269dc54309b534e60108107012934de32086569a6b042462d4c4d804201a46264c39894e30e2576c54115d934ce23386f50ca1187e30f83ca9a6307445ac4d2f8b661752696c1790e2d34ae2738b1297cf086c5f34bb98e3e1a345dc4d298c361c72692c6c50d862e6c31a80050149348625e84da9a3f16842cd841497df00cc5f745038d9a19b227fc5030b3613fa626c109189934761b885309a37152c02383949a3305d45a24d1786260d8a688c1351a2131360228c4d012933be1528b4899ab150426c4ccf858e095c1854ca1994201123afc5c305421d7a640c5490bd9310e12e8c4298e31adc1944c33835619340554be599de03aa5e1c2cf199d2c6e2de82b916352ef625e8500969316f458d4b45842a1c5a593c5a10b4a061a592c30f069e0cda589c175161f088c0d34b0d87320d8c19486cf8d721b3a585c3bd06892c1e3038c80960b01dc08380ea95ff17242fe444988922eea4fdc13500f202aa47ac029027a18e22c6c21b035516262c485e30b19045608a8cc08f331e643918c790b6216d447a879904e211dc6618723191a0ee463c81490472019a47ac23911ea1164477879115fe27b247ac23911fa28543cf8afe8f3318242d885b30b6a16bc47a8799140e2c144fd84710bfe17ec16f8afe960b16cc22c89cc95ff15c457ec2e100cd2be630983d309652bde2b08af58b8a17ea579c5cf0b4d2bbe05a85cf15dd2bc614e8cd481a3172416c80d095df0f7c2268cbd083107e625f8c4f03f214c2576c4bd09b12bae2e7840e8a43153c25d852095d30b3c2a5804704152b9e5948b370a3e2cfa571c5bf0ebd2b7e0cd827e95bb31141c747ab8f5611743c94ad985a61a6e2e2869a95af0b4c2fe47458ea202443a24a99858a09da3cdc1f115c51e1e3cd845d0f0d1eb62df85d88edf0acc2de875e8ed71174230873c8ebf18442ec475b82de0c2a39dc75f0eb61cec230878908b609c43c3473b8e7a1ce422c82710e751a5e29c86968ecb15042f647638c1630ca3afc45f0eb6117439c473f8a261cfa3adc03900761d6a3acc19f09b51d5e57b8af102062b023a9c5390a690ade2a182b68df71bec348474b833a0812399c0390076049a062c2c9007200ec06246938c1617b22eec68f180917060f781eb15d1102656f81ed16490ade01f803907a60e42138c03f007611c422840c582da0492061c0c30566030c02d8271018a004c05e87551a3e1d1422d87a081a3182c2ff40c3856e0314138801300b602f402e82e301a2030c15c874481a317743a2845b0eaa1e82064c2cb0811030e06480c301a10ade349805b002602f406285c10e6609c422d82b68c470b1c01c803d0c451cd62a2820a8e6307441618523087b1c0c35142b78e621d1416a843d0e6a1d2c15b45c18026016c3aa80bc856f0adc2e047338f421d64399843d05aa170415b876e8d2f00fc01e8c708c47094c105440983360832068c03900762b5c54c40c58d261d4c20480d10196031413887ad0ebd1026009805b0ea602f420480c50806106c3aa869301421d6434b860b04c2188c16985fe8ea7016c00980bd0eaa09c434980a10eca1d8c3ac873b04c21a5c3a982d30ed61d5c311c5b50c451dae305816f1a4d1d4e02d8013017a1d543a98c790eae2b64063876a95b300e401e82bb15ce041c57e475380721d4c56b816f0eae2bfc0838aee95af346c57c810715b91d4e01c803b161e2bcc56b8757021205bc58246978d2609c439d87590b6a0984050805d00b600e4171876f05aa1d4c1438d1b057e1a7c34b4a999a3a2c123b5c03900761dac57a47ad81ce00e401d8b0315aa04245784623850e175431187248ee316b43d6476b960e042456c476580b6004c05e875504e2017406180bf0ed60b8c3058d270ee2116c3b247718e761d5c576476b8026016c05e875504e21dac39d8c7908be1e6a3b5c01300b602f4138845b0ed51db61ea83908ed731e43b2c4570e791d8e138845b0ebf116439c473385aa1cca3aac03f007634623a5c60b0e691cce305876e84e31a4c050803900762c2c3af87330eaa1d8c13885e50e951d8e02d805d007200ec171875b859205a409247578f0e10ac3cd427184e20b240b483048eab00e401d85eb0e971d2c092427184e21d1e2d68bc284e31d8c13882cf0d5a1d6c54c85ec8d5b00e401d816b024909c63b1875504e21db4216876a84e316d41308039007a00ec16a8753168a2bac14381530d2e1a64090868d0d5a0234174827103da1d1a3aac757085a1d523adc75b08561db416a87568eb71dc416a875a8ec700f401d8b0d16920aec5a847538b6a098416a8bbc8e67004c02d875f16161a4c05e805d0e6617ac2f282cf05920b3417187528ebf00e401d80c9018604823a9c03f007200f42e0875d0eea1d2416a8b4515d607440f787b717ca) (q (ReplayFast.packedGroup 6 0x1794094479b96821e6c590440988122d0c57281f1164538fe01f8e3e9c4b17942c34de98b3a37a2711c4ff1c462e62579c0f11c492bae1ef8af292b325645754e49844e08b42994e47844e077a722c1d1057935de0118d769c8705ec0f24e4182922eea71fc317003d38ce7198919085a2492719c42b1c6538f605280050e0d38de03a80a492ff25fc2178e369c770eec1a24b0b96e22c2c2c44e3981de113a71bc8d911ba10ac4724dc19b82258a71ac3151c5938ce21789149c63136c2d184c1098609f404dc09b003d38be41f842b107538b61328267003d32d6134826b003d2f2e2e783e304d6169a5a8c5cf17952d36023839092e7027413f4959996a110244ec95911e110a644e895312c610a44b9489d913a10b4215894a962b2d445a682e7162938ae07784529c5311644994e2780fe02042d34d7d897e14fc6be4e2587ce113a45ec8a708ba22f2706c19d041927167068390931f27142168421131d27164e2842713010dee1bd85ec9c47172c27e4e218a12144c463461f8afa187a70fc867031a232270ec315068d386e2858a409c330a9c3754e1788b2228a70ac4591161384e60782769c2311dc57b4e0f88b222ca06dc0db025132163048c849c1b0edc5fa43db87b60f744e74e0b879e019a6aac5cb0b4e131c6aa4275831a09d2332c6df0cc9275622e89d49c130acc3754dd38b9e374a1cac5430729381e511845d13d13816303856115ee161c63385849c071acc3134dc9890e17ea37bc54307250fb62da8dc884eb1bdc1f683ef04e928965718a249c03283422c89e090ab215422c884a95c70ad4571484988ae117442443e9803a00641f44dff8972148a6feca1108b2279a4e3c45d138d37ee58c838e9beb11746fa49d788ba275a6fcc45d114537de241836908a137d622b89d29be70edc24542af855e2d225d7c4bd175d37c62e285fc9bdf0ab46644ded8c7e1b026f5c2b90bb137a61ef8ddc9ba70a8c5e54d358a823482604c54109c1283e21789dc91ef116422e88f69407283c6e949c788ae26024acc9070852239244ec9c712b1226644e8899117a10a4453489d913a3024217888a913b223c216889c938f10bc4a3497f91d210b446e496588ba11644b248a989d62d123b6c039007e017c3b6489b9bd222a422b889a8847271c69a897f0845275e22b89d6938f271c6f58a02938f271c4f18427130537ae210842d132137a6454889c940726bc20f8a028847273c211898c9bcf0edc1dc8db69bcb12ec2a785229127146444948959196146444a4de3911e146445d4da19b420e4a6f0c5e30bf9377e04a8bd502b131a62d5854118d1377628084fd103f0ef41a1480b903e117422f880a903f277c230881e9b6f18146db4a37946e144c28c89b2946f28dc28b89be9bb709040c68c429bb315342c344c98b9a13242d341b58b4216740da4dd784ba2f1a0dac1b50a093756261819709b509d613a84d693a3239c22b88e89007200c22b845b1009200e4e8845f10050bb611d82ec9b2f365c4ab4dd393b2115c4f14dd193a6115c4ed4dcf88b225a26e6c3db07b227f240ac4611029372e37986c6902b116422e88149b93097438a8526941f117422c8a0e9153116422e88a89b8f16542cb84fa8fb311743ec461b84ba16e430d46fb88be278a376c6ed09b509d637d82749b8b117c44e4c0b9816163a6e1c42d08561fda6d2c4bd0b9a36926e0c45d12e528b622e8a2c9b7f11744114bc5978a2d6a37bc5d50e3e1bdc34684d707e609d23e4c45d0f9136f630682a49b770f4c25842ed82a60bb26dcc3d30955170e1e98584854b170c15285d89b6f16f42fd4db590a236ce0c68db184ba09ba0dccd2109fe06e42c44daf884210ac4ff4dad8a9a32b26d5c2570b1d36960d98500899f09546d243238646133a6d4c3ad0772162a6d3c2550b1d36960ce8206902310844084bc584ba2f126d1c5c70b4d36861bb83ad0729367e28985151381367616a87209b3718146bc4d998d3e32ce0728cb29b2f115c4ac415f82be019a6cac60915e9364e30585fa9b2317142824d6d8a9a35b26c7c42b085a26aa6c6c42b085a26b26c5c147010603da6bdc2531af525fe212842f12fd36261f185a681730f8c05c8cb099a33344176463180e218c2504c4591411361e2ca85ec998b16a46624c3b897630ea5dccbb916b5361609f80669b07144450e4be180522f826c0c19d09c135fe214842b136d35f60ce84da9af706741074d798b7a17fa69ac429085610744cc4cf5827e05c2604c42908562262202c40519e92f660998c08826f04dc5ec4b0d80d234d22e0c311161910262e084088e1704f43854c938752324a629c03918a534e603b8d388c3300ac30c41f98bd607e2681c5091a0535de03580449a4f18246934c9f8042327a388c06d0e210d9e1d083668e1b087c3864cc9859a332269ec0211a79333e30a8cce98df0514637478d8a761e32224c14b089135d604e8af095ef181c57b4bb58c0a2ed25b1c22f16c535ce1df823300cd35c61dd840119452ebe2ec8baf09fa13ec1dd8401194606ec26e4d6f88e212c26b6c2d315fd31b62e38c6c9ad7006c1994d69897e14ec26d433b861e0cea6b3c1eb0d0535961dc82330a5a15d22c6c1790b19358e23f8cc29ac318242ff4d5f8a26143449e4d5d8a2a143c28c8a349ab722444c280910ff1) (ReplayFast.packedGroup 6 0xa7c10287510eea1d240e88241163d393e677803f00763bb43da81b309fe393c2fc85a108aa3bd63d084590f251bbe77786ee9de3040c0ac4eef8d9a0d8a148c1b30a02168c14844fb8b8a131427d4eed8f5e3bae28587828ddb151c3764da78bca17ac6d347e5833625ca3f0ceeb0fca11743f04eeb88be11844924eb180360f942298eb1089936fe6df880e9dd3117c22e88068fc71f8c22d84590fc11f8e3f1846112453b961b4846f08993b7e01e803f189d3b66165819b040d3b1e23f82089d2310ec2594e218bc2179c2c748bf9c4222fc28688c09b4301d409e80a49aff112c5c640a780ea029a652c16d095d32863148d3c984304cc5864c0b8d7e1ad2551c06b19423a12461c5ab0b5216b446180911051288e09d8e36913b0fbc2184785890e2c1a3a2c9e91afe288a240c42d113911d64d38d7f1309103e3c284751dd21d14551841b081e302c652808d0b2a166461080610166104c2408ec7100532962ca85991dd63a42610c5e10bce3b7c0334c0b8b56165c2f3803d002e00e401f87550a6e0ccc6d0440f811a17a42f085e70b1e0964610840f007600e4399873702e2291a207c5e10bce161460585950b322e5403383bd081d30860598ee50396038a551c5ab085a145c44ec42f13b511d63c28ee9083617842f383d30956302c44e847508f232946104a6788c21fea44ec5e10bce3b623a2cee91dda0d5c1ae841b1dde1d1420d808d0b2a17842d485e70b323bc47798ef71dea104c0718a670546070c0e5889d150a161c141867b15453bde06e8a9a9deb033454d4ef38b562d92778c41b0b2a166420a80cd15393bbe3a285e10bce0f4c76cced909553bb62d483ef13193bae03185e10bce0ec45ca4ec782be019c0a58ec69dd33ba41f78ee78b5616a47734ee98b560fbc77485170a32279a774c5ab130a144c4c54ee793d227d428a898c9dcb16542cc81450282104a771c9e913ea141c4f74ee1849e159c2c34edf849e1ec42c34edd93ce14244f64745811a17a42d485ad0e661d143c94c218bce30823c2c5a90f0a0fbc4e7478587de16ac2f389c90f0a144c28489cd1c0a272a76dce5b0b09158e2b18c029db311e45ca4e7f804a39fa14bc5cd052d3b5e12f81d105853b5629f84c50a653b4e26285690a653b460a8848a9d9f10045cc4e279c4e007a766c569098a171427e4cc188a633042264ad78a9a2b5a27dc56909f53b2e0ce854909b52ebe3028baf1b6d396e1df8e5a9d8b171c24485fe9bbf15042c24b2f843e086c1098b2e824b17ac0924b0380ea04bc6ef46cf86220d94367832a95ab3b145818ad4810301f4040844e9d930a6c63e45598ab23272763c5e902453b160848ad495a704240808ad2969f2d3c2748b309d8708840d44ec189d23aaa75fc13100de18ea75ec575077e17fa62bc23303cd2b6e1d7834894d72d6416a869c9493182c6c785fe948f29245358109148d2926083810114912b5656d810115a92c0e0838b028ea31ebc3a4818d0ea1057603481091a7a315c0ae4ebb80f2029275cc2c902493ade68a81de9d6b05246444eb386260e8419c42bf84c20afa758c14b01e93abe32a865e848705dc0f582428c33086c30c4677957e2ae433b8abc983f04bc60f80a2848f084c1234ead8d7a18ba620c06f18810d2e1da831d06953aae65483391cfb0024007871698c30d4c6304dcb9b9615526a5c53b1cf9186630c8d4a9d5317ac2c74ea788e2113a752c56109f538260b482c91c113a8e1a08cb516a13a861cc83c89d330ab474c4e9f8362019a74ece2d003e026413c4341898e0d042804e9b853a172413182c50532182c16c8293017e0c1274cc541033e37545bc84db04f60c6c04c801e9d2f16942cf84129d2b119c07586550ddd2f0629e8cc48abb36a42ae85308317062c602429985322f02749c47f193125ae4b5845d12b53a461d7840e982701c46094e8f8622009c0084b85822603da2efc5df170a18341ea4e8d827a0fe471b4e8b874e2c92744c39b07f62c92743c03d045e019a742c3a106260cda741c077025a03aa0c2c1e303be06142984e81826a029261ec13d187939fe187834f07e20ca273ec4bf0a6539ee2ad85869cf339d43554e778ab614ca73ac69f1ce7097c15f4e718c0e2bfa142c26105aa0a1270cc5450c2a095c2c34d7b846634540f34d79858e35ea64ac047192925ce166897297a70b1470c48158c2e2f4a401c8151005314e0a88c52993f01a464f47198c0a35e20ccc54903311a1e014868683a7074c38c4d25805234925d7c5bf175d39be0978e369a2300cc6884cd199a22e8a125c24b00cd35be3048d6e9cdb131c1a14d798b7a17ec11c8d7899bb16f466e4cc78596331a735c5c50ae617f2734c609095d399e64d86009ccb1504702ce050d35398e16585ec8a4f16cc2934e6188fa12c272fc143179939761b4844c9cb708b46854d8f85ba0b6c0334759897a1d624efcd8f131210bc4ef4e59807200fc1c94e57807600fc22941bb852606ec14b4e55815a0a52729c24f0ac61622728c5cd03663772261c5a30b360a4a0d6c4c3032e061e0d6818689eb13d42d34e4f8b9a14024bfc97f11390666261819909b504fe09f8bba9c9b09ac5dd4e4b82860482711c55f1c92162a0f9c1d103e536262368cc2968307ac1744b238b963622590cb631c45217622e885c95cb)))) (q (q (ReplayFast.packedGroup 6 0x8543d54c4b969613a455d4c3380ae2b2c3db8ab7073601bc5a58abb044213a40d54c1388760f5202bc7ab16962aec031805707aa12346098c3315862b040e480cd15722acc1418d569867054456087b701c239a2609c7b7156e01b45a58abb042a04ac03186710cc61e7c0ad8acd05ce2b0456180cd02a22acc56783f903a9015e2bb8b4b15761a2455c8175047607343db8ab700da0854015812b00c603840668acd1566304c3428711158605240a88ab5159e00cc1fc863503aa015c1d181a7158e2b242718cbc98272d2c55d821500c6192c33781a5034e0a0c27184e915862b1c0a48349156a338c1fa8e80980f160c1ea405780ae2d2c55d84e9074e06a4567814f02a22acc1418ac297e72b2429681e6977f01b45d8c7b7156d0a261448ac296f72afc0dfc1bf15812dae0a680bc969f0e641888364801f07040078abe9697070c5604b47989602a20d5c13b00520a0c335863517f619bc00581aa8cd700140038c32848b15f40388211046a08c455d8abd0d122ae45f3866b04892d1601a8179168927ee108822904562aec5618179050618c60d5864d13f50eae2be8630874b2b441d483ab074a2b1c5678ac9168e13146724b4788fe2c625a1c5f9159d2cae1ce8b7a95bb0e7c56546c782a20eec67442f585ea2b02333c3f504461b1c56383af03aa139c56e41d58cda19c45f98667173602a40528283000201e46718ac1158600ec0e4814919d22ae40338abd0456075455f4add96261e2e3448ab88d8f0fd411184eb0d8e1b2e689878b0d962b22363c6c50d8e2e6c33980a50016069a56ac6d90daa192c71e4ab1863a2dba393c727003d2a2e09780cf15652a1e55980cf15991ee600581a48f6f037456047ab957e1ea60e58ac08f4f01c42bf83cc848b07ac12240b181620a4a144c28915811e9601a8d2c8f472b343cfc0e115811e5e02d867a8d970de456246a788962c62340c57b09ce08543408035000e2af45d281a7046207a433a81e30d4e14742aa4681842a00ac38b868102e605e40f48bab15791a260e48ac0801f13941aa839b001e0ce43618688801f0d541cd800f0d131b64609400f801e15f410c80710d1209140f484e506aa0e6c33781a7157606f455c81eb157a060428e8c930d961b54609468986aa0e6c34486df18251e461ab8acc8f1f0334560478b89d60c3c1d4833e83ab05dc0f5818f03aa1e5c73947578a8a095476c45cf95aa1d5a05dc0bb0b9e104a3c4c6071d891e1e1cd849906a60f323bec47b160d1de6750851f0dae1b341b24659826a2e6c32c8663014a31fc075476d8eda139c2748ab08edb2a2c2728a868ed7301c1e44769862e0cca3a4cbdf1a4a1d0e00683368e7f059c257473989aa261239bc9c7130517664c38459133d049622c89c71335016e092805b08b2115c39c405b80b61764092405b824a016c28c84590eed1ab604e8732853b0a743d24125824a1df43bc4125824a016c3b4805b0e6e17ac2a3874908c211743b586ad0e7e1d0a3b5c78900b51cde01d803f08a216b402f803907221cdc25083d48e6f0b3413882910ed61d22092c05f007e00e4009803b0e6e1e1c04f81250eda1df41c8827107a91cde39b87878eda1df43c347898f52144c3d14787807600fc2288039002e2e0c56e477d807600fc22983df00b600e400b82b70a860e445b787890f0e14443bb845d0ef91e262d0859d1d491e1e3c7845d0f4d1db63b68779856e1e1a3b6c05b0ed31e7c28c87788e6f00e401d81210e6a00e401d81210e6e1d0c23087908e6f016c28c80390076048439b84610eed1d760e88759848229aa3a5c5470eb11d2602d87910a261e2a39ecb5b17622d62064c039007a032239ac73508c2117c39cc2b70f111cd639c845d056e1cf2307c547186d176622c879080b7176402d805f002e183c21c83428c37152c5b5460f84e23bd22eccb1b0f5510260e88a6a87bb00e401e8734853f0f7430d42918a8e1db202dc05b05220a946de85e30c1e1db2148c2910eba1d2c204805b1dbe00f43db87b50e920a7c3b481d10546176214fc2910eba1d2c3a48edf0f6e1da40e88039007a070c14f47758c0e161a3aec40900b60a4476f805f00ba00f43ae875f04b2094c3db87b50ed215d43dc874903a2153c5a581c109d22caa3aec1c70522016c3ae84090eea150426d85a11cae3bd23bac75d0f6a1ee428787828ebb017401c803d054a36f42f185e51c1a096a2eccb2909d22d1a204c05b1b4a0a4202dc2910812176439d84bd00ba016c1718ecb00ba1a6c12d45d988120a4401c803d0eea15246bc8ecb033a072c2cd820d0bca17643ae4775838e072c02e873b04b6150426d859b177e1d7602e805b05c600540db875d0eea1da43da82d5169d10263cd8408963f151c26d440988120a423d7c5471a41102658d8edf0f6e1d7402e803d002a1cec3ba874b0e9210240db81bd1a6a1ee4120876905aa07445a144098e761d7420487b5097a1714280474b807200f43a5429185221eba204c775163e00e401e8b4f0392102258fc2d50ed11e6e02e805b0f351ebe58d87af00ba016c77587b50f0614543dc869b0f371cec1714409840a10243a447519572135456244fb8c2a1dc2148ccef1c9e0a443dc869b1dda1ed214fc1bd0f350a467278cef0ed21ebc2e48039007a141c3da84fb05221edc0e581c90536) (q (ReplayFast.packedGroup 6 0x4d4042803316962aec275871289f306c456383a916962aec275878f156604d4019808505021c4c279c1b1158e1e3c55980730026013c625806715960ec41d68acf0e162b22264c3b10936122a1d2c3a716850d1e3c78ab3006604d403980850d0d06fe1158231157e2af45df87a4836306fc3c78ab309f213d40278347074a1e3c55987b7156e04bc0d884c91596312c2718a451582072c0e48abf15723464340803315a22ad427984ed176506c6271822b036208c455f8abb157a2efc5a243a5837e1e3c55983a509f32b0c14184f596962aea1d2c397068e006c009804f00ce33a411c83a515a22dbc56e43e38f1e2acc009804f07c50d1e00d834706890f8e6338ac3182e0a0c55d43478f1e2acc0428073072e0eec1da83af159e2b24565813d006e312c5ef801b07ea0d1a0dfc78f15660214039801b037e0e5c1dd83b5075e2b3c5648acb027a00dc6258bfb07ea0d1c0df83bb159e1e3c5598397027a0ebc5658c4b010a0ed45648037005218e437983bd15a2138c2bc8556837f1e3c55980850036013c1a1834507ea138c0df8acb0f6e132455b812f03622d1c55d41bf837e015e02b8ace837f312c00d834509c60d0c1f183f50f1e2acc0428073148a04f41ce8bfb006619ac55a8abb010e06fa278c64d0b19069632b866f02f20a0c0d244ef977e13ac68c878a851f0e5c03342898a5617cc2d342238026013c625806707662b2a0dfc4f109f2169a042c211010a0a3c5688019044606fc2b481b6837f088c0df8abf042e0a22147c28f044513260098c28810b088c0428ad1051f08645bd408584460844039801909920ecc1de83bf07722b2c5638acf159213bc0db828106aa021455983fd187a2e7474240858032088c10884ef036e2914042828f051a2b0c6bd867089df15c4264c2110026013c033426989de13d2111c04f002608440338abb04462b4410d8abd042200642b681e6836b09a40da84c88c63088c1fe84eb0c6119c610e8abc8ccf0e6c63044dd842a1edc55b806d077a04bc015832109c60d1465e8cd7061a0c545648acf158a343c35a8d5086430854036812f02ea069c33686710ce61adc3788321159e0e7447a84930f4a00dc55e8ac90a5a2e6458c83f50886119a190c3bd080235c41a18ac5061a3542123cabb02ea2b1c58786710cea19cc5cd86c90642091c56783f707fa2a1a123c24715961e8c6258abb158e05d458786750dbe1edc55b85790f0d0c861d4822309d600ac3db8ab7067e0cf4004800d06422b3c1238acb18960d4c31c8a8b15990c866a08ab3019e1e4215cc22d1805091e3d582b90762091c566849b07aa150c11d877485730ec4027805b048e2b3424d87b107a9091e1d88057158e1edc55b804f00b60d5c03387a9157e01b415c8797046e08cc5618abb157a04c417384e917ce19c433786630d0a056c123848d0aee0f5215ccac715a2139455f804f00b6019c10882b91d0e06f40d88abd040a2ae40f5884285732b1c56884e507521edc55b8abf00da2aec3448eab039a04bc0eac0cd156502a6692833680af015c18e8315071e02a4059c78f156502a602b8315158a013c18e80b3159a0d741dd801700ce084419087b7156e028407181c903960acc15c875109ba2afc4a689b7130a0b9c56184210f2e02a456840b389361bdc5b940a98f6e2adc09781c303922aec55c81d51a55015e1dd804f1c76015c55d805b1d3d015e059805715960eec3db8ab7009e016c05483c38422019a054ce3b09c60eec1a183f5081a2acc09780a91586312c3d286c7157902ce02b8acb0f6e2adc1dd8343081a2acc09783f51c76138c1cf8ad1015217e456140a98506356476140578f6e2adc1dd8343081a2acc09783f51c76138c027805715a21e5c561805b0506019c05482330c9e2af402cc6730b19015e3db8ab7156604bc333404f82562d2c55d80571596312c02787b7156e0164567814f02a2052c5598ac3156a338c110828300661a1c1e1879e80b3015c56587b7156e124c1ce8c4b16962aec015812b01662acc0a6814715862ad4110803300b2198c67840b380ae2b2c1ce87b7156e312c0598ac716962aec0318bd902922b0c11082831856138c1a48cbd07ea2b2401b8be097b32d2c55d8c7f156a015c565839d189634441fc87a2809f015c565804f07322b241ce8acf01662b1c5ec8ecf15992f665a58abb00ae2b2c027839d159e0544561814f15660a0c0a28ab70296338c62584990f3f324c60f404f80ae2b2c625812b0f6e2adc0278ac3029a05240a88ab319c62b3c249879f159a0fe45ec80a50ca21ba42308430809f015c5658c4b1866013c3db8ab716962aec015812b044201643318c2b1566053c567849319e3056c649c2e70f5530ae5a58abb00ae2b2c625804f02560884615404f80ae2b2c62580b3158e2d2c55d8063006e00cc0278ac9156a0c740a3814915662b0c0d583f50685312e0378bb09867138c0598ac700ae018c1a28cbd19e102ce6198ab3019e02ca0a0c34d18bd02ce02b8acb18662acc0a08ab7029e2b3c2498acd095a0d4c1fb80b3132130ce02b8acb07362d2c55d812b0f6e2adc0378c3307fa2b3c0a8814b15862ad46718221050600cc3434c3380ae2b2c3db8ab700de0e6c5a58abb005604ac6198ac302922ad40198c4b192618d436183550679324e5a58abb18ff) (ReplayFast.packedGroup 6 0x392a02cc22d0b06096a02bc06f18f501461628298809f26c46818d01138500d6249846880572d7c1ea400f843218d2003c7ab0d1200ac568805b000e2b2c027800f075e019c55c84f50af608445df87b7156e139c0ba81a7174a19bc0f58685157a1c441188ac28057016c0038acb009e003c1d78067177e08ec3db8ab7046e08cc11c8abb157a2b0c17386891572073433b824303a60a0c0ea400f800e2b2c02d87b7156e013c563800f00562b441d98067046e08cc11c8abb157a2b0c5f3866f0d0a359c3c5402b8d122ae45a58246801f016c02784e909ca2aec56882371805001e27a80b3042a2efc3db8ab7025e001c563839b06aa3b02003c0590f6e2adc0978215005615fc5df8007001e2b3401a86390c3a1c445618ac10d02072456884dd157100d61cc839d15923b3c567400f800e1edc55b812f042a00ac2bf8bbf06be2cac02b40078f6e2adc097821500562efc01b8051000e2b2418e83b5001e2b341af87a70db22b5433783f517ba069a007c03715920ed418e8033156a00d455e80510f6e2adc0978215177e016c0078a451d9e2e6465e8b9f07ea0ffc27186a90cd606ac55c828115860c840e240598d121edc55b8499159a068c11d80e10399012e1cd834d0e5900be25f84de801f291400d81b1158e03b455a80870112003c1cb83a9074e0e845688acf1592112c1448376801f004c02781bf159e012c0078b9115a1003e0d88ac7001e2aec27581bf159e012c17a802f0f1e2acc04281a90349012e017800f157606c4563878f15660214025813b15a213ac0d58ac3045608c455f8abd048a2f9c56586750d921b2a025c065005e003c55d81bf159e06c4563878f156601cc0258c4b177e2b2c55f83e3045a089c0558ad1157a193c2758058827700bc0078abb0f1e2acc0428073047208cc5618abd02760a0c608402f801e2aec0df8acf03622b1c3c78ab3009e0fd41fd8acd005e312c5df82f515962afc032849b07c608b4113848b15a22af4275858d0a0609a2017c78f156600bc0d4c12f176100be0078abb03622b1c1118ac3005e08ac1188239157e2af4568803502f222a2017c1a905de00bc56841a9801e2aec0d4828104462b0c0d88ac709d2003c55d80ed156a1e3c5598029010a00643d28717157a05d45d58cd3157207d40f482e50e1e2afa0d4c1b1158e003c0d48aba844706c4563878f1566003c55d8283035306a41118ad105de13a4042800f0e262aea111c00f157606c4563808509d61c4c017c1b1158e003c55d84eb0a9a06fc56780ed156a006c01a8037005e2af456483b708960ddc2978d908353003c55d81bf159e03b455a81b1158e006c03281a9006a00dc55e8ac90466112c1bb8ad10a5e13ac6c8802e8353003c55d878f156600a404286350cde06a45688233183a2af20d4c1b1158e021427581a8801f06fc567800f045e2af411b8ad1006a02141148abf177e1e3c5598029046a2b0c09d863b0da609a4383865d00ca01cc0278223156e0b9c5ef813b07ea122c246815a84d303b455a81b1158e110c22583671591088e007822f157a00d40428229157e2efc3c78ab3005208d4561813b0c761b4c11b8ad100ca06fc56780ed156a06c4563822307ea0fec566849f067e2e34564844306cd088e0078229157e2efc3c78ab3046a2b0c09d822f157a00d4147400f844606fc56782f501da2ad404480870f1e2acc0428073003229143db8ab7025e003c568826905de06dc1408686801f06c40078ac6867f0edc6bf4223837e2b3c009804f04450bd6009804f1896088e03383b115950716669860b15e906fe27a81c5157e06c4563822315a213ac19f878f1566013c0df84f305020bd219fc1b1158e1e3c5598073044e08ac55e8ac3050613c461e4223838a2afc116822305df006401a803717e62af2111c1c5157e08b4111878f156604f40d88ac707fa0a3e042807317bd07165df81bf8f1e2acc09e81b1158e0ff404284e9034b32a473e833e81db03b40df8ad10026013c116822300ce06fc568878f156604d401981b1158e00a4042839707720efc1d9863b15922b3c56586c9034903b60df8ad10f1e2acc09a803303622b1c0148085157e2efc0e2863b0d9203b41dc83bf07662b245678acb034b0c4c1fe8355066d03b655f8bbf0f1e2acc09a8085006600a40e2863b0dea2d2c55d81a515820a0c561828101da06fc56885f9159e06c4563878f15660ff40df8ad1026a006c0278a450bde11ac221844515920ddc29482e305de17b20e2c78f15662d2c55d81a505062b0c0df8ad103620e9456341a5957e03b45df83470026013c14740ed977e06fc5688b4b15761e3c559813503622b1c04280730036019411c823315862af414182bb034a0d1c07683a108862b242b78376837f2d2c55d878f156604d40d88ac7010a13ac1d481c509de2afc5df8557050606fc56144ef838a01940d88ac716962aec275878f156604d4039804f044e08ac55e8ac302f227ec15d82830c620fd41fd870d0aae2b3c566866d189619545658d4701d907160d88ac716962aec275878f1566013c27c81c5177e13cc55f82f585060bd456141c583622b1c1d48b4b15761e3c5598135006607142778abe838b1e3c5598b4b15762b040d88ac7075204d40428033005218e433984eb038a2c4c55c455783622b1c1d4878f1566))) (q (ReplayFast.packedGroup 6 0x83256ac99d08b2268c28989a495a320642c28acf8b922bfc63385fa959b0dc475a84508a5711c42d0859b089a14ac5644acb88e209c43428ac988e2337a40cc53910312b1e2b48af4958b0acc18040f586e214f4382845116d20f9c07a4ac388e239a2560ce3908e516462e2849f0bf60b4c2a682bd0b22148a55fc4c50ad214cc2f18af4957b0aa4162861702de0c1255dc61519752ae630b82c917e12ade29f8532956b06246b44ab388e211ca310c2d516822d622c0c2cf008e152c10743c18c420f042c04a8b8c1237c20d4c54503512a1e2dd8998948b363c27847898a6214dc1198eb689f30b843c443a589f2363c1d24a4384be1a346028715031212d469d4a378bce17842c34a2f985a2fb2506ca371472367c5214a0b807636123a4c7af066502a6505845913b900263a48009015127ee01683a917d123d647a848a865b0fc4012832c93631824735499f8b4e24ee1f383e5003d23d630485fc879b0e7c2be83cc8d0b18246b084af0cee12aa337c46113e90a0e1418683042e19bc34241db8a7e13340ed853291e70b2c56f48cd87ce022a465c03d1ae51ea63d48b8e918b0f7c20948b9873e0eaa457c46f08a122a62fe8e5b0bfd228e5ce8700912b0f4c3f648198c0e39ea3f6cbed07211416167850503460f4c6d38505859e20bc3ff85050fcb14544144505859e1ffc417850f0a091f362e484711ac1141609d882c89df13bc282440581ca1012102c5e50bd609540ce8d690b0e17942f5819d1b0232ec0cc82048f23052c07c43458b8e0c543c883448f9315a464e44059cf20baa05ac0b5080a0b3c40147c7833a09546048587033235a465d8205870e08123dcc5c708ee17fc72f8d268f6f179475447ab88b220623d4ce3b1a3d15ae2b58c9c848b116412247a788b6255a339c7a70cc102d621d80b51909030e23b8bd0816b179421d8477095e31e405a8417075e016c33940b5816a030c61a87228f4f192c380479f88b62762202c2cf058e101215fc2d5057d10162f2847f1ac6171c2ff84050f3d1e9623087c88f4737143e3441187be10423cbc8b708be1f2a202c3df0bd2179423f8ec71ac61e5c3d1844d0772325c2028cb08823104422647a387be11fc6b185c7192e104a3cfc14908e5088603a8c4c843b088410e8b2888230f7c6618c9708211e5e1ef847f1ac6171c2ff8da30f2b05246484791890e33da385c12d0e151e1e03787868f1f0db4758455d8a72157238bc5a10e2d1e2e1d08d168f0b185c652414187360502111c48d04450bbe30382ee8eeb0ab43f243418b960d023b3c3f71d151d960808e828ea314e473b44f58c1213d23a6c53b18e91cb62e387848ab314e42ac40fd828e03f2390c2cd1c611c5e1f28de88e2714e471144cf8a92133a0dcc54103711c466998e368e1f2e646a983908e1b2c1469b8d3883a7112c0e9470b80d23bc2380c1351d7519be325866f0f72323a37dc2cf1c8d1bc6697825f1a510be60a48ce885e30bc417c85ec8d97184c6dc46c795ee13ac34d44f18c1613c2354c5ab0ec91a262418b06836306c46fc88b88cd7185c1648ccb038906c6335860903611a1e21f8cdc8d0305ac25846718b5632020d8c1b10ce210fc46646718ce2225233ac2d5057e040439041b18ce219d425584af0e9a19dc0d88db7119906c63a684af095619dc57a8671036119de1d980ec8ceb366c24f81b1119919ce63c80ed0e4519c6338866b0e9a0c2633683d30a86184c0b387b10bf60c242c585c919c119c6338866b02da19b2338c7cd08c2228a336c6131b7519ae2388e17115d19562388db6837f0b1c30a81be8c9f0ecc6034619991211422edc5db00ce121452445db890615b46c9420598ae08122c7cedb0b1d09ce12f827285772ca415d8b3082f305e430c427784ee167c2ed44f189e217fa326c45f0f7500be29d802e8c77098438a463188fe2bba2fac02306523ab402245ef834a16843ce45b79bfe1774380459384a21854055458d925a117449d455793ea14be22e8a2e8a5304bc0ac4503896e16dc2c944f99b1e1e243d844f58b8a11ec279c5710bf513c630583050606396c2fe40fb81ea03ec0a5844c89df320c1a144eb846a31aa26ec019003a1bb4199449f8b8a17fa239cbcd0bfd119e1d1849108cd11ae6208bd517fd11a61d18cf287ff148c21e82bc81ef01f407b43e38b5a38b42d343a58b8e181c2fe404f809e35741a385170a2228ca1a3cd5d068e28ea1cbc4731c710d9e29e8d1c868f13446ae8e1a867f00740ef81e50466353a190c37118e50bd6011806902062f92177c55b0bf90a663038ee0851f18542a28daa85130b2c716827c8447088c39185b30b6a23cc2d786090bfa17ec23e879508f60b7c033426f89b617ac63e426984aa151460a42578a9606a2123c2d918f1091623087ec844716cc2d885b500b6091411185610ace159447d8a0b13f22bf463c42458b6214644cf899b0b5e14642da824508fa358417088da848b15c42b9824380b6019a117c981045311843fa42238f32283210ac03f076e342a0eac5e30bd60c0a0e9c14b1be5071630b82c90ecd06fe12b83028363231428688ca835730bc13741a98b5a398a0d3c641012906961b88c76834736fc23086fa82eb152c5a6413b8a92067469040ed847217d2059c07d1709003e036800e81570b2418340858292) (q (ReplayFast.packedGroup 6 0x6cc6ba88c11bfa26dc2e684711596358420d871705a624fc6978ea70e3e039473a48ab88b222aa4ddc459126126de4db89a6919b03c446649b7935e11744f349b58366173402d8ea2936711744f249b188ba227a4d7c5190055269e4d38519144126764ce89e4935b3ba440dc81b08c2276a4d5cee908c2206a4cec461104926464d6845d131526061f08d5492b3222c22c888c8eff1c243bf466b856619aa4a9c2b30eb5252e2a18cac9243096448dc543182924660b78ac4922711b446248f38fa6118446c48e591b2117446e48df8a861d1a457c61702da02aa3c2c2a711e51d6e30b875a8cd705b4062866b0f0908a6114899c9153236422c88da912311844c643c187821fc2423cd1503c9036e16a80da8e7f11f439f48418a86381241fc1d11bfd20de75e85fc8d0b1a142fd47ff8492019a3fcc48700cd0bde30582f711511fce16c879b1b1d1f2623e85750c011e0e7208bbb08fa3582279c5c7090e13ca365c6cb13591dde0c4808d0d620bb23b0c2df13611b2e22b89a28cab0dc43e4455d8e4a1ac438f869f123226b44a5855d11b90bb65e182ed0b01163e1678adc810b2b9423980850bfd13be2d085a509dd12ce1c384b287831ffc21087f2874b150c1e986cb0b1e12ca092c4710e0900ae58d8125130a00ac4c685430eed0496092802b074a1d845438708874b1d840158543024a181c1648b690bda395c2ca8689074a049401586070ec2150c16485ed0fee09d427d8a870782108c220865508ba26ac41f888f03a2063454a8e4315011d86092802b0ec20c243844761824a0f0401586070a8609d43a38309064219543c187f90ec11e0e30383df0b8e11fc7498e3915ee32f43c147f9884611744c889ab111e1fe41ec85b316b91fe669789908643150c2ad837106420d9c0c2859b04620bba184c47104e20c223fbc2c90c0e1a5c65f85950d12363c17747df8ab6181c5ed85fb0b3a166c2e4844f19a61d423a0c74115911e0e4ac847285570aac5a4477f8efe260a0e2c5bd03891dc60728d628e13118422e87f680572c6c01543d786e211420e2c43f1595036e0e883fe80570f0409280db07ae2634384802b08e21d82015c98d00561d82068c54b174100ae06888e504c2182c3c187710d5e26f40e284b7079e363c524802b0c021674423854d1d4e1c14072873113811c264c687090ec311744d74709931a1c2423087fe8e131824238898d0f061d844a988e504c20b543ef88470ff2270425c81d10e120ffc1ec854d0e4626623fcc47106e214ac3828451034a16746698d608e1312e40e887088fbf1824238861b16da165456043d7824a1f7c4c587f907ae1f7c4c580db078204943cc80d111c6098430587810ee21abc4dd81c5096e0f3c5248d8f0056167430088451d4e1c142a680e50e6226fa1ebc7df131604941eb87f988e21e621ebc3c10fbe262c09280db07ae1e6622e89ac8c770ba40e7823b15d10f5e1eb841b08422b2c2e3899687af18244a8878107ae238c2e48ac91ac208e41708e0b009e13d42238aee87af1e645ad871f0d3e0afc5ac80e5039e3a9c2f783d7137e12e431d47df8a26036a3bfc45f0fe1157616a8b5905d2073c11d824115d220fa0e2c16f1add036e09289850aba19544c2877f08e21dc423087f9059205b440a81c50f0a30dc1c480da8d5f171427a8a488abb261432a83c10aba224409289850efe11c430484610ff21abc3b0c5c91ac20b7c1708e0b0d011abe304847104be26dc3bf88df0b6a013c2e284f51b2a127c56584730ae6106c0a48447178e1144046837d010915764c2855d0cab11744d3455d8b5a25344da89850782182412b8841048211843fc82cd0e5626cc0e88a6b1aea237a1e0c3c11242049448a855d0b7a1a24302876108e20f4c38c84470e6d0f0649089150ec204941e0855d0b7a11c438c8d9b05ba29247058de7115e205464443c19236247c4908915024a157448985a90c0a16f43b084710caa1c646cd854d05a611843ef861b106e09041e082e11c16111c27a850712390f06489876108e6018c174844707821aba490c915024a24844c0855d150f11c40b7866c930324542ae876108e20c22490ca8712411dc62ca859908e23b946c78d608e6f11843ef41c5902a07141e78d8e8abb117448c42238592318a092cb1b15aa088c2ae8125130224544c2898d10761cdc2a1860704a21dc43f8888b01ce06342848bf915b2261a4d0ce331241164e1778bab0ea104961148ad504460494128c2b70c0e150c16485ed0b2a0f4c3be816d102a11f412885930bf22ea22aecad504ea15744ce422395aa150c1118985131a1dde3bb85091c0a261a4cec7f108b62602111c2230249157656a822904eb181c30d859504aa1604574817b04ea0f760f38c57046217f213ac2cf0c0e186c12a83dd15d2165c2ca855b05de15740ec8c010bf506a630381a884472b5457e8aff160a267422c89a5111a20f4111827513412c162a186070e8e08a257fc2b707a6150c303855b0b162bfc23e847b18452bfe2ad860709622f6c2fd85c91a092bf656a822907a6150c303804702ea09546d48d2317e92bd61648bc095df11843fe4ad596362b5256fc2d518851f2629e87c8845311641144a879236144c48f470984c20af41ff86a10a9a1c243918a8695ab2b544c589850a26263256ec54b008e) (ReplayFast.packedGroup 6 0x1e0c0778ab2822b04541a2819f0d09045608a834509861b2c340808100b611640bf8229052b106c2e289af1596263a114c5d112fe277c2148e2f048210244d0417f88b2108420d84bd0b5636344cb89a30b96151c675891307be323469080af02fe38fa08ac34509861a0408a84bd00b608a422e89590f5e378a114c34509861b2c3408115010211741148727097a020402d87af115108a646e855d16b504562e88081052a106c25e870908c208a41e0811508da104214ac29508c21c9c3e946818d96130c1a280810a321a043d28081068a130c28c8681097a016c22e845911761ebc45847a5885a146426183450102117422c87a50e4e12f402d88fd0f5f151c08a84711a422bcc4fb47a5945625c4482885b09f224e2393c7a517891a06572842d0d011b2e1a2860b0d961c9c16485248e4f10b43ee46cb904e130c1a285ab0f5e1b2c39347af904e1f141a285ab01021b2c3d78189178a2392413c7c50fbb016c384822908e21aba3e2c7c50592182c29283448f8b1464261834501021f123eccd8f18f11f1657286818d021e960c487ae8f4716ac36547778ba2277c76b89a08e4f11746f146cb8a8e2802342c7af06891a065e284610fb918c6474845f0fa916ee11d854d1625130e1a283e180b639921ecc4610fb10dde2a0833106ee22521a2c0810ba20f6401585170a3218c44208a0d13ce242c1a289770b760f842a588c10b5a0b2c61b84c28b77218427c893e868b00ac28c85171082279c1ec8a050ba22834318860b056616ec1638253061605bc0b483448b77146428b893f10c2182c28c85170102242c2dd81d108ba28842ea871f08b21a7c37f8a1108e21642318c5170be3109c21689c889f3074439e44c388ba269a1f0c25d0b6a2d6c2308bc5178e1c943bb882687b300ac28c85170b96016c42089e708ba288421d89ae868b3ba44d3431987d60fb216cc9e708ba288214ac4610f890a4e22c88f8851b250c288891e84df130408a408187b2016c04084bf0a7635a43a68ecb1baa172413782a3052909be29d84bf0b560c62040c3d904de02020d7c5110a1a211205cc2cf0ce102c61678c36815b016c6118344812f20ec288884e8117212442a408187b20204045819d0546172402d809706620a544fb40978b56151c61b86090de20a8c2e4805b09b2168c26082c1015a270414981af05b2382c168838d0d02025c4668b9681170f6405880810c121bc427c85c900b62c7c2d085a3017206bc41b828d00ce11ec2fd83b307721824340805b051e1a142588c8901aa022a0b8c47b00cd020615185c907b2016c04081bd13820b044fb8115866233aa05cc2a300b62704160408187b213e42e880b908820f8458f85a30b420a8c2e485ab0a8e0a3c05689c1098606bc16c82e10d96283c08a85ed0be2113c04089b2822b016c03381711bee045407143e1816215046ea82a30b92253414ac26b052902c62a083e10aca276c15185c900b634ec2d1806705c202c227cc3d90b9206cc05c84f907b212f4675415f82be04a227cc4bd177a0c546ee43e18c0e016c2c28acf0b0d0d1638b8cba85171e943d140b987b2231c2e485ab00b6287c27c860918f211dc1a280b90c62065c4fb872707c20a2c658463181720a3a27cc4f9118e18c4365428f8a8e0a3a50fca1f0a8e0f6250fc3d909c213642d181bd1ba5276e16f85671ce1231e1ec85ab097a2f2c0d983410a8e276a449c8c70a1a224a463c8970a22231a14ec0e51dad09be151805b033e0a741378099058128760568a0f812e2332500c61716cd27fe49d844c93f3067c764431993ee38fc18c87888d971b2c28685190bb11b2e3658511144d27de0cb801e93b7016c4e5cdd5003d20461e784b085fb0bf42584295815a06f414a4805902220124d9ccf501c525d62168a0e929b016c00f82c106623352147c05b09c20cc437641bf999e016c70c828f0cee06fa3d4c4c10f511c5e1e8806687b3016c38b83d90c2617243be86f115f922d64e4845913ed206e4e5845913f11bc62e482e108fa17fa134c61304d116ce22c89668b63106c1d244d392ea14444a643d9960a26cc40d871715a2134c50e8a1f13b616c425d8b4b13fe35d46d783d9126a1bc445a44d3960a26cc40d850913ba2d2c5008d750b6624dc26988b6969713e438b4b478a2e360a4eac45713a926ce582802b0a2e14444d94b458a9a39c2568c60700b614e4568481b968a206c5a28ee895a3156c56844f98a860a6402d84f90e5a019a404c45f1011228645b845d11412d162848b05168a207423089dc968b1424582845f08ba20224b6c96d08ba25725a1c9d308b6201a5a0c9b314392cae0c28534962717ac7124b0f862a207a583c4ff09fa0eec7364985932610844c2492f88b2117449743a580b6184c1d24b058e2e210602d88408b87184c2a185c295ff184c48d4afd9846246a4d8c9b111692b762898add101b278422f880c95cb11843e74add8a26208622e846110412b664158ad588c227b2269c3d9084234bc269871e8e2f1c5c38ac5170055134e346825f180a134c38a4a27944e11744f64ac588c22292560c8a508ba22ea4dac96108ba25c238bc5d1009e1c5c15189b4935f11dc3424717935e1c5c413846113cd2a1e2308459102d27061358e548e2f174438b804e8d0b182434249b78ba2013a38bc9af140a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c5e8448989121fe226ec06f16050b1e13882c689a712f43d444cf8c123a42261c6090e7d0f362e389ae80e301c41e64015802a137201ac39d006913060378666896b09bc37643458b3e0d121cac3d30729125630486f0890f0e643bc446780f21962223c219117104e609c8e94885704cc23340578266015a01ac1330069109601b8e8e849320142158425100108364b7845d12bd079e107820d0492079a217c14908a10d162d283451d4d10a62b88a44882315842e28af70d8e2c1a14dce0b096106ce131829b03662d421f7c3ef08c211643eb43ef91ce116c3ea43ed9246115c49243eb91ee274217fc2ad1c5a0bfa1eccc6d090e363a1e0c9430a1224fa1bbc90108ba23aa18cc5c5133d0a3e2e2828e85ff3a7400c8e12858f11c427a86091b2a15cc223429d940a142450342958b8a13d45224293958a1f3a147c57309f90a362e28aca850f14340d7c1af08ba118440e42599cce0c1a121c2c704a6254a104c8211019081663c87b30e4506de244820882ab12ec3984115852623aa04dc115032a026a08ace2d05fd026e166809b1c5a09e2056c3d90c61025e08a80ad012e1744027819f040a02b40aa8115036d055608a80ad012e1744027819f02aa081602d85470e41055628c80ad0a22045441585190a222b52056c09702aa02b41668286815b090c2a08115012e081412c86130b86159c2b2819f16f202b469d828f06ee03cc2d08ea684b305543bf42438056055604b8115040a055416685110a2e02042a18c69121213ec12c841b085e0e945a3420581021d5c0cd825516ae0ab40e641558a22145c04b811500b6150c05881551baa25341338e9882ab26ac4f240b180b6184c2e1891b0aca308c23e81670cd9025e08a80970162055401587090b5615242308243059e08142868c370f31081608a802b0a92118412182cf0b5630dc10241558162025c0aa82cf050f31a4015420588ba26a20aac09704d205520c5c5450f8d05563bf80b1812e045428b85190a22055451989ed0b5615245138461016220aa0aac09704d2025c08a81550316144428b820513c908fe0ce85808317062c102c5ab0c0e186a0c5c1150c1d055604b85450a22045404083c103161f2c45b8ecb040a09546c0819d099e13041078b5716160e1c0e68abb01c203744428155162d062e08a8511035e04542888081085a062c20841b786321c220d7c80913b9062e2da8dd70122117440e4097822a08fc04b81b70836062c1d288928317174c20d81150b620a54146870908c2090c33582870a1a06bc4df818b12a10a1e4dc88430316253a121c7fb0a1a1ff20dbc097010208fc08a81b70362224c418886b10ea13e4309892110fd06de04b823f022a090c1438709022a0a542da828d053a06dc6eb83eb0a1a0fb425d89be853b045414a85b502da0b241f7850d035e0a744df43ef93720a744214287847e090c04b802b0a820a641434243812e04541218709022a0c66533850d15dd0a36146850d12390a5604088e10a1a238a121c097047e184c2ae8243107624544c484f91242251a121c0970aba16d401587371bae175438f83eb148506de4dc8843123a13e44a74097847e045428c8511012e106c21683a513d9025e04b8511047e045404081b1112620cc43d88710c2613e44908884812f144428c823f022a025c0db85b504860a344328a3d09f225ec0b682c90539090e0db829504860962143c61300b6170c1e9891b0aca111c23e8c228487150414c86130102016c5dc8bc5011a06246048d3b0b361df40b1824308fa12c41c3808484b3144428b811510be28c449e84f909a506de28885190a2e0454040805b11da242448785410c260a6422c88fb0b860f4c2388565088d025e2888519022a2b6408a82870a22145c040825913ca06dc04b42599772096404881b710490a1e2888081098508fe08a80810ba20c6425a85d31c5e22644bf89a113be1dfc07f818b085238243848d8d085614344d4418b83a209745ac82d514d61a8434f823f0d1e1a643558ba303160a1c17583ef092a2c0a25ac319096a222c22e888e896b0c643408685005604545dc8bc503121b2c2a384db096a0fb41f58709930e14344c546cb978a06240158d3b0c0e12d41f686cb0e1220ec48a898909f2251a384c3eb17711a1604088e48d030c643bf455d810223ca18cc1150a2225d428881150aba1a0445085110a3204545138081022a181c288868517722f140c48d3b096a1b2c18c80968d9734ec2a08bac8d0b23b422e89028d03144428b89e50c1f11745a3455d8a2204543cb81150782144428c80810986289c0db809704b316d45dc8bc50baa024438f87250f821f9c3f7869f0d62188204bc11513d6257404b84f9125106de2a08dd504b22f140c482b3039a0a640db44c391da104623087da8783144428b899c868b11c41a2429d97921754046871f02461a7c14e43458f2a358214ac615124104561a2813b068a1d2c26181150782262c41d8989010223644458685031236c4348867f052a251c12081f312290a561e081151116020446c8685031236c43458bf7178a0d1402d82950f4620ec2e8898308461ddc3b889c6852b1fc43bf845b05290f061a2874b022a130c28c808111de0d1402d88a507821a140c48bc50836109c4e685cb135d0f064f0842f0e4d08a62d5860e82ff) (q (ReplayFast.packedGroup 6 0x61e1e8896281ab01741ba82b70aca0f4c2a18760813325e44a08a3513d224342668a391b9a16e41308c3a80bb01742d6860280bb017435281870b25017602e80c9058a02642308373105d02664f4850713e9017615680c9033e017435281a30132151c30483ef08e209c406a82c10962137c1bc8cc10c3211442ce81491ac101760cf827f0bca151c0cf85ad0cb21a142d2859f0b46099413383310ad60172352c0c90e6d180e165854b186e164e06481a28a7f1c642ba433f8c0e156c19f82ee89d728e451d8a351bca1d1451c44cd921a28e44a08d3110c50f6e29b85310ade341a1e8c8f113b2273c4f789e9125a0f441ed82610d4a140a1e8c8f113e62144698892c83b711c457985a50b3e076a1b9c82d0a0e20a202ec01f00ba1e6c41b42e388fa0b8a154c1430bfd0a262ad86070b160df429841db8c1205fc75341a983be2eac03080650ade23d4301410581f205240a585fe8193041404b81a90ad2076c26285c50a7e03240cd85ad1a9e389c14441a98ba20aa402781a902090dbe2428e38867f31ac2fd4105820a0aa60cf827b9ad2025a122c3b90c3106de00b83331cb104161228105012e1a5c303855b0e5a06dc6118818848b041404b82ad0ba216b41b98973048a09ec132842306de0dd213dc2ad020a025c1b986970a72156c275827b01320aa419f801e86e7041404b855b0a72181c2c281950642181c2ad83d307a20dcc3a8859b05de3b442fd43739a0e2eac030848b17b509160828051012e14e42ad82ad0b5a25cc2c982450032099426682a90a6207741b9836f10060dd65f6839486e71a5c3ef8373090a019a122c9730d2e14e4303855b00a213ac13d8099055230c400f8bab1c8e14c45ed858b06ea31bc58a82448b27164c13285448b2713ac2a2c0d904f513ae2cf85a30b25109e2138421085a265a191caeb06463a4a14ec7550d8d061e0c3829c820b0204082429d8f9a1254238872105be32ac30c41878b92098c2d6849508e21c84138852b0c32267c6b28195030d041637880970b5a04141668776820b1bc43c28051012e1bc415f8105083618243dc8513053a108476e43ef868a2b0c565827b0b3a322c75342bf8b8a15a426284eb09f9041602886f1012e049437687e307de091416a8b5b1b3a1c7c392869f0d620afc17481050a8a0904284882a8de30ab404b87890a670b3435686f089d713142b485c516c62afc29984eb1bc117be15f85ef16b11e2656e89ac8783357c1e047698b8a15a43b447858c12025c29e8747024a1bb22a2c7bb08b21ef2092c471024a2b342a2478388ba24d23bcc93908ba24aa3bbc53d186d02a64ea80a88ee3275c70045ef839e03942f74397872e019a3b4c4c519ca2d8c27e47618ed21fb23adcd0915b61612227c41f101d03ce079844e8e9738fc1c8474592820744431436f98aa0ccc2cd836e8e6327cc3a5892c8de3026c265c4cb06df0cfc1b74481845a096a23ac47509021d12122c2450de115ae017853b1c7e1e22273c5c70ada37221b7c36f18ed0d06509845913d10b16416846113dd0a9e04b81a282cb33f44fa40518e620a9c0b28051058a05a44b981c709cd05965e982c501a6059413f405180a20b1412987610f0901463ad81bd038e1cec5f68051058a1dc413c85a50b3e38b41a0877716e615aa3bbc4e7018e037c20a47718eb6071c162876181a6139a3adc2c504fe034c273873b15320b1413f8e2d0b3e16945f6805103820d0406c80c11d2e10545c0856a8dd7218c28a88688ad732f471a838e840b1c8c1d9820485571314121cb231302007a028c2ab054e090c0288ab9038e25ca028c2430882027402844e78c160c2a028c2a704860b14028827f04f2071c133816906022dac07142ff91e2117448342599b1e096213bcb99071d090e15382c505fe09fc2d68a990b4609dc2cf873b04ca389c1b78243054e0bfc2d68a990b4609dc2cf85a50a7a1e22121c2a7058a0bfc13f8a9904ee034c13385a504a6090c1808d0d0f3a200a17fc27702ca067c155804f058a066c0ca873b05fe131429e836f18ee15ac0ef44e589ca139c2748b5289cb2cd42728b3e8b1338fc63b45358466077a154c5330a6a00fc618427784ee0b1415486eb02cb0aa430a82c5038e0c2c18181650e761d6c3d885888eb719dc4a546eb84fe034c375473f963a2b840f78b2884ef09dc398c2c5054e2af40b7875b049a185c39d82dd087f1fcc705843e84ef09dc405443f88f612c213bc0970e620b1413b8229005509de1628abd05523a6c21f82770eb608a402784f505ba0b4c39f854d0ec211843f2476193d21e4c49688f10972092c13083ff0e970744428473f8b8a2b2439bc73708c21eaa39bc79f101d10fe13b866f105d09de16282a90eb6185c21f81c704ed1cc615581a28e4f08b42ba45bf945611744f842b18b7e0ac2390c5c915911bc63d387ea8ddb2a1c5a146cb892a13d43b080668d8f3a4c6b1836d01e2007a34ccc0511a51a160cf8cb90cb11a0621d83cc8cd711843df466792ca365a32cc2ad196d0c6625e83188c63168c133826509be0cc400f460f9ba237d45044427939a109c4c545f180ee05e22e9c5f11309170e1e98d6e8b6321dc22e88788ae3308c2c5456788e236522b2ce99033e168c69d455d88ba22022a2c59d1ac113ee30388de89f331e43048477040a) (ReplayFast.packedGroup 6 0x1e74229880b06c20bbc0c4833f0d221c0c29081af0b8a12f40de8ddc867f079c6d880ac85df0824690877f0a1e06ba175c26f053327dc25a40f39006150c39a8607058a26b435482eb05320f9c13e8195090a03ca0cacc2303290b161328b1b0345079e67780810345067602882d0831719c4765859b031637ac0ce8d690276079a157c421085a06e20f3c09704a214140f3850f0cdd0a9e0ce8ecb0b3635a40cc8deb054d07fe2d580d083cf22442824099986e07fc04c41999afa011c1678549033a06640f34251928a0abc162825112fa0bbc48882d500a20b8446442ef858a0fbc16982af00a22324128897d05c30b840468ba30d161a345fb86ab0c76311a170c047059e2f0c093815308090abe02888c904a225f443382af146a387c602868d0d560b84520824115be0ba448882d307dd0b8602888c9055e28d470f8c050d162fdc4338607067e0b8451f81d1068e35b462342e1867e276c2e486070ab614e41778b2b0bf60b841db827e867f014446482af146a387c602868b17ee219c128897d12222d6469881cf147e1d4429c859b05320cfa157c3e500a209441578a4118d20b4467f87b508e22bcc17542af84a225f44338241055e0b4c16a891107df27bc22e845914521f3450b42af80a22324128897d05d21aac34f8c47039e074451f89ef097e06941574251858a09441f2ca2908ba27ba1a3c86703a2232470f85b684a30b2430b8525137a09441a343df8aba220a1eec335038213921e8c51d06c90f262bc83c8879b111409c43a785720efc25842b1856220d21cbc5c71b250dd616485ab0ec50dce58d89c30f0226441b9841b079a109a1b9cb1b1386020401580971ad2062447185b50baa1c7c3468db100a2225a0dcc1b916360dca0dcc375132e06e44ca8b1b0a1a26621bac55b04c6264c6a584bf0c0e3b2c131899303eb07d46b4424986f21d320dcc02b0372266425e8b1f03922d220dcc1b90ad2025a0dcc375072e265c2ac8b99049206e41bc8aec849309244cc826513250e5e1248999072e144c4c9439786ea352c262839316421e321c9c13b00550dd61248373812e2662124cbaf00550276124809c868b21bc22e886c866300b401b83a10c69077e0bd8e430a720a640ef41f582f6077c0fa8e430abe14e42c3402f86e2325401740f581de03d2129c6470d7e0ff41d387431a8108fe129823e86472cd41d38b3c861714fc6db430784be0ffa17ec5c91596057c6b7402f8a8e12fc017837107b50bd629182d316890bae2a08dd504de007a171c4bd04de394216fc4bf06cd0b36333824101150b2e1988cb4858328b44f942b190a202443e1428f851e19ac42542af88b2285a156c46f06d2186214ecb990e1e0e4a14bcc2512310a3e22e864c841700f401c820a82bf12542e4815e8513395c772806684fb120c72e42798a96188c164860b175a2db40238bc31d7201f413e8279060d09f672083670bf21c12133cae904ce160213ccd870bfe17f40a5822d184e34fa077c37101de114212cc2c905660c1210dc279043603140b686170592205435783cf04b109e630b82c90e56165413c821b88f611f410d87f3115d09e60628815079e29220b4c2c9056605a2133c17b07b9099628b826389a200aa12bc61709ce1f62126c5690e45086e126873b00cd08163048e6083f3185c17e41e58b8a10a20f1c311090d076e09682f483b303147728396836b086430f41839c7e27fa0b4c169061506062e68bcf030207940f18637108e060c03281b5052e102c27741d78ab6352a0d9c47d02ce12c20d4c21b03ad066e09e8710832b1c5c3db417f835207920afc49b1c160b7c6b040c98ade32ba061cd1507b90276411880f083a204a04dc37103f10176305806100c60b743e4405180ba057c02e809d036602740bf847f0eaa0f7c1568051089a0db404d4051819202740bf8051034631e43048d890292030a0bfc17f0192280a0bfc09d0c12014402e87230ad23844064825702fd027602e809d02bf1814158409d813a098c6f781d8813b0ab40ec8195059a066c356809b00ba25cc04e801b07ca0dbc05e84c708820db4071844d08a606f40888483051e057a0ecc1950b25066e0648a03032b01740ca819b033f09c4365419b832a35d4352419580a206540cd81db1bdd066e02e860904ae1da40288411019205fa0cac05d0c12032402885c5055a1cdc146834504e211c43c7849f08e6052475383e7181e15120c3c6090ad23b545638a8b03b20b8a06ac1af0a9e202a02ec2af00b90266705839080bb032406a809900ba13ec16685ad030e098c57889f91d9206541918a03040a034c26741878192017427d80d500a2026427c82ad1992099414e8a02813301743ba805d1aea017404e809882ff05fc6e7817f02ca38a422c88ff10ae1d7450c417f925a23c44b1885113ea1cc43ac40998192017427d80d500a20b34399819f055a09e413380991dc605fc297845d0a0e28a20bfc979099a10f427540998b3e18240ed817f030e026409181530335067e0cf85470c6209f20cdc19b08b223fc13089328337373c0cd845911fe0b54499419b9b9a0bac22c86b1142e140c4fe40d580ba1dd402e82ad0a650176156805d0c0e150c06a819b0596331c3ab82550b3e168c13283dd0512083a13fc5430c0e156c34b87170ae1035606480d50345))) (q (ReplayFast.packedGroup 6 0xfe41a183bb167905ee24c848f16222cf41dd8b8c82d31c045804155945e0e3a093c499162103d63808b0881e301ac3b5804481cb2cb45888b3106021fa206dc051013d035664b8b0081a30e6459b40c981822c0205fc0f7161102a62bf8b3881370e7c1e4408b86be2cea017c0cf1601007e06a801f01ca02fc07880a90116032400f81d114d600bc06885470476098404d860d0b0e153406d84bb0e8e158445040a9803e02a2068c01f01aa00bc06880e580a22b02017c02f012e079a068c0510c1a150c07880bf011603240e88a6b047634c43518703003e26c46ec8dfe8193007c06a802f012e026c2df81b10582150c3068746803f00bc04b80d1003e039407880d5011600bc05f80971a621a843478db305b2381c0aa8c6301ea2d0200fc0e5017e03c406a801f005e025c04589b5019237044b581d118c606346d986910cfe1c0c0f985bb1bfd039606a802f012e039458d855681cb007c017809701ca31a42a380bf0502049c58d80f1017e00bc04b808b058203d412841278d361e6c70240f584c2074425d8a6b0b76036a078c02f01e1035601780d501e3025c58d858c81ab007c017809701aa039658d8dc081ab022c01780bf012e090453581d101a32c6c16040a980a202a2017c08b03d214f404d80d506e2034425f83db005e313c16f80150a69034606a8655017e007c04580f101ea0394068850712d503d607880d50caa068c283817a81e3022c0f4809b01aa0c8429e80bf003e1de44da82d90bde099435085570d1e18146d987471581035629e80bf003e022c04d866701aa0b54078860f04ca280c3028747113606346ed8adf0ee208ec40c40f1817e007c33380d505aa022c0f480f103ae1dc416682e90d560144346889b156a3012078c0d5003e199c05f808b03d2073c53582410ee2181c0fa40e584820b5434e85ee817f02fc07283eb01362c6c17f809704ca03c41bb829105d5039605f808b03d20fac190809716360bfa068c01f12d9032600f820c817f02040648607017e0a9450140bf8192150c02d8e050c0e0204152809b09f6022c45e858d04a202fc6028189031a065470340c98102016c04d80c901a233bc2ab82510a0e381c175826b1439034604080d08193020406480d199de280a064c05b011607a432a80c90b56151c25e818109b20b2c0d683188193020407280d101910396677855681a30344045818d0102007c6778dc10b1a0b04120816881a3020406840bf8d162fdc34887031406163404581e906420b0425d81d1017d034667781e6819333bc70340bf85ea311a054c3df003f026c05480bf012e007a05fc60b0a7a0dc407a8bad16d214c429b8e2b1195007e00f81e7056a1d7c05f873b0136088c57a801f00a206c4560834504c2032405f808b03a20af43518703003e379457188a08193184404d82c905a60c1418185bd05ed02fe072801f81360dd400f876f1c0d007e054809b059202fc30585ed16d2395c04d82c9017e3314045858d003e0b0406480d105a6165415984f0803f026c054808b03d202fc26580f100b630c400f81a503ba049c2ca85da824f026c16486928193026c16480bf198a163412f80a901360b24662808b0b1a032416987f7058212e40e88dad07fd0326054809b059218545b48e571b0e185434485fd06de1dca05fc1270116063429e85430376097c06481d1017e0b4c5db40bf811607440c9823b03aa02fc34887031bfe15345da40c98b7e141c06441bb8ef2141c57181a39252117449b419384be022c0c681ab03e5049e045818d0a7a1634160812702d307cc2ee867c824f026c2f1823b02d1034625c81d104be063462383ff0d421a8c34786f90cfe09cc26b81f307e615ec4fa40c98192117451240c995c627aa05fc08b031a0a846028db311a2117446a40a9817e14f42a185470ee2183c04b8a0315c6141c05440bf81360b2405f8cc5140502fe0d183750135022e045809b017e049c0c9854b04f2034431181610b2e03241b34127817e026c045823f024e068c50141938116152c05f809b01a2182c31185990b2a09f41b7824b04cd05ee3c18926824f1dbc05f40f3824e073c65940bf963602fc04540e580a216c205fc0f31b820824028809b008e280c02d82cf117a163405f858f04de073c04682ed024e366435540bf84be011c16781890326301449d868b06de09f45fb87ff15d2073c16180e5024e02342e482e105a60b3c6438153017e334411d8ae902f624ec0dd845306da32d2137cba30d162fdc12f82cf0b1e16040e7823b058633440728153190d082607982ff013637042c681af03cf014445e41af85aa0b82079c09b01e6066438a896a81e7026c07981990347099430740f3812e026c0cc808104ea014432a83c1117e099417082d506ed022e58d808b01e6068c42c854704f6025c1b884bf07b506562e48c690d12276c69d85a11cae0dbc0ca41a384ca03ca0aac543036e3812079c85d10a103c607883e70f39035649783ec815b062413d409b81e60824401809b058a26b42d585470bda18140d1809705be15a4143409b81360b144d6409b81e60a4440182eb07ce079c0568051051609742f282a7051e17ac6ea80f305220bac13780f3052217a4104880301ca021c3f0831901aa026c6b440d5835e202c06a815484df200c07985eb04de014414582091ac6) (q (ReplayFast.packedGroup 6 0x2cec0258b35020609da025cd770c561ae436180f5061e012c283832a81d7000457d8075005d00366bb862b0c8201ac1f88bff001a17d206dcb3900d6000457d802101d62cec06d8b3306b20fc46bb85f50c5600340d340db81d62cec2bb8b3900022bec01080db166e0e641af80f081b703dc2bb8b3900022bec01080af01b62cf41ce80f081b703dc0758001021e036c071410f81ee08547298cbc81ef03ac59d85771672000457d8021166a0d4c1cd80f081d72ce4035800115f6008407583f501be2c440678b0101ee39ba07ac39b01e9040e035800115f600842008b3d01d203de38d864881d715dc59c806b00022bec010804101d62cd45cc8b370732011431786df079609dc06f8d711622124c59e40f5869a03c2075cb39073615dc0008afb00420d5407840e980022bec1fa84071b422c02057c0af1d9e2cec1bc835f167102be5cc83f5062e00fc0008afb167a03a4584837906fe0e0459c8ae10042041c0358045066618ac4e5864b015e05a2074cb9907ea0ed418b803f06f20dfc1c08b3915c201ac1ce80311602020c4e58332806300c40008afb00ea04f45ef8e370422192450586291a7a2c4206dc40d173103260008afb021200845808075025e03041fa80c90c82025469e8b0d0c4e123420e86b31676110422b878b166a2dcc56d80d38c1a1eb2064c00115f618ac69e40c180022bec7378ca10c9102fe0008afb06f20df405f8b3315c218ac3168629006201a4325866301922c2406080cf15622c041fa8e6e8193000457d80770e16115c0ed40c180022bec060814b089613241fa84031cde2c02060cb35005a000457d8b3d064604cc03c8c0d1c6e0844580814717c502ce0008afb020201dc59d8bff016502fe0008afb06fa02d669e8ae0801f2f8c1d6800115f6195c074800f165a306c11582ba801f000457d8077025a195c075844317c602d459f8099166208c40078b35063a2c6467384c516e1003e0968033005a0ea400740b5845a08e45968099166102ce1bc8b328143054c000841b01c502660368c1880ff1d9c6f68bfe80fb00f433d8b3d00022bec33b83b316220be403681331612040422281591d5e1d92032cb3900262cd41aa81b900ca01e459e83bf08de139427f85d880f30fdc1fe802f1675019659c839b06aa008c18b8b370636016c666848d00ca15dc2bc857f167e2cb411681c700ce059c588806f00f23b2c26d8d69090217ac0f2872680f30d541cd804f09c60f1c5be8eb280cb008c18b805b091a2ce41b98543074a2bfc1e2839101be095461186db17da2c44095866301fe01bc0ac4023891a2ce419984d1004601941e283730db22bfc37e81c704f6146a032c05b167215e42bf8b3f165a08b403381670409008e199854700b62ce4541806500c6008c1b985790afe2cfc59683b9077e07e404c825a8047018c02d86130b0a0e9457f80df074d004e00983151c3a13d41a140138026037c599800115f60fcc59c8b1100de004c0008afb166600942468023167a04cc5cc8b0d15c2033c5808b0300e703fc5174023802612340178b39162201bc0008afb1666009458180ff021204045708b09145e0d2c76686a68027350c0b58b9902a9000603c80a100e62cd400f80d90046000406984ad077601f403f801b002600645418e3b06860aac6c48b1902a9028603c80a100fe006c009801900e62cd45418b6f16e2090c25e802a8143008c59980d900f70d7459d40798002036a039c00100e606b4580407381b22cec0118b33069e0fec0dc80d916760fec050800100e62b845f6854b066a008c599801f1506105c2368479016a02cc2508b09032a2ce2039c0d91676008c599834f066a000400f848d00e62ce40608b0107f606e420b846d08f2128c07b8b11161219cc385407381b22cec0118b33069e007c246839b00d60f1c36c80c10d863a245804023819201cc59a807b166e0e84000807916720e1c57080d91676007c24680c101a62c0458883fb00d2008c0dc8103191a105c23c80be819301cc59a80d9014b0d5c59d407b80f20de459c407980e62cd406c8b3b07360d4c03c86d50182034c5808b1107f604bc0d1407980e62cd406c8b3b01a6130458840738002036c18a80d90002007c0398ae117da0e1c06984ad066604ec71d4073862a01ec580807d161204d403980d91676007c2468181014a192c330870b0191000603c800115c2046400f80d91a8501e60008ae102262c2408f80ff003e036459d80c1160201e42468a8306fa0e2459b84a1167a11141fc83a3027103461c080d1078d008e097852907f6068c32e4001803e008c599810f01b22cec07f848d0182034c5808b110a5219843258001166a0c540c9818101e900060608b0101fe007c246810f01a62c44294865f0c521984325812f01b22cec1fd80a500020112087c06902d62c42011c02300d203260698b108047008c06c8b3a8047032401180ff003e12340dd83fb07f22cd459e811b021e06c208dc023064a010407f801f091a2a0c584813500f20114313862d0ca6198c075852908862c4408d84a30eee37ea0ddc02301fe33b407f801f091a2e6c33187010a522c240878b1083632c4462c8528835b01ec06d41a38d7e191c19b800d0149026e02d86d90662084403383bf01362cfa0cac8a30281064e5b2803b00fa0c5414c418187ea) (ReplayFast.packedGroup 6 0x34f45708a2f01fe033c2948b008067001459b8009166a0c4c36080318d6e000457d802504c60caa010c009166a001459b800115f60fd42018e8500922c02009c05b0afe15e45968b93167d0026004840100262d24007c4010881002620083bb09360f5466b80d3088100160048ae100422c440008afb0212002c05f800480130df459c80211622003c59e8009166a001401883f501d2194437a803480630024021400f80122cd4767800480130084588837d1672000457d8009161200cc09681010096003c0228031007e084403381511662087410b8d4d1659003e0008afb00422c440048b09020204b4019804500620df459c800f007e346c025821100ce05445988225043a2cfc296863680970e6c016806f092e2f5a004c04500620df459c800f16660d341cd8021162201bc1c18005007e2a0c0a580670422012c08b85ed093a074c1fa8403160204bc004404b810e01161be8b39001e2ccc1a6839b00422c440378b3d09260f1c36c86c3008900c61be8b39001e2ccc1a6839b00422c44037800115f60edc1b48b3d006204cc2498159078e03fc08086d51612094c6c58b0080932e7473740318cba00c4021800f166619843618b3d008b01e40a0404397322cd2018c3f5001e2ccc00286bf0c8e050459a840101d22cf2010c0df000900666a083fd0ca21b241a88c5e801f00140008afb07022b841bc800b0212003606f8b10800b00645708043001e03fc0028b09001a2cf40008afb00ee00645708b3b004a0fc45ff86450d7a1ba41be8b3906b2123c1978265086d003e007801915c2003459e800516122cec0008afb06fa0e0459c8b3306b2123c1f88021086210dc1fa83f90ba2004c580809d018e0404588402180022bec03b86e30dc218fc3238bff1d1a04040258b00801f0064570800d167a2cec0008afb166a0fdc1be838116722ccc0a08c0b1cfd003600c8ae1001a011c0008afb16760e0459983f1004a0df459c8359070600145848077001e2c740108c3f17fd00860008afb02022c440a2800115f604045888b1d16762ccc1f884e1171613544f48927012e039c5d389d2801f0064570800d008e000457d8b3b07022ccc1be8b3906b200145848a8300920804596857f001e04045888215094a2dfc0df8372801f0064570837d167200340238054801b0064570838116660e0c5418bed01fe0034588811d094a007a006c00115f62cec0028b0900ee2ffc320812d08d62ce4007814f014100160028b3d0896052c010803116722cec00c8ae1000a2cf422583811666000457d83f1004a0034580879102222c4424c84dc801b00140228b3c800b00c459c801915c22cec0008afb091e00340448111162204cc03781590cc2192c7468b01028e0014021c38116650016037848f0266056433086e50c82197401f836100022bec1ac8bff0006001402183c300ad0226006801915c200c459c80559676000457d838116660fc41ac87f0801b0064570803116722cec247839d00022bec07f838116660d6402a83c70db2192c006405580622ce459d800115f6123c1ce806f1622031c58083f908b6066a018c01906fa2b8200ccb3b00022bec00c8b110212022c0058b3d00622c241bc8b3307e201141108b00808b112c07e403180322c440458b3d00022bec084800b167602840a7800f0c8202ca007c661001d008607f80f880332cec0008afb1506008418e805516660fc40188b6f008a031c1fa8b0100322c2469c863d0e01006600c813e806300841da8b3b00022bec59c800b01fe041c58480c7160200c459e808788961e42018c06b073a0fe40184019863a0ed45cf8cbd173200fc00c8089010e104c15586a680ab0c7401f800115f62a0c1bc800b173232f41bf810716ca2c244e584bd0032021c121402180422ccc1bc808e80432cd459d80c716020d3c59a830f00022bec1f883fb00422c9419d80551c6e192432886b70dd20cb4284843280430fc40108c710d81023e0008afb021a002a045c00115f6008459d8069026604242488c5a808b000457d8b3b06f22ccc1f8831d076a2e7c65e8b990082011459e88c501160f5424680c718422c42045cb3d00022bec59d8b3307e20e542eb8aed08ea09944f184910097031c58840458886000457d840d08962c0458481350e19010e2478b3700022bec1da8b3507ee2272006ce8d01a9002e005800115f6003403a8b0101b62ce40e38b2d0afe0dcc067808a8017000457d800d00ea2c0406d8b3900822c7400581e90e7e07c4596822704b60b940008afb019e031c59d8b1109320572005cb1d00022bec00680751602002c06d8b3900d60084021862b0cd21b940c78191011e033c59d835f06e6144c0638127086d003659c800d00962cec07580af01b6011465e837306fe2d9469081c70afe2cb2022cb39166a0e6c006804b167603ac057806b00022bec010804501e218ac31786c30c821b7c04a83c70982123c20e8b11167a0cf410a857f09ca08b459640af86a602bc59a40eb80962cec59c806b00022bec01080450c56190404a835f001a000457d802116722cec59b806b008a18bc36f839900820f1c20e8aa3166a0c54622404b9672000457d80df1622033c580812f092e2c32006cb3900022bec0108b331aee18ac320800d06b22cec07583f30129003659c8b3300022bec0108041001a)))) (q (q (ReplayFast.packedGroup 6 0xd2418f8679089a3932010c077020211145ff8d370ec9005e0048b330006118c0028b3700022bec108802107ea00cc59a83af16de0d2400b831f00ce00d459d803117120fc40a38b0908aa11144c789d8806b00841fa8033166a2dbc10883af002e019c00e8005166e2a0c0678035161203240a48ae11662085c10e8225165a353437d8b3f1872193a01ac003019e2c040268005166e0024599831100022bec08084670da211a2019c079000500860108b0104220024599800308c600140008afb006601dc584803b028e30a407e8b35193206e41a78042806700845808033165a071c58e8053009a002459980030266001459b800115f600d4594821d043e05dc5988b3f084a30d43278663007600e42468ad302b100d60108b0100662cb410880091666000c0008afb007a00d459f8225166205346148b35007e01fc021c0cf167500fe0008afb01fe04246a68ae0806b001459b80030746000457d82b90c9e051c2468b0902020f32019c217042608645988b29167e00f461a402180a608440028b3700122ccc188800115f6009400183a3026600dc03a8e6f0406192436680c115c200b4596821300422ca40e681fb03bd00b60b98005166e071c58e8177165207dc1e881e08043001459b8217042608645988b29167e01f41d9848d07a90026004803316750026004800302661244010815900d2010a010c65f0c520e1c00080b515f500260008afb0212010a001c153167a00240028b3700060e8459a8399167200b459d800115f6008459983f10062053c2068c5116de2e2400d898d010202f2018c00102a6038a016cb3b000200841ae8b328007002459d8003167a054c000802d007e2cca016c00916760d74001c031167e00d45988009167a054c00080550006011410e80491195000e0048b3b167a054c0008afb0052000c0168b01166a008459983f10095015659e800902a60004037806900da2ce45708b2d00720ae4024c14f01c5011659e8031167e0efc01a8b310262002459d8005166e00dc0008afb181a18e438386290c3a19740228ae10072012407f810117da2c240f4814b00ce08b43418b2c809304c40028b37006e1c1c32e8bd7013231042468b2d0c9e2ce2022c13100022bec084800b193e02640ab81e9165a0b9402c4031806a2cc40988009167a054c0028b37006e000457d854d044a0114599803115c201a4084804901c6312459a802d062627ec65383dd0cba0264596404980020114599800916762cf40a9803f81c631241ab8b34806301145998009167a054c01f8031009100fe0228b33006a2cc4112800916762cf40a9800100422cd4016803f00930e1c59c403f800a2cdc01b806f093200fc75f404580122cec0008afb07e20114014800316020124025c005166e0c440008afb004a0ca435a86bb0d66190c1b18095088603fc0808d8b16110126004807a808b002459d835d00122cec01a8b3100022bec1f88325008a01bc034806d16722b845968389038e2c742708738808b001459b803702620894188800115f60fc401286350d720ca201ac00115f6002459d804516660fc459e8035167e314c33d8ae10076313403b8b08806b000457d80451666009459e8151006a0ec46748b290012054c10f804918ce00ec01c8b090242173c570872f17dd01265968b29000a2cdc28f854d00022bec59d8b3307e20d742bd83730ea62622022cb3d02a200d41d88ce91652002459d8153000a2cdc00080e318922cd4189805b06ae19ec6338b3f15ce2cbc2728b2d19b615ec6e54043870e2b8201fc6df01a100d60048b3b16722cf40058ae1007219ec59f8153006201bc24c8035166a001459b83130af2336c36186d90f0d00d601c867b167e05440028b37077600d40338ce9042208ac5948b2d00e215f436e81e30de62ccc2aa831518b900c659d800106b20d4c5998b35004331240714009967a002459a802100620d5459c4035800a314c0a88ce915cd00c60108b3d00122cd401983511665008659e8031004200d40058ae100ca00fc07f8bed0056062c3028440807f00d40058ae1167201bc01880430042001459b8009166a0e840168153006e00fc584814b008a0efc59f8049165a0f7475986c30135012610c83aa808b00e40378005166e0c4c1d0802d006e122c0338443042218ca01fc0cf1672000457d8b0100ea001459b83a1005a0e2c02287ed009200fc6298b3101ca04dc6a68b2880930e4c3fd40459672001459b8313074200b401b8175008a2cfc01f89fb0422087c0c28b28808b000457d8b0100ea2a0c6298b31026e2ca42f98233119614d475b848507d100fe0028b37005a00dc59f83dd088e2cb2005c00115f604240054035806200ce0678005166e0e1c0648ae08063001459b8009166a0c4c1d08b3300660ce401a803f006201b4596864f07b900c601f83b1000a2cdc0048b3507420c4c59980310cbe19240008afb005a00dc0218c0d0422033c58080750146011401c806718ca052c5988b0905ae2ff2022c03f0762001401a86f707a900fe0028b3700122cd41d08313166600c436b8033067200b401b8b3900de3a8401f8c0d008704bc017403f8aee138c0008afb004a001459b82110aa22cfc1df85750a3a00ac26886ce806b001459b8009166a0e840008afb091a126c59c806f078e1b5c36d86290cc6) (q (ReplayFast.packedGroup 6 0x159c2388609093e13d42e28271005200245b0850501da067c6b78473029211441be85ce801316640048051002611c43048005093e159c27a85c504e20b44076819f1ade11cc1bd842e80530014070828c8013008c00285c504e213d400482c7051a004c238802902be0df40424029800a09c416384710ace15cc304849f005e1142011c00501b20a3200ec0ed1add001600e85c3000a11c400e8d6f00660c2c13887191b36382c0a483d6800b008c00e8d6f006611c40028061006215d40778028806300742e14005804609c43d8801d1ade11c401880050b3a00d4226400584e200746b780051c1500c600e8d6f0066166c2958030806b0de4675804e804700742388db7004619b40274023803a11c4564859d089a166c0118d6e806711c41d683b30e8100c60028575159100be0a48e0a803b00743e6872108e21254138816b048a03b200ec0130612007401784711b36013a017c14300261ca40a18013159216747538cd3005e08d43918ac90b3a11c4226834b0b3616546db8051002618240b580dd01be12ac0188ab7012e1394128403185a20dea017cac90b3a0a2200ec01302d60144304801d0451008e1bc8cea802705bc01184710c12004c3f98600805b143428883728027004c01187f3123100a623881250cda15d2009c0131ade11c4138858305721abc092805c802711c43048029115e3584300822d002500a63f9802380460f3c6b7402380c605b41564021812e094200ec18b05a1006600f8017802e0f4c102866d056e15043098b94802f0f4c0b386131bbe0adc3d840138b3a0762008c8a51c2a007c008809705be12fc0d282330e9e005c443801310e6049417e856d02c5005e00885470b5628041494013812e004c00884bf034a073c39e887c80272294216837280230994460400d859e011c079858e801700740d0400982c600162388ac904723582001c3d9072d00060088b39001a2cec1af8009002e0c540028b3700222ce41cc80230002004c59e40018012005c0068b3b062a000c58880c7160206040288005166e004459c839900022bec2478e8d111e066c32884450dbe1ba44c18b09078e10d4048806b0016370a009c009002e0c540088b3900062c440a28e3b00560f840098372802f003459d8011167200240028b3700022bec599802506220d641f883290b821ad435d84430d661b9c5a7851d012e10dc219848d07ea05ea008c0031622037c004800316222a0c0088d5316ee172c0638b65070a134c27e8dd500b6090c74b81450ac62e0a008c01100022bec59d8b3307e200241d785df06ba01444c680970e9a09946ad401180022bec59d8b3307e2001459b8311004a000c58880ff018e2c0403a80950c8a1af41ae8328801b000c006400b82222b82004c0031622031c59a800316222c0400483fb01be2cea004cb01000a2cdc59a80091d0a000c58880df014900260008afb00ea001459b83130742000c5888a830d821b143668b9b06ca029c6a08701144614741408b3d16122cc401d867b15ce112466982fb0bee030a001c00900062ce4249846302a6002c0148b01019e2cec256835f0ef5002e00180091672124c0378005166e0e8c099803700022bec005810b17ad002e004800b15c20044599803900062ce4249806f000a2cdc1d1813308c62a0c1088017160200640178021167e086410f8b2d165200b46a6857701fe0f2c3328158805f002459c8b35005e0d4c021402f800a00cc59b4021862a2dd41de881f0b9613b4033840708160f8c2d380bb016e1d240be826c803300240058ae100222ccc01c80031672124c037813308c6001459b800115f6198436c815902b62e1c07f8101047a2fb45848b2d03ee07f40418d8b03062c9c22640178012000c59c849300de04cc0008afb002e2cb40108577005a2cfc00c864b0cc2352200cc00115f601d40088b330032000a016c2110012002c570801116662a0c112821f16622ca40fb838b05e2096a010c00115f601d40088b330012002c57080031672124c0378005166e0e8c09983cb0db21b7436d864b0de6198c7378d4102b20fd459a80ff194638746a683bd09c62cfc5738552802f000457d807500222ccc00180091672124c0378005166e0e8c0998037036a2cfc00b83cb0db2192c00cce6f1a820fd45878b34802f002405440118012002c57080031672124c0028b37074604cc1ad832500de0f1c36d866300e60562004c021000604cc0008afb007a00245708d3d161a18ac232864b1cde00ba004c0190062008400b8005166e0024599831100022bec0128003074600dc54183af006a0fd420380e9160219245cd802900ea1b340088d45165a00b41278c1280671b0c019403d806200840028b3700122ccc188800115f6000c1d1803d15c200fc00cc019166900ce0198e84807f001459b83a3150600d40748eef0c9100f61888d3d1c060d8a01acb6f063e006c1d78389006a045c07d4035894e17b41ea860d088100c60028b3700122ccc188800300022bec58484450eca196c3698468803300840048b33000a2cdc00183a300022bec0678b0100ea0062010c005166e0024599800300022bec59d8021161200d422180fd006100d659d800115f6001459b800300122ccc0108b0907460c4401880350dde10aa01ac14708c6001454183f507ee336459a83af16de) (ReplayFast.packedGroup 6 0x325414e809f03ee00140828a9b00022a3c53d8a6d0062009c2f840158382004c2d585970b2a16a4280804f0b0600b400a8aac805b004c2d585a9009e160c00b83550059004e0e08033005216ac2f085a90bce004c3ad804e802700cc00980170b5616a4027876d04aa094428b885e8067165c2ca81c109f9008654d838714a1004e0e381e9002600bc0e081cb005600841be8a50804316542cb85010b5616a42f3804f0b061db429880208057072c0e0802b0052165c2ca85e915b613f402c82950c9d00be00a802d83962a7a00ac0290bce00545cc8ef3071900560e58a9d06aa005a009c013008207a400a8017005216ac2cb85950b5200bc0168aa706ba2abc0e084410a020e54027402f8052179c14e40158082005c2d585e706a20d540178aa91ad600543a5402f802e0d5c1a88335008200a42d585970b2a17a42d485ad005a29f455581c1088203642548501150a297c0948a7309d204245f5402d802a391a009c041005216ac2cb85950b52179c0168d6b053a00540e08501002638fc0278097072209442c1876c805b010400b80290bce00b414e835114fe07bc549402d94fa07bc548402b8b56179c0db402980b61a0400f400d811a003200bcb1b0006007c4c68459000a2692001c01f0102005c014802b0c12025c0018187017226da015c029010200ac0028035012e000c28c802d057e2852015c081012e00a40018459057e00ca014c0110efa025c34b8028802f099400280170dd900a629e860907a600660178028802f18242928003033a099400280390dd900460158019003e004400280510b7a383a008c01f00560064002805100220994455401180a216f42e2801f003200ac00b8011000a116428688ac8057006400f80050b9217142e380470056005c15780ad005a010c293868d08b200f2015c01f008e00142e38265116a011c2e4801f000a099408a80470032108400f802b0b5e001413280491a5e1c94358871d0d2a1c7c34f851d178a01144dd873d0c4206a41424049800600142d94047803e00ac0238edf0c1201242f9856d0ade013402584b0809b00ac023804d0492313a026c01f005601240238609031614ec2cd852d07b635a2024c04700561e3412480470056166c67281cf003e18240c5853b002e16f400c80050b92012472482311232116447f8a1b10ae25a43ac8932809300ac023878d06d63b7c00f80490097059c03340498056011c3c6836b003e3b7c1028066808f00ac00f86090b36011c2ad85390a620f4c1b58713036609fa023c5bd0b8a013a015c5bd0b8a007c00c8005012e011c128802b0a1633ea023c01f002e00142de81650b7a1714128801f000a011c2878034808f116400cc01f0b7a171400c8017008e09444fa850f1319011e00f8019002e1714019c709005a14644f64019803e182400285bd0b2a0064019861b0e6d00ce2de85c50032094400f800513b2172447885c7139e014445389e9096e0a7c3458db48033171c13285d30b92000c1328051113e23ac01f85af0baa2f145dc871f0e4a1a7c35889270cea0b54310880705c22132001c0330c16062c00180330e76007c30585250fb211dc63c82f31021000e00f8033003212f439d80030a8e0dd400e860b002e149402e804705b60bcc70584b117da2712023c033002e006425e800300ba1cec024860b008e0a5a00cc033163e00cc00180190092007c39d860b02de0bac00d81bd038e377448c805d05b610fa001c0331ad200cc0cb80331dbe000c01984bf0a8e0f6c0258033003a01240bf8d4b0bf20dac76f801f08fa0a5a025c049006612fc2a383db06d63b7c5244019803200ca024c01f02de007c39d80491232071c019859b163d012630582db05ba17dc14d40478bfe0efc2fe4033803e011c0b680c50592182c024806305ba00cc23e82050d5e29243008c9b0b2a1dda024c04702da182c12c80c505b6382c0b88814808f007413286ec808b024c5dc4043803e001440d403f9636258c01f89610a32251a01fc01f04d2005c4ad883900a222040218963007e257425b8dbd11ae10e46d989550d160a7c00289568087256c01f850912b900fe01f8963003e005c4ad8517128d00fe00f80d303962bfa01bc01f0e46153463c82d308ee00dc4c6803f049a156c128850f13e900fe304896300a2229c0f489f3007e27a400b89f504820ba428786ab04a21a7c37f892d0e62164201fc9f3097224b43988306806f1e4c00f825700a2229c00f824711e20974391854d18f20b4c496860b03d21e4c4f9873107fe12ec12884f30fb100d601a8373003200aa01ac037006a066401c899b08be1fd201ecdb10d3100e6304818a806b00dc01c803d006a144c498896713a6118440b81af010223e201ec1ff005500e658d89a4801b003431282ec806f00dc01c403b83562d5201ccb1b006a269441e8949122e090401c818915be020446d40399636269413d802a806f08bc1ba802a806b01444464023804607bc0f88a8c804729dc0f68a788007008c2e38a49000615bc244403382c202aa018ca5b0bd900be304847d05520812014c7b100ce17f4115858a8047017c2b68002803b001400f40118022233a009cd6b0b11002641f8ad71c8900162388609000a2b1c04b80050ace15cc2388609093e13d413880091d4e0524705801c801307140098023000a))) (q (ReplayFast.packedGroup 5 0x2c6c003400f8a1e005a003c003000d0036006826e800f007c00887a10c12001c50d854307a61df400c40078f421a0401a800f11fe145450982e3000d003e00086091266004c30d885700a222cc01a800f12d20dd428a8a12801f090416a840915be376c0c4800f1425004e0018b1b0e6d003e13d8d691431001e287851904a100060078007000216ac2cb85950b52013c0e184fc800f005c003801306ae2a72009c017000e3bcc1ae8a9a800f00042d585970b2a16a4003800f009e13f40e18aa0801f00040098a368017000c1284007800e00046e380130bce17842c385ab0b52013a003c0070bce003c6b88ecf09360e32003c0290003000400b80e101ae001c531835706ba29847798a5e800f00040e485e7002617a4003820f040e038401080030bc2002c00a8033095e130c46540158b5216ac4f4801315023b9c26a8e21070e2aaa005c0010392179c00985e9000e070c10581e9019a038401080170bc200bc53a8a9714d22a2414180151549001e00080d701c2008400b8003002616ac2d480070016218c4288327003600bc555803d0dd5006e2f08a5f0966007a005c0210002035c2f4800717da048c15982a30006004c0058a5514b2294c00d81eb05ce295c6698a5c8017008400080d70bd2001c5f6812305660a8c07080170006009400d800b0046007a005c013152e002c0f58cd31529009600b8a810072008e2078af9083e3b9a003c00101ae03340708021002e000c2f485a9025200940118007004e29bc5258a810212113c20740278bd2000406b80210252000c01580e1019a009400b85a90b5a063415182b3114e1f444448a4719a600bc00540078026295452c81f1000d009600b85ab0b2a16a42d6859910c62144158832714c6297c20f8b65082a214a010c0dd0001002e0098aa5152e0b9c53a4001803e16ac0008a9f002e0d6c1aa8a9b16ca2a72000c5ab0bce0ecc01681b7002e12342cb85950bd217842d4804f00022a6c0108ef3153a14041ab82371542019c06c8027025600c45868a70800316a401685ab009e138c00b80130bd217842f385ad06a20d7454e8aa109ee036400081cd006210ec067802516de0a74532830d001607ec03a8179151d00b61e9802c807b0e1c710400f8b52003a01cca8114aa00ce2d4842307ea103a017c41f081d00b60098e20805716ac2d488c313d1006e2d585a90b5a006c4bc40238026008c5278a4b03d62932014c5950bc217ea013c0cb0b522e0c25483d508820ebc20c401b831a222200ac67b095e007a009c0290026005440f830d00360ef46518d0909c62e640e085950bd217842f385ad038e072c017802b0c9e) (q (ReplayFast.packedGroup 3 0x4c304803f0002007401d81cf004e3b4c005400d803200840c48013007e003400e8029031a000c171800b801e002a00cc0230031008601180210033004c00c402180360054009803f00420b540d7801d04821d646ed8027004a000a00dc013003500560288007803e00540034025956a310a002c01f000a0092004c18d180a1a44345870317ee097c00440238162007a00ac4590045000e00180148053000c01b402780061cc2012c0030e6d008e00188a68043000c478401d8006214200dc0031259006600189f4802f007c001800519f1005600e83408027007c0028012800f001400340018002186a009c459000f) (ReplayFast.packedGroup 1 0x7c34380050002086c00f4001800a006c00880010bc614f42a58547002e0054001800900260072000c051000e003412f8019003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22400 : (runProg 6 (evenMask 217) (s22400,get4 s22400 0) p22400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h68 h76 h84 h93 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22400 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5012 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1119,Z5797,Z1119,Z1119⟩,Z2220,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u65 Z422 65),(R Z5342 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z6386,Z1341,Z1341⟩,Z2440,Z3545⟩,⟨⟨Z653,Z5488,Z653,Z653⟩,⟨Z1653,(R Z7217 u28 28),Z1653,Z1653⟩,(R Z2663 u116 116),Z3805⟩,⟨⟨(R u65 Z849 65),(R (R Z5664 u100 100) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u102 Z1957 102),(R (R Z2902 u54 54) u64 64),(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5039,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),Z5840,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2245,Z3335⟩,⟨⟨Z493,(R Z5377 u106 106),Z493,Z493⟩,⟨Z1427,(R Z6554 u28 28),Z1427,Z1427⟩,Z2488,Z3593⟩,⟨⟨(R Z700 u110 110),(R (R Z5530 u93 93) u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1701 65),(R Z7502 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2740 u54 54) u61 61),Z3860⟩,⟨⟨(R Z915 u66 66),(R Z5683 u100 100),(R Z915 u66 66),(R Z915 u66 66)⟩,(R u7 Z1990 7),(R u121 Z2961 121),Z4644⟩⟩,⟨⟨⟨Z247,(R Z5252 u100 100),Z247,Z247⟩,⟨Z1197,Z5866,Z1197,Z1197⟩,(R (R Z2289 u100 100) u106 106),Z3415⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z5405,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6891 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2541 121),Z3644⟩,⟨⟨(R u71 Z736 71),(R Z5575 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1805,(R Z7633 u28 28),Z1805,Z1805⟩,(R u126 Z2809 126),Z4103⟩,⟨⟨(R u84 (R u68 Z1002 68) 84),(R Z5703 u100 100),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,Z2030,(R u121 Z3047 121),Z4932⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5300,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z6142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 (R u46 Z2367 46) 62),Z3471⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R Z5449 u100 100),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u127 Z1598 127),(R Z6961 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2612 u116 116),Z3725⟩,⟨⟨Z787,(R Z5614 u106 106),Z787,Z787⟩,Z1871,(R u127 Z2856 127),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z1072,(R Z5771 u106 106),Z1072,Z1072⟩,(R u121 Z2123 121),(R u126 Z3200 126),(R (R Z4969 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5016 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1125,Z5817,Z1125,Z1125⟩,Z2225,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u65 Z431 65),Z5350,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z6434,Z1372,Z1372⟩,(R u127 Z2446 127),Z3551⟩,⟨⟨Z663,Z5494,Z663,Z663⟩,⟨Z1657,(R Z7322 u28 28),Z1657,Z1657⟩,(R u52 Z2668 52),Z3823⟩,⟨⟨Z864,(R (R Z5668 u100 100) u106 106),Z864,Z864⟩,(R u102 Z1966 102),(R Z2927 u116 116),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5045,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z5845,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2253,Z3373⟩,⟨⟨(R Z518 u12 12),Z5390,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1432 76),Z6610,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2498,Z3614⟩,⟨⟨(R Z704 u110 110),(R (R Z5546 u93 93) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1734 u38 38),(R Z7568 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2748,Z3868⟩,⟨⟨(R Z942 u20 20),(R Z5688 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1996 7),(R u126 (R u121 Z2992 121) 126),Z4664⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z5269 u106 106),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u84 Z1209 84),Z6042,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2334,Z3424⟩,⟨⟨(R u76 Z578 76),Z5410,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u126 Z1542 126),Z6895,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2548 121),Z3651⟩,⟨⟨(R u71 Z745 71),(R Z5590 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z7648 u28 28),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u126 Z2816 126),Z4248⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),(R Z5755 u106 106),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,(R Z2053 u38 38),(R u127 (R u121 Z3057 121) 127),Z4945⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5310,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z6218,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2426 u63 63),Z3491⟩,⟨⟨Z620,(R Z5466 u106 106),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6983,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u52 Z2623 52),Z3732⟩,⟨⟨(R u76 Z796 76),Z5630,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u102 Z1899 102),(R u127 Z2862 127),(R Z4416 u93 93)⟩,⟨⟨Z1076,(R Z5777 u106 106),Z1076,Z1076⟩,(R Z2131 u106 106),(R u126 Z3206 126),(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5022,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z5825,Z1129,Z1129⟩,Z2237,(R u126 Z3303 126)⟩,⟨⟨Z459,(R Z5357 u100 100),Z459,Z459⟩,⟨Z1389,Z6462,Z1389,Z1389⟩,Z2461,Z3568⟩,⟨⟨Z680,Z5501,Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z7413 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u52 Z2674 52),Z3830⟩,⟨⟨(R Z887 u20 20),(R Z5673 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R u102 Z1974 102) u110 110),(R u57 Z2946 57),(R Z4580 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5196 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5853,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2264 u12 12),Z3382⟩,⟨⟨(R u76 Z525 76),Z5394,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1436 76),Z6650,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R Z2504 u110 110),Z3619⟩,⟨⟨(R u7 Z713 7),(R Z5560 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 Z1744 102),(R Z7588 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2766 u125 125),Z4064⟩,⟨⟨(R u84 Z950 84),(R Z5693 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2012 71),(R u57 Z3020 57),Z4695⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5275 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1217,(R Z6062 u28 28),Z1217,Z1217⟩,(R (R Z2345 u110 110) u125 125),Z3430⟩,⟨⟨(R u76 Z582 76),(R (R Z5421 u93 93) u106 106),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1547 u93 93),Z6900,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2560,Z3666⟩,⟨⟨(R u71 Z751 71),(R Z5595 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u52 Z1821 52),(R Z7737 u28 28),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2832,Z4308⟩,⟨⟨Z1032,(R Z5761 u106 106),Z1032,Z1032⟩,(R u102 Z2059 102),Z3071,Z4950⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5322,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6310 u28 28),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u127 Z2430 127),Z3503⟩,⟨⟨Z632,(R Z5471 u106 106),Z632,Z632⟩,⟨Z1634,(R Z7058 u28 28),Z1634,Z1634⟩,Z2655,Z3754⟩,⟨⟨(R Z808 u72 72),Z5635,(R Z808 u72 72),(R Z808 u72 72)⟩,(R u102 Z1905 102),(R u127 Z2868 127),Z4444⟩,⟨⟨Z1088,(R Z5783 u106 106),Z1088,Z1088⟩,Z2151,(R u127 Z3247 127),(R (R Z4992 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5034,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1139 7),Z5833,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2241,Z3319⟩,⟨⟨(R u76 Z469 76),(R Z5361 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1421,(R Z6534 u28 28),Z1421,Z1421⟩,Z2472,Z3575⟩,⟨⟨Z689,(R (R Z5525 u93 93) u100 100),Z689,Z689⟩,⟨(R u65 Z1694 65),Z7470,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u52 Z2683 52),Z3841⟩,⟨⟨Z897,(R Z5678 u100 100),Z897,Z897⟩,(R u7 Z1981 7),(R u121 Z2952 121),Z4612⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5237 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5858,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2274,Z3388⟩,⟨⟨Z535,Z5399,Z535,Z535⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6887,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u57 Z2512 57),Z3635⟩,⟨⟨(R u7 Z720 7),(R Z5569 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z7592 u28 28),Z1788,Z1788⟩,(R u126 Z2800 126),(R Z4084 u106 106)⟩,⟨⟨(R u84 Z997 84),(R Z5698 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2019 71),(R u57 Z3033 57),Z4724⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5292,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1226 84),Z6126,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u62 (R u46 Z2354 46) 62),Z3446⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z5444 u100 100) u106 106),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R u127 Z1586 127),Z6928,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2607 u116 116),Z3691⟩,⟨⟨(R Z780 u12 12),(R Z5610 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1829,Z2852,Z4340⟩,⟨⟨Z1053,(R Z5766 u106 106),Z1053,Z1053⟩,(R u57 Z2086 57),(R Z3119 u116 116),Z4959⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5333 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z6358,Z1337,Z1337⟩,Z2434,Z3519⟩,⟨⟨(R Z649 u93 93),Z5482,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1641,Z7073,Z1641,Z1641⟩,Z2659,Z3778⟩,⟨⟨(R u1 Z823 1),Z5641,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u102 Z1951 102),(R u52 Z2884 52),(R Z4484 u100 100)⟩,⟨⟨Z1107,Z5791,Z1107,Z1107⟩,Z2196,(R u127 Z3257 127),(R Z4996 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5013 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1121,Z5800,Z1121,Z1121⟩,Z2222,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u65 Z424 65),Z5345,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z6410 u28 28),Z1358,Z1358⟩,(R u127 Z2441 127),Z3546⟩,⟨⟨Z654,Z5489,Z654,Z654⟩,⟨Z1654,(R Z7297 u28 28),Z1654,Z1654⟩,(R Z2664 u116 116),Z3806⟩,⟨⟨(R u65 Z854 65),(R (R Z5665 u100 100) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 Z1960 102),Z2914,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),Z5841,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2247,Z3339⟩,⟨⟨(R Z514 u12 12),(R Z5378 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6570,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2489,Z3594⟩,⟨⟨(R Z701 u110 110),(R (R Z5543 u93 93) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1704 65),Z7503,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2741 u54 54) u61 61),Z3861⟩,⟨⟨Z917,(R Z5684 u100 100),Z917,Z917⟩,(R u7 Z1992 7),(R u121 Z2962 121),Z4652⟩⟩,⟨⟨⟨Z268,(R Z5253 u100 100),Z268,Z268⟩,⟨(R Z1203 u20 20),Z5869,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2295,Z3417⟩,⟨⟨(R u76 Z575 76),Z5406,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6892,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2542 121),Z3645⟩,⟨⟨(R u71 Z739 71),(R Z5578 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7634,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u126 (R u102 Z2812 102) 126),Z4112⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),(R Z5705 u100 100),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,Z2035,(R u121 Z3048 121),Z4935⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5301,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1265 121),Z6154,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2401,Z3472⟩,⟨⟨(R u76 Z595 76),(R Z5451 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1600 u93 93),(R Z6972 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2613,Z3726⟩,⟨⟨Z788,(R Z5615 u106 106),Z788,Z788⟩,(R Z1893 u38 38),Z2858,(R (R Z4384 u93 93) u106 106)⟩,⟨⟨(R Z1073 u93 93),(R Z5772 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u121 Z2125 121),(R u126 Z3201 126),(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5017 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,Z5818,Z1126,Z1126⟩,Z2230,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z436,(R (R Z5353 u100 100) u106 106),Z436,Z436⟩,⟨Z1379,Z6446,Z1379,Z1379⟩,Z2449,Z3563⟩,⟨⟨(R u46 Z665 46),Z5496,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1658,(R Z7353 u28 28),Z1658,Z1658⟩,(R u52 Z2669 52),Z3824⟩,⟨⟨Z881,(R (R Z5669 u100 100) u106 106),Z881,Z881⟩,(R u102 Z1969 102),Z2928,(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z5847,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2254,Z3375⟩,⟨⟨Z519,Z5391,Z519,Z519⟩,⟨Z1433,Z6614,Z1433,Z1433⟩,(R Z2501 u110 110),Z3615⟩,⟨⟨Z705,(R (R Z5548 u93 93) u106 106),Z705,Z705⟩,⟨(R Z1735 u38 38),Z7577,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2757,Z3875⟩,⟨⟨Z943,(R Z5689 u100 100),Z943,Z943⟩,(R u7 Z1997 7),(R u126 (R u121 Z2996 121) 126),Z4668⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5270 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,Z6046,Z1210,Z1210⟩,Z2336,Z3425⟩,⟨⟨(R u76 Z579 76),Z5412,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1544 126),Z6896,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u121 Z2550 121),Z3661⟩,⟨⟨(R u71 Z746 71),(R Z5591 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u67 67),Z7672,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u126 (R u102 Z2818 102) 126),(R Z4260 u93 93)⟩,⟨⟨(R u84 (R u68 Z1013 68) 84),(R Z5756 u106 106),(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,(R Z2054 u38 38),(R u121 Z3058 121),Z4947⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5315 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z6234,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2427 u63 63),Z3498⟩,⟨⟨Z621,(R Z5467 u106 106),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6992 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2632,Z3738⟩,⟨⟨(R u76 Z797 76),Z5632,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u102 Z1900 102),Z2864,(R Z4424 u100 100)⟩,⟨⟨Z1077,(R Z5779 u106 106),Z1077,Z1077⟩,(R u46 Z2143 46),(R u126 Z3208 126),(R Z4981 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5027,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1132 7),Z5826,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2238,(R u126 Z3304 126)⟩,⟨⟨Z460,(R Z5358 u100 100),Z460,Z460⟩,⟨Z1390,Z6466,Z1390,Z1390⟩,Z2463,Z3570⟩,⟨⟨Z683,(R (R Z5509 u93 93) u100 100),Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z7444 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u52 Z2677 52),Z3833⟩,⟨⟨(R u84 Z891 84),(R Z5674 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R u102 Z1975 102) u110 110),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5203,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z5854,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2266 u12 12),Z3384⟩,⟨⟨(R u76 Z526 76),Z5395,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6884,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2506 u110 110),Z3620⟩,⟨⟨(R u7 Z714 7),(R Z5564 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z7589 u28 28),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,(R Z2767 u125 125),(R Z4068 u93 93)⟩,⟨⟨(R u84 Z952 84),(R Z5694 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2013 71),(R u57 Z3021 57),Z4703⟩⟩,⟨⟨⟨(R u7 Z312 7),Z5283,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1219 84),Z6110,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2346 u110 110) u125 125),Z3441⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z5423 u93 93),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1553,Z6919,Z1553,Z1553⟩,(R u52 Z2564 52),Z3670⟩,⟨⟨Z758,(R Z5596 u100 100),Z758,Z758⟩,⟨Z1823,(R Z7753 u28 28),Z1823,Z1823⟩,(R Z2846 u63 63),(R Z4316 u93 93)⟩,⟨⟨Z1038,(R Z5762 u106 106),Z1038,Z1038⟩,(R u102 Z2070 102),(R u52 Z3079 52),(R Z4954 u100 100)⟩⟩,⟨⟨⟨Z387,Z5324,Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),Z6318,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2431,Z3505⟩,⟨⟨Z638,Z5473,Z638,Z638⟩,⟨Z1635,Z7059,Z1635,Z1635⟩,Z2656,Z3756⟩,⟨⟨Z811,Z5636,Z811,Z811⟩,Z1911,(R u127 Z2869 127),Z4451⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5784 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u46 Z2154 46),(R u127 Z3254 127),(R Z4993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z5835,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3323⟩,⟨⟨Z472,(R Z5374 u106 106),Z472,Z472⟩,⟨(R u84 Z1422 84),(R Z6538 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2485,Z3579⟩,⟨⟨Z690,(R (R Z5526 u93 93) u100 100),Z690,Z690⟩,⟨(R u65 Z1695 65),Z7479,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 (R Z2692 u20 20) 52),Z3854⟩,⟨⟨(R u84 Z901 84),(R Z5680 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1984 7),(R u121 Z2955 121),Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5248 u100 100) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z5860,Z1182,Z1182⟩,(R u76 Z2275 76),Z3390⟩,⟨⟨Z538,Z5400,Z538,Z538⟩,⟨Z1461,Z6888,Z1461,Z1461⟩,(R u57 Z2518 57),Z3637⟩,⟨⟨(R u7 Z722 7),(R Z5570 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,(R Z7593 u28 28),Z1789,Z1789⟩,(R u126 Z2803 126),Z4092⟩,⟨⟨(R u84 Z998 84),(R Z5699 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2021 71),(R u57 Z3034 57),(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5295,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1232 u72 72),(R Z6130 u28 28),(R Z1232 u72 72),(R Z1232 u72 72)⟩,(R u62 (R u46 Z2358 46) 62),Z3449⟩,⟨⟨(R u76 Z588 76),(R Z5446 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u127 Z1588 127),(R Z6936 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2608 u116 116),Z3692⟩,⟨⟨(R Z783 u12 12),(R Z5611 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u52 Z1830 52),(R u127 Z2853 127),Z4344⟩,⟨⟨Z1056,(R Z5768 u106 106),Z1056,Z1056⟩,(R u57 Z2089 57),Z3120,Z4961⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5335 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z6362 u28 28),Z1338,Z1338⟩,(R u127 Z2435 127),Z3521⟩,⟨⟨(R Z650 u93 93),Z5483,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1642,(R Z7097 u28 28),Z1642,Z1642⟩,(R Z2660 u116 116),Z3780⟩,⟨⟨(R u65 Z843 65),Z5644,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u102 Z1953 102),(R u52 Z2885 52),(R Z4485 u100 100)⟩,⟨⟨Z1108,Z5793,Z1108,Z1108⟩,Z2198,(R u127 (R Z3258 u125 125) 127),(R Z4997 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5014 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1123,Z5804,Z1123,Z1123⟩,Z2223,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u65 Z428 65),Z5347,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z6418,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u127 Z2443 127),Z3547⟩,⟨⟨(R u46 Z656 46),Z5491,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1655,Z7298,Z1655,Z1655⟩,Z2665,Z3809⟩,⟨⟨(R u65 Z856 65),(R (R Z5666 u100 100) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u102 Z1962 102),(R Z2925 u116 116),(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5042,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),Z5843,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2248,Z3341⟩,⟨⟨(R Z515 u12 12),(R Z5379 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1429 84),Z6586,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2490,Z3596⟩,⟨⟨(R Z702 u110 110),(R (R Z5544 u93 93) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1712,Z7513,Z1712,Z1712⟩,(R (R Z2743 u54 54) u61 61),Z3864⟩,⟨⟨(R Z938 u20 20),(R Z5685 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1993 7),(R u121 Z2963 121),Z4655⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5255 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1205 u20 20),Z6030,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2310,Z3420⟩,⟨⟨(R u76 Z576 76),Z5408,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1539 126),Z6893,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u121 Z2544 121),Z3647⟩,⟨⟨(R u71 Z740 71),(R Z5579 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z7643 u28 28),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u126 Z2813 126),Z4116⟩,⟨⟨(R u84 Z1007 84),(R Z5753 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z2051 u38 38),(R u127 (R u121 Z3055 121) 127),(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5304,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),(R Z6194 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2402,Z3475⟩,⟨⟨Z599,(R Z5452 u100 100),Z599,Z599⟩,⟨Z1606,Z6973,Z1606,Z1606⟩,(R u52 Z2619 52),Z3727⟩,⟨⟨(R u76 Z790 76),Z5625,(R u76 Z790 76),(R u76 Z790 76)⟩,(R Z1894 u38 38),(R u127 Z2859 127),(R Z4396 u93 93)⟩,⟨⟨(R Z1074 u93 93),(R Z5774 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u121 Z2126 121),(R u126 Z3203 126),(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5018 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,Z5820,Z1127,Z1127⟩,Z2233,(R u126 Z3301 126)⟩,⟨⟨Z440,(R Z5355 u100 100),Z440,Z440⟩,⟨Z1384,Z6450,Z1384,Z1384⟩,Z2454,Z3564⟩,⟨⟨(R u46 Z670 46),Z5497,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1659,(R Z7358 u28 28),Z1659,Z1659⟩,(R u52 Z2671 52),Z3825⟩,⟨⟨Z882,(R (R Z5670 u100 100) u106 106),Z882,Z882⟩,(R (R u102 Z1971 102) u110 110),(R Z2929 u116 116),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5848,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2256,Z3376⟩,⟨⟨(R u76 Z522 76),Z5392,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6634,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R Z2502 u110 110),Z3616⟩,⟨⟨(R u7 Z707 7),(R (R Z5549 u93 93) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,(R Z7578 u28 28),Z1736,Z1736⟩,Z2761,Z3881⟩,⟨⟨(R u84 Z945 84),(R Z5690 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u71 Z2007 71),(R u126 (R u121 Z2998 121) 126),Z4675⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5271 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1213 84),Z6054,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2342 u110 110) u125 125),Z3427⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z5413,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R u126 Z1545 126),Z6897,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u121 Z2551 121),Z3663⟩,⟨⟨(R u71 Z748 71),(R Z5592 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R Z7693 u28 28),Z1819,Z1819⟩,Z2825,Z4300⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5758 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2055,(R u121 Z3059 121),Z4948⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5317 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u93 93),(R Z6254 u28 28),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2428,Z3500⟩,⟨⟨Z625,(R Z5468 u106 106),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6997 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2651,Z3741⟩,⟨⟨Z800,Z5633,Z800,Z800⟩,(R u102 Z1902 102),(R u127 Z2865 127),(R Z4432 u106 106)⟩,⟨⟨Z1079,(R Z5780 u106 106),Z1079,Z1079⟩,(R u46 Z2147 46),(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5029,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1135 7),Z5829,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2239,(R u126 Z3305 126)⟩,⟨⟨(R Z462 u12 12),(R Z5359 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1391,Z6478,Z1391,Z1391⟩,(R u46 Z2467 46),Z3572⟩,⟨⟨Z684,(R (R (R Z5522 u93 93) u100 100) u106 106),Z684,Z684⟩,⟨(R u65 Z1689 65),(R Z7449 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u52 Z2678 52),Z3835⟩,⟨⟨(R u84 Z892 84),(R Z5675 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R u102 Z1976 102) u110 110),(R u121 Z2949 121),Z4592⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5206,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z5855,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2267 u12 12),Z3385⟩,⟨⟨(R u76 Z529 76),Z5397,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 Z1438 84),Z6885,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2507,Z3632⟩,⟨⟨(R u7 Z716 7),(R Z5566 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,(R Z7590 u28 28),Z1765,Z1765⟩,(R Z2769 u125 125),Z4072⟩,⟨⟨Z958,(R Z5695 u100 100),Z958,Z958⟩,(R u71 Z2016 71),(R u57 Z3022 57),Z4704⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5285,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1221 84),Z6114,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2347 u125 125),Z3443⟩,⟨⟨(R u76 Z585 76),(R Z5424 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1554,(R Z6922 u28 28),Z1554,Z1554⟩,(R u52 Z2576 52),Z3689⟩,⟨⟨Z774,(R Z5608 u106 106),Z774,Z774⟩,(R u52 Z1824 52),Z2848,(R Z4324 u100 100)⟩,⟨⟨Z1044,(R Z5763 u106 106),Z1044,Z1044⟩,(R (R Z2081 u72 72) u100 100),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5328 u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6334,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2432,Z3506⟩,⟨⟨(R Z646 u93 93),Z5478,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1637,Z7064,Z1637,Z1637⟩,Z2657,Z3757⟩,⟨⟨(R u1 Z814 1),Z5638,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1914,Z2874,Z4464⟩,⟨⟨Z1103,(R Z5786 u106 106),Z1103,Z1103⟩,Z2189,(R u127 Z3255 127),(R Z4994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5037,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),Z5838,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2243,Z3326⟩,⟨⟨(R u76 Z478 76),(R Z5375 u106 106),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u76 Z1423 76),(R Z6542 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2486,Z3589⟩,⟨⟨Z692,(R (R Z5527 u93 93) u100 100),Z692,Z692⟩,⟨(R u65 Z1698 65),(R Z7491 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2719,Z3858⟩,⟨⟨(R u84 Z903 84),(R Z5681 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1986 7),(R u121 Z2956 121),Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5250 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1191,Z5863,Z1191,Z1191⟩,(R u76 Z2278 76),Z3412⟩,⟨⟨(R Z545 u67 67),Z5401,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6889,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2535 121),Z3641⟩,⟨⟨(R u7 Z723 7),(R Z5572 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z7594 u28 28),Z1790,Z1790⟩,(R u126 (R u102 Z2806 102) 126),Z4096⟩,⟨⟨(R u84 (R u68 Z999 68) 84),(R Z5700 u100 100),(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,(R u71 Z2022 71),(R u127 (R u121 Z3045 121) 127),Z4929⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5296,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),Z6134,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 (R u46 Z2360 46) 62),Z3469⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z5447 u100 100),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u127 Z1589 127),Z6937,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2610 u116 116),Z3694⟩,⟨⟨(R Z784 u12 12),(R Z5612 u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,(R u52 Z1832 52),Z2854,Z4364⟩,⟨⟨Z1062,(R Z5769 u106 106),Z1062,Z1062⟩,(R u57 Z2095 57),(R Z3121 u116 116),Z4963⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5337 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z6370,Z1339,Z1339⟩,(R u127 Z2437 127),Z3530⟩,⟨⟨(R Z651 u93 93),Z5485,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1646,Z7114,Z1646,Z1646⟩,(R Z2661 u116 116),Z3795⟩,⟨⟨(R u65 Z845 65),Z5645,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u102 Z1954 102),Z2888,(R Z4488 u100 100)⟩,⟨⟨Z1114,Z5794,Z1114,Z1114⟩,Z2207,(R u127 (R Z3259 u125 125) 127),(R Z4999 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5015 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1124,Z5808,Z1124,Z1124⟩,Z2224,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u65 Z430 65),Z5349,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z6422,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u127 Z2444 127),Z3550⟩,⟨⟨Z657,Z5492,Z657,Z657⟩,⟨Z1656,Z7303,Z1656,Z1656⟩,(R u52 Z2667 52),Z3818⟩,⟨⟨Z859,(R (R Z5667 u100 100) u106 106),Z859,Z859⟩,(R u102 Z1963 102),(R Z2926 u116 116),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5044,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),Z5844,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2250,Z3372⟩,⟨⟨(R Z517 u12 12),(R Z5380 u106 106),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u84 Z1431 84),Z6602,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2497,Z3613⟩,⟨⟨(R Z703 u110 110),(R (R Z5545 u93 93) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1726,(R Z7522 u28 28),Z1726,Z1726⟩,(R (R Z2744 u54 54) u61 61),Z3866⟩,⟨⟨(R Z940 u20 20),(R Z5687 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1995 7),(R (R u121 Z2964 121) u125 125),Z4656⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5256 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1207 u20 20),Z6038,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2321 u61 61),Z3422⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z5409,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R u126 Z1541 126),Z6894,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2547 121),Z3649⟩,⟨⟨(R u71 Z742 71),(R (R Z5588 u100 100) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7645 u28 28),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u126 (R u102 Z2815 102) 126),Z4192⟩,⟨⟨(R u84 (R u68 Z1008 68) 84),(R Z5754 u106 106),(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,(R Z2052 u38 38),(R u127 (R u121 Z3056 121) 127),(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z5305,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u121 Z1271 121),Z6202,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2423,Z3489⟩,⟨⟨Z609,(R Z5465 u106 106),Z609,Z609⟩,⟨Z1614,Z6978,Z1614,Z1614⟩,(R u52 Z2620 52),Z3729⟩,⟨⟨(R u76 Z791 76),Z5626,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1897,(R u127 Z2860 127),(R Z4403 u93 93)⟩,⟨⟨(R Z1075 u93 93),(R Z5776 u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u121 Z2128 121),(R u126 Z3204 126),(R Z4974 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5019 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,Z5821,Z1128,Z1128⟩,Z2236,(R u126 Z3302 126)⟩,⟨⟨Z450,(R Z5356 u100 100),Z450,Z450⟩,⟨Z1387,(R Z6454 u28 28),Z1387,Z1387⟩,Z2459,Z3566⟩,⟨⟨Z679,Z5500,Z679,Z679⟩,⟨(R u1 Z1663 1),Z7366,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2672 52),Z3829⟩,⟨⟨(R Z885 u20 20),(R Z5672 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,(R (R u102 Z1972 102) u110 110),(R Z2930 u116 116),(R Z4572 u106 106)⟩⟩,⟨⟨⟨Z194,Z5054,Z194,Z194⟩,⟨(R u71 Z1167 71),Z5850,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2259,Z3380⟩,⟨⟨(R u76 Z523 76),Z5393,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u84 Z1435 84),Z6638,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2503 u110 110),Z3617⟩,⟨⟨(R u7 Z710 7),(R Z5559 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1738 u38 38),Z7587,(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2764,Z3898⟩,⟨⟨(R u84 Z948 84),(R Z5691 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2010 71),Z3018,Z4688⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z5272 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1215 84),Z6058,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2344 u110 110) u125 125),Z3428⟩,⟨⟨(R u76 (R u68 Z581 68) 76),Z5415,(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R u126 Z1546 126),Z6898,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2556,Z3665⟩,⟨⟨(R u71 Z749 71),(R Z5593 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R Z7734 u28 28),Z1820,Z1820⟩,Z2826,Z4304⟩,⟨⟨Z1023,(R Z5759 u106 106),Z1023,Z1023⟩,(R u102 Z2058 102),(R u121 Z3060 121),Z4949⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5320,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6294,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2429,Z3501⟩,⟨⟨Z629,(R Z5470 u106 106),Z629,Z629⟩,⟨Z1633,Z7005,Z1633,Z1633⟩,Z2652,Z3752⟩,⟨⟨(R u76 Z803 76),Z5634,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u102 Z1903 102),(R u127 Z2866 127),Z4440⟩,⟨⟨Z1082,(R Z5781 u106 106),Z1082,Z1082⟩,(R u46 Z2149 46),(R u127 Z3246 127),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5030,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1137 7),Z5830,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2240,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z467 76),(R Z5360 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1393,Z6518,Z1393,Z1393⟩,(R u46 Z2469 46),Z3574⟩,⟨⟨Z686,(R (R Z5524 u93 93) u100 100),Z686,Z686⟩,⟨(R u65 Z1692 65),Z7469,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u52 Z2680 52),Z3837⟩,⟨⟨(R u84 Z894 84),(R Z5677 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1977,(R u121 Z2951 121),Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5223 u93 93) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5857,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2268 u12 12),Z3386⟩,⟨⟨Z532,Z5398,Z532,Z532⟩,⟨(R u76 Z1439 76),Z6886,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u57 Z2509 57),Z3633⟩,⟨⟨(R u7 Z719 7),(R Z5567 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z7591 u28 28),Z1787,Z1787⟩,(R Z2770 u125 125),(R Z4076 u100 100)⟩,⟨⟨(R Z969 u67 67),(R Z5696 u100 100),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u71 Z2018 71),(R u57 Z3032 57),Z4716⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5290,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1223,Z6122,Z1223,Z1223⟩,(R u62 (R u46 Z2351 46) 62),Z3445⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z5433 u106 106),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨Z1558,Z6923,Z1558,Z1558⟩,(R (R Z2585 u54 54) u58 58),Z3690⟩,⟨⟨(R Z779 u12 12),(R Z5609 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u52 Z1826 52),(R Z2850 u63 63),(R Z4332 u106 106)⟩,⟨⟨Z1046,(R Z5765 u106 106),Z1046,Z1046⟩,Z2083,(R Z3118 u116 116),Z4958⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5330 u93 93) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,Z6354,Z1336,Z1336⟩,(R u127 Z2433 127),Z3517⟩,⟨⟨Z647,Z5481,Z647,Z647⟩,⟨Z1640,(R Z7072 u28 28),Z1640,Z1640⟩,Z2658,Z3776⟩,⟨⟨(R u1 Z817 1),Z5640,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1923,Z2878,(R (R Z4476 u100 100) u106 106)⟩,⟨⟨Z1105,Z5790,Z1105,Z1105⟩,Z2194,(R u127 Z3256 127),(R Z4995 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5038,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u7 Z1145 7),Z5839,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2244,Z3328⟩,⟨⟨(R (R Z491 u66 66) u106 106),(R Z5376 u106 106),(R (R Z491 u66 66) u106 106),(R (R Z491 u66 66) u106 106)⟩,⟨(R u84 Z1425 84),(R Z6550 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2487,Z3591⟩,⟨⟨Z695,(R (R Z5529 u93 93) u100 100),Z695,Z695⟩,⟨(R u65 Z1700 65),Z7501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2735,Z3859⟩,⟨⟨(R u84 Z905 84),(R Z5682 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u7 Z1987 7),(R u121 Z2957 121),Z4640⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5251 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,Z5864,Z1196,Z1196⟩,(R u76 Z2287 76),Z3413⟩,⟨⟨(R u76 Z573 76),Z5403,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6890,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2538 121),Z3642⟩,⟨⟨(R u71 Z733 71),(R Z5574 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,(R Z7596 u28 28),Z1791,Z1791⟩,(R u126 Z2807 126),Z4100⟩,⟨⟨(R u84 Z1001 84),(R Z5702 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2023 71),(R u121 Z3046 121),Z4930⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5298,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),Z6138,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2364 46) 62),Z3470⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5448 u100 100),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u127 Z1597 127),Z6950,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2611,Z3696⟩,⟨⟨(R u76 Z785 76),(R Z5613 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u52 Z1835 52),Z2855,(R Z4372 u93 93)⟩,⟨⟨(R Z1070 u93 93),(R Z5770 u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u121 Z2121 121),(R Z3123 u116 116),(R (R Z4967 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5340 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,Z6374,Z1340,Z1340⟩,(R u127 Z2439 127),Z3531⟩,⟨⟨Z652,Z5486,Z652,Z652⟩,⟨Z1652,Z7141,Z1652,Z1652⟩,(R Z2662 u116 116),Z3803⟩,⟨⟨(R u65 Z847 65),(R (R Z5663 u100 100) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 Z1956 102),(R u52 Z2897 52),(R Z4492 u100 100)⟩,⟨⟨Z1116,Z5796,Z1116,Z1116⟩,Z2217,(R u127 (R Z3260 u125 125) 127),(R Z5000 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22400 ok22400)
