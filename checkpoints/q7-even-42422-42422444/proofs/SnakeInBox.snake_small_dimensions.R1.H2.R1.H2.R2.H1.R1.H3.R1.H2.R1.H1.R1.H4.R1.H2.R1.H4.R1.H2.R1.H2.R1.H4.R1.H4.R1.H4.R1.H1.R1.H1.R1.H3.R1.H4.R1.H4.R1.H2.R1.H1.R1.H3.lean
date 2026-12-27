import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s27924 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035911486239457304) (lf 90117) (lf 90117)) (node (lf 35736342749209) (lf 94563771875372) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161600707) (lf 1053967664244621408) (lf 14161600707) (lf 14161600707)) (lf 1630361895557480490)) (node (node (lf 13490004101) (lf 1035927976698888203) (lf 13490004101) (lf 13490004101)) (node (lf 15503581351) (lf 8486403092794760036404) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249731208) (lf 936823495189987336) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577847519)) (node (node (lf 10805715085) (lf 1035947767908483083) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 100063611977782) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 828759098526138390) (lf 14698569923) (lf 14698569923)) (lf 3326247)) (node (node (lf 48930482233367) (lf 8043618169236979400728) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957927) (lf 1035953265466703936) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 127555698245674) (lf 1859683) (lf 1859683)) (lf 3342681))) (node (node (node (lf 1204359) (lf 1035922481355735084) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 94566053756972) (lf 2886000675) (lf 2886000675)) (node (lf 13490495621) (lf 630578720528236552) (lf 13490495621) (lf 13490495621)) (lf 61030076833839)) (node (node (lf 1206973497100812292) (lf 1035930175722176523) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416491657) (lf 981883682867068980) (lf 12416491657) (lf 12416491657)) (node (lf 14027366541) (lf 7305577262904345001996) (lf 14027366541) (lf 14027366541)) (lf 3547567)) (node (node (lf 5570256915) (lf 9060679776) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 900822185827434554) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 127553415872534) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424565)) (node (node (lf 720660063086346376) (lf 8486403077401597247512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107974297) (lf 8486484168583169130568) (lf 101717107974297) (lf 101717107974297)) (node (lf 8634112179769926238370) (lf 936853182003937342) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 98965106901044) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 1053936878858616876) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007083520195) (lf 693629115311538184) (lf 127007083520195) (lf 127007083520195)) (lf 974947)) (node (node (lf 385035) (lf 128652189450304) (lf 385035) (lf 385035)) (node (lf 90068884532267569981440010) (lf 8043618185729653817398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 828755799320117260) (lf 7449862223) (lf 7449862223)) (lf 3260687)) (node (node (lf 12147925139) (lf 126451891093515) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 1053944574500405306) (lf 3959857203) (lf 3959857203)) (node (lf 6107586635) (lf 882793493800976416) (lf 6107586635) (lf 6107586635)) (lf 3375425)) (node (node (lf 8043618172539877081226) (lf 1026904285978066968) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 109959216758856) (lf 102816283967642) (lf 102816283967642)) (lf 61029808136231) (lf 3391859))) (node (node (node (lf 73735) (lf 98965107179572) (lf 73735) (lf 73735)) (node (lf 15369412773) (lf 8486340042399976734772) (lf 15369412773) (lf 15369412773)) (node (lf 48933166948361) (lf 891813890416492552) (lf 48933166948361) (lf 48933166948361)) (lf 7986798679)) (node (node (lf 1433759) (lf 109960223457352) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 900819988549009462) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 828753600833699860) (lf 62127843385361) (lf 62127843385361)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 6862999526919656341528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 1053952271081603136) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 855785095410728998) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 4228112411) (lf 819749694476828716) (lf 4228112411) (lf 4228112411)) (node (lf 12819292319) (lf 8053981270) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266394310) (lf 126452897726475)))) (node (node (node (node (lf 155655) (lf 83571944390680) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 900814489246040108) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 128650914381920) (lf 1613893) (lf 1613893)) (lf 130857656139978)) (node (node (lf 7379382255801213173892) (lf 100063074762763) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879637157) (lf 981883680853770292) (lf 11879637157) (lf 11879637157)) (node (lf 12175328519692063694858) (lf 1071931485487562760) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 135255903944894)) (node (node (lf 11879456905) (lf 119854821228555) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 1026920778652483638) (lf 4228243499) (lf 4228243499)) (node (lf 1720468) (lf 101165136805910) (lf 1720468) (lf 1720468)) (lf 3260715)) (node (node (lf 48929945329673) (lf 8633913979596758794264) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107859607) (lf 1053968763756265536) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806307) (lf 891809489148756016) (lf 6778806307) (lf 6778806307)) (lf 3318163))) (node (node (node (lf 1335435) (lf 94567060668460) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 8634058105779951190060) (lf 12013838499) (lf 12013838499)) (node (lf 1876165) (lf 7674512142180183867400) (lf 1876165) (lf 1876165)) (lf 13503516619794991923246)) (node (node (lf 9731940485) (lf 102262634921995) (lf 9731940485) (lf 9731940485)) (node (lf 15637881009) (lf 98963563479092) (lf 15637881009) (lf 15637881009)) (node (lf 13557596300) (lf 8191020978444014092300) (lf 13557596300) (lf 13557596300)) (lf 3227913)) (node (node (lf 10403111059) (lf 1035953265466703883) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8486403096093294919738) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 7453250302382673575962) (lf 66526963769431) (lf 66526963769431)) (lf 3359031)) (node (node (lf 828750302635262088) (lf 83569326866456) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 1026930672914923592) (lf 1531963) (lf 1531963)) (node (lf 1603336999258325028) (lf 936857580050448454) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 981883684142137396) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 819754093999734836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035937878814244998) (lf 8191075019440519381000) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 679987)) (node (node (lf 647215) (lf 8053587979) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 900819985864589366) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 127555697999884) (lf 16040730831) (lf 16040730831)) (lf 3195157)) (node (node (lf 1253525) (lf 128651921129578) (lf 1253525) (lf 1253525)) (node (lf 12550840499) (lf 8634103149472806371386) (lf 12550840499) (lf 12550840499)) (node (lf 12765570287405265141786) (lf 999887084515426336) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522881)) (node (node (lf 10805747853) (lf 6862999537914772619308) (lf 10805747853) (lf 10805747853)) (node (lf 35738356244527) (lf 1053962166686400598) (lf 35738356244527) (lf 35738356244527)) (lf 128108608643271) (lf 3408249))) (node (node (node (lf 1122439) (lf 100064618348598) (lf 1122439) (lf 1122439)) (node (lf 125906229436549) (lf 98961818386484) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614661) (lf 1071957875511640072) (lf 114912455614661) (lf 114912455614661)) (lf 2023607)) (node (node (lf 1187857) (lf 126452897726550) (lf 1187857) (lf 1187857)) (node (lf 1351104630041640972) (lf 1026920777310191670) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298454544) (lf 891794095985967124) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3178785)) (node (node (lf 100615582834835) (lf 8043591147639215128600) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 125351037157440) (lf 101716973625493) (lf 101716973625493)) (node (lf 12913148743045081579550) (lf 936849888703545382) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244363)) (node (node (lf 6375858207) (lf 819749696624312364) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 119854284406874) (lf 175926223028256) (lf 175926223028256)) (lf 9076870068535266164902) (lf 810731499300257799)))) (node (node (node (node (lf 286739) (lf 837764092583575563) (lf 286739) (lf 286739)) (node (lf 87046201075363972919787536) (lf 8486403088396713525292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940559313576148996) (lf 1053967664647323748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1071985919098699946)) (node (node (lf 352267) (lf 102263641604154) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 1053941275965440052) (lf 11879637129) (lf 11879637129)) (node (lf 15772278987) (lf 5903624713299868942348) (lf 15772278987) (lf 15772278987)) (lf 3227907)) (node (node (lf 14027202705) (lf 125351037239307) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 1053942375879884854) (lf 7449600047) (lf 7449600047)) (node (lf 48934106587207) (lf 855766398478565398) (lf 48934106587207) (lf 48934106587207)) (lf 3457325)) (node (node (lf 10330573015638421454856) (lf 83569326686232) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135801968320663) (lf 8053981248) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772459235) (lf 108863999901766) (lf 15772459235) (lf 15772459235)) (lf 3539297))) (node (node (node (lf 1597603) (lf 819754097288069172) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 1035922479141093420) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 6493929528659879837704) (lf 47834058006599) (lf 47834058006599)) (lf 16040943791)) (node (node (lf 11610988677) (lf 9328836672) (lf 11610988677) (lf 11610988677)) (node (lf 1044936280432230564) (lf 1026919678603984948) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436465223) (lf 6051225687487578062860) (lf 5436465223) (lf 5436465223)) (lf 3178765)) (node (node (lf 14161240211) (lf 125353386180708) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446929) (lf 1026922976333447226) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882073) (lf 828753601639006240) (lf 66526426882073) (lf 66526426882073)) (lf 3391803)) (node (node (lf 10404368998033136959498) (lf 83570937479192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414164371814563866) (lf 109959216627784) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909316706469) (lf 127556637098054) (lf 125909316706469) (lf 125909316706469)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 98965375418420) (lf 10000375941) (lf 10000375941)) (node (lf 15369281699) (lf 8486322028001467220020) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453701) (lf 828753600028393480) (lf 44535120453701) (lf 44535120453701)) (lf 2023603)) (node (node (lf 1302673) (lf 109957605818375) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 1035927976698970166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 8191246158425383026700) (lf 14966972615) (lf 14966972615)) (lf 3211543)) (node (node (lf 1220741) (lf 6641602569237720039448) (lf 1220741) (lf 1220741)) (node (lf 12282388643) (lf 1053944574903140410) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 7453250307880231714852) (lf 122060489244874) (lf 122060489244874)) (lf 3227973)) (node (node (lf 10335977612) (lf 8043591158634331406380) (lf 10335977612) (lf 10335977612)) (node (lf 11732417495893667069982) (lf 126450683084886) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 1122313) (lf 100061329932299) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 1035926877187342388) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 882780299661443080) (lf 128106595147913) (lf 128106595147913)) (lf 206716307161176)) (node (node (lf 5435957261) (lf 9060614230) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 100063611895862) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 720658409657204758) (lf 1728595) (lf 1728595)) (lf 3178789)) (node (node (lf 819738705199775878) (lf 8633886957998994522136) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 99517749035156) (lf 1026940568519524416) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690018385) (lf 1071957877524906022) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 14966595743) (lf 819749697698054188) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 1026940569324912730) (lf 4765294659) (lf 4765294659)) (lf 15638257865) (lf 819738704125280280)))) (node (node (node (node (lf 1138821) (lf 981879286095626284) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 94564443144236) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 126451891175526) (lf 15369543875) (lf 15369543875)) (lf 62129856929839)) (node (node (lf 1400971) (lf 102260353220619) (lf 1400971) (lf 1400971)) (node (lf 15637733513) (lf 8412697181293080428596) (lf 15637733513) (lf 15637733513)) (node (lf 129207314768067) (lf 6493920523659648335884) (lf 129207314768067) (lf 129207314768067)) (lf 3350935)) (node (node (lf 1812111379) (lf 128651921014880) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 102261024358458) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 909809594007109654) (lf 47834326425623) (lf 47834326425623)) (lf 3244337)) (node (node (lf 101715631349911) (lf 83570937298968) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 1053952271081717832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007363) (lf 122058139484248) (lf 15504007363) (lf 15504007363)) (lf 3539301))) (node (node (node (lf 2483101701) (lf 98960341893131) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 8634103141776224976940) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 7674521149379438624776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 202317723713616)) (node (node (lf 253969) (lf 125351036977163) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1035926878395613236) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 7453223273088327909388) (lf 6375989323) (lf 6375989323)) (lf 3326221)) (node (node (lf 10182836929063844724740) (lf 1053968765702455398) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686289) (lf 981886980865081402) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 7305703374689027883040) (lf 66526426767385) (lf 66526426767385)) (lf 3277119)) (node (node (lf 12550627475) (lf 83570937561112) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 8634112164368642523208) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909249589412) (lf 127557308186704) (lf 125909249589412) (lf 125909249589412)) (lf 3457393))) (node (node (node (lf 13221666949) (lf 1053941278180196404) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 837768492509249588) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 7305676339897124077576) (lf 44535120453641) (lf 44535120453641)) (lf 135255098540210)) (node (node (lf 1695883) (lf 1035937872303685643) (lf 1695883) (lf 1695883)) (node (lf 8633913991695749628042) (lf 900819987475267638) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 675621313871790100) (lf 53331750412361) (lf 53331750412361)) (lf 3326231)) (node (node (lf 47830836387863) (lf 8412490000317058220056) (lf 47830836387863) (lf 47830836387863)) (node (lf 6863008549520194945170) (lf 981894675969933376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999919527894007962) (lf 891802892078989348) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211591)) (node (node (lf 2214846487) (lf 8633886968994110799916) (lf 2214846487) (lf 2214846487)) (node (lf 12819325111) (lf 1053967664244621398) (lf 12819325111) (lf 12819325111)) (lf 135805726941383) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 1026920779659116598) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109417990) (lf 900818887292551220) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035209) (lf 7674737322161552801800) (lf 128107132035209) (lf 128107132035209)) (lf 2023615)) (node (node (lf 3288604689) (lf 1026940568519524359) (lf 3288604689) (lf 3288604689)) (node (lf 95119165653132) (lf 981884782378696758) (lf 95119165653132) (lf 95119165653132)) (node (lf 12470404365078690807826) (lf 828753600967917590) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3211559)) (node (node (lf 18143619768341) (lf 819738701508034584) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 119854821228608) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288929) (lf 936839987864404006) (lf 6510288929) (lf 6510288929)) (lf 3342675)) (node (node (lf 12819095703) (lf 8633913990591875072044) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1053962167089184858) (lf 13624713411) (lf 13624713411)) (lf 61030076604459) (lf 83571944112152))))) (node (node (node (node (node (lf 155653) (lf 1053925884748972056) (lf 155653) (lf 155653)) (node (lf 53328528793625) (lf 981879282807078956) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235342531) (lf 125351842578528) (lf 15235342531) (lf 15235342531)) (lf 131407411962059)) (node (node (lf 110511187435657) (lf 1035927979182309430) (lf 110511187435657) (lf 110511187435657)) (node (lf 15503646887) (lf 8633977045384704884788) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1044949471886704648) (lf 1663051) (lf 1663051)) (lf 16577847487)) (node (node (lf 11879456909) (lf 1053962168632688730) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 792716003695263766) (lf 14698569875) (lf 14698569875)) (lf 3162411)) (node (node (lf 48929945346057) (lf 837753100017549336) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957911) (lf 1053967664244621376) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913040483) (lf 1044946175633473578) (lf 6913040483) (lf 6913040483)) (lf 3391835))) (node (node (node (lf 1335431) (lf 1053936877918584843) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 981879283209945132) (lf 3422871587) (lf 3422871587)) (node (lf 15369576645) (lf 5534689829625983565832) (lf 15369576645) (lf 15369576645)) (lf 110620845065368920025317422)) (node (node (lf 9887652990688889487364) (lf 1053944574500093963) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637880997) (lf 1026919677798645812) (lf 15637880997) (lf 15637880997)) (node (lf 13960298692) (lf 7453151215494289850380) (lf 13960298692) (lf 13960298692)) (lf 3383707)) (node (node (lf 10134659219) (lf 8053850123) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 8043681238323460374586) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 1044957169407737878) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3473717)) (node (node (lf 828750302635278484) (lf 900803495874592792) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416639129) (lf 8634058121173113978952) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 1044943978355015748) (lf 1876069) (lf 1876069)) (lf 3539303))) (node (node (node (lf 2483200005) (lf 98961818288139) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 94566053969964) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 828750301493461000) (lf 127007486189767) (lf 127007486189767)) (lf 974899)) (node (node (lf 385031) (lf 9060614208) (lf 385031) (lf 385031)) (node (lf 102816082665643) (lf 837769592691966006) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 1044928581433901068) (lf 14027448523) (lf 14027448523)) (lf 3293455)) (node (node (lf 1220755) (lf 126453166309478) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 102262098362426) (lf 3959873587) (lf 3959873587)) (node (lf 6107586587) (lf 891800693055733792) (lf 6107586587) (lf 6107586587)) (lf 3408193)) (node (node (lf 10805797013) (lf 1053925883742339096) (lf 10805797013) (lf 10805797013)) (node (lf 855786745484361882) (lf 119853210615894) (lf 855786745484361882) (lf 855786745484361882)) (lf 13208400242012121219142) (lf 3424627))) (node (node (node (lf 188423) (lf 98964099989515) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 837768494254080052) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 936849886690279432) (lf 48933703852041) (lf 48933703852041)) (lf 7986798647)) (node (node (lf 1695903) (lf 9060483158) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 900819989085880374) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 7453250299084138692628) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277083)) (node (node (lf 84023517546404981246148614) (lf 810731500105793560) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1387137825643986964) (lf 109959216431168) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034767) (lf 882806693175001126) (lf 53332690034767) (lf 53332690034767)) (lf 3457353)) (node (node (lf 6375596059) (lf 7379517379178834346028) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 1026940568519573594) (lf 860289795624386718) (lf 860289795624386718)) (lf 9076870068535266394278) (lf 9060614155)))) (node (node (node (node (lf 155659) (lf 83572212826136) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 8043681230626878980140) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530236715075) (lf 8053981280) (lf 55530236715075) (lf 55530236715075)) (lf 130857656139946)) (node (node (lf 1138699) (lf 100064887177270) (lf 1138699) (lf 1138699)) (node (lf 12416508069) (lf 98962489655348) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385788735498) (lf 1044957168468213768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162371)) (node (node (lf 14026940553) (lf 119856096542810) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 8634112154473037873206) (lf 7449468971) (lf 7449468971)) (node (lf 14094467220) (lf 999900282413105174) (lf 14094467220) (lf 14094467220)) (lf 3309867)) (node (node (lf 48930482233353) (lf 837753101628162072) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802102669463) (lf 126451891093568) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181492323) (lf 936845485422542896) (lf 7181492323) (lf 7181492323)) (lf 3440993))) (node (node (node (lf 1597579) (lf 94566053412875) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 981879284283686956) (lf 15235063971) (lf 15235063971)) (node (lf 1613957) (lf 666607517547266056) (lf 1613957) (lf 1613957)) (lf 16040943847)) (node (node (lf 11611021453) (lf 102263910498362) (lf 11611021453) (lf 11611021453)) (node (lf 15637815433) (lf 98964100350004) (lf 15637815433) (lf 15637815433)) (node (lf 13960249484) (lf 1044916486805815308) (lf 13960249484) (lf 13960249484)) (lf 3260681)) (node (node (lf 12013723795) (lf 1035953267949748324) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 900822187572265018) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348761) (lf 1044928582373425178) (lf 53332287348761) (lf 53332287348761)) (lf 3408183)) (node (node (lf 1269787) (lf 1026904284635775000) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1035937872303882312) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 8191291226307494019142) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387))) (node (node (node (lf 10000343173) (lf 98962489376775) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 8043600170231632674868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177416278150) (lf 1044923083607244808) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1666396739890462770)) (node (node (lf 81605370723245044590002182) (lf 9329115200) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167038635) (lf 100061330014262) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 7453376395475658784780) (lf 13893198023) (lf 13893198023)) (lf 3227925)) (node (node (lf 10268876933) (lf 128652189565034) (lf 10268876933) (lf 10268876933)) (node (lf 12148170915) (lf 1026922977138868282) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 127554086961184) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 87971266199692) (lf 810742495222071340) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356244511) (lf 119854284357718) (lf 35738356244511) (lf 35738356244511)) (lf 131407277777095) (lf 3424633))) (node (node (node (lf 1237127) (lf 100059853537291) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 981883680853590068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 7305766411889671651336) (lf 128106595147973) (lf 128106595147973)) (lf 16577781943)) (node (node (lf 1140957193) (lf 126450683002891) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510409228) (lf 1035927976699150390) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448521) (lf 936830092259754004) (lf 14027448521) (lf 14027448521)) (lf 3211553)) (node (node (lf 100615985504407) (lf 810731502253277208) (lf 100615985504407) (lf 100615985504407)) (node (lf 101167217918116) (lf 126450683002944) (lf 101167217918116) (lf 101167217918116)) (node (lf 14967070927) (lf 101166210547750) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 10805829787) (lf 8412535047308448284716) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 119854821277786) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 9076870067985174806694) (lf 810731504870522904)))) (node (node (node (node (lf 548883) (lf 94562295316491) (lf 548883) (lf 548883)) (node (lf 10805829785) (lf 8633977040986658373676) (lf 10805829785) (lf 10805829785)) (node (lf 13490495683) (lf 1053967665184194660) (lf 13490495683) (lf 13490495683)) (lf 1957999)) (node (node (lf 614411) (lf 102258876825611) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 98963563397172) (lf 15637815463) (lf 15637815463)) (node (lf 14698504387) (lf 6051198665889813790732) (lf 14698504387) (lf 14698504387)) (lf 3293443)) (node (node (lf 7674638256168252833928) (lf 125353654517856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 1053942376416755766) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 7674737329858134196246) (lf 52232775721031) (lf 52232775721031)) (lf 3522861)) (node (node (lf 88520954929301) (lf 1026904284635594776) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 109957605933128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 127556637884486) (lf 15369789635) (lf 15369789635)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 819754091852234763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 1053936877919010860) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 828744803935240200) (lf 56630687899719) (lf 56630687899719)) (lf 16040911055)) (node (node (lf 1155205) (lf 119855827861568) (lf 1155205) (lf 1155205)) (node (lf 1044931881714614408) (lf 1026919679140855860) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6376005711) (lf 6272586616372495335436) (lf 6376005711) (lf 6376005711)) (lf 3195149)) (node (node (lf 1220629) (lf 125351842578443) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 102262635151418) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 7305658338692754096160) (lf 66526963769417) (lf 66526963769417)) (lf 3440955)) (node (node (lf 85232590957989897410068490) (lf 981868289704280088) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 8634103157169387765832) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 128108474179749) (lf 1071965570348023878) (lf 128108474179749) (lf 128108474179749)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 1026919677798285323) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499043) (lf 819754095744565300) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 7305658325498614562824) (lf 48933166964805) (lf 48933166964805)) (lf 1859795)) (node (node (lf 1433745) (lf 109960223260744) (lf 1433745) (lf 1433745)) (node (lf 8633859947400709554314) (lf 1053942375476887606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 1044943974596919308) (lf 16040714439) (lf 16040714439)) (lf 3227927)) (node (node (lf 1482901) (lf 774702704563159064) (lf 1482901) (lf 1482901)) (node (lf 12282388627) (lf 1053944575440011322) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 101166076330020) (lf 122060489244826) (lf 122060489244826)) (lf 3260741)) (node (node (lf 10738630796) (lf 810742497369554988) (lf 10738630796) (lf 10738630796)) (node (lf 11732412989545260630046) (lf 128649974775894) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407143526599) (lf 3539321))) (node (node (node (lf 9739988966106397196292) (lf 981884783385329718) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1053941275965259828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035269) (lf 8191237149027105013768) (lf 128107132035269) (lf 128107132035269)) (lf 25233924184)) (node (node (lf 2214731785) (lf 9060679766) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470564) (lf 8412697182392592056374) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107619411) (lf 828752501456273430) (lf 6107619411) (lf 6107619411)) (lf 3195173)) (node (node (lf 819742003801809030) (lf 810731503327019032) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101167217803412) (lf 1035947767908483136) (lf 101167217803412) (lf 101167217803412)) (node (lf 53332690018337) (lf 7674737338654227218470) (lf 53332690018337) (lf 53332690018337)) (lf 3260753)) (node (node (lf 10671579287) (lf 8043618180232095678508) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1026940569861783642) (lf 5033730115) (lf 5033730115)) (lf 15638241481) (lf 837753102634795032)))) (node (node (node (node (lf 1204357) (lf 94567060471852) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1026915279752052780) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 128650914431082) (lf 15369543875) (lf 15369543875)) (lf 62129856897103)) (node (node (lf 1663115) (lf 102263641866298) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 8486484157588052852788) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478159274122) (lf 828743704692031500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3449251)) (node (node (lf 3422724115) (lf 128649974775819) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 1026922976333267002) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 936831191771381782) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 101715094462601) (lf 900803494129762328) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 109959216545864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007331) (lf 15570763864) (lf 15504007331) (lf 15504007331)) (lf 3359079))) (node (node (node (lf 4630585349) (lf 98965375156276) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 1026915280557473836) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821732469624815622) (lf 675614716802023432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 202317723713584)) (node (node (lf 385041) (lf 126450682822667) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 1053941276368257076) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 8781388846397831544844) (lf 7449731147) (lf 7449731147)) (lf 3162383)) (node (node (lf 1243006692703223812) (lf 1053968763756265483) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 97318457409680) (lf 981886981401952314) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691792317210438467608) (lf 891813892027105312) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3309887)) (node (node (lf 14698111123) (lf 8486529178191163850776) (lf 14698111123) (lf 14698111123)) (node (lf 104466155454634) (lf 1035937872975020104) (lf 104466155454634) (lf 104466155454634)) (node (lf 127558718357668) (lf 1071971067906162768) (lf 127558718357668) (lf 127558718357668)) (lf 3482023))) (node (node (node (lf 13221798021) (lf 98965107114036) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 8043618184630142189620) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964745) (lf 7305703361494888349704) (lf 48933166964745) (lf 48933166964745)) (lf 8121147495)) (node (node (lf 1302663) (lf 1053952273028038728) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 8412616117599299239990) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 7453178241490100633620) (lf 62127843434569) (lf 62127843434569)) (lf 3490073)) (node (node (lf 47832447000599) (lf 8633850929201975492632) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 109957605818432) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 936838888352776228) (lf 794715) (lf 794715)) (lf 3227975)) (node (node (lf 4228128799) (lf 810742498443296812) (lf 4228128799) (lf 4228128799)) (node (lf 12819325103) (lf 125351842578518) (lf 12819325103) (lf 12819325103)) (lf 135805726941351) (lf 3383707))) (node (node (node (lf 9740205143287027277830) (lf 1026920777309929483) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 8043681235024925491252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 891787498916200456) (lf 936859236700815496) (lf 936859236700815496)) (lf 1958111)) (node (node (lf 5436088337) (lf 1026940570868416602) (lf 5436088337) (lf 5436088337)) (node (lf 96768634421388) (lf 1026920777310273590) (lf 96768634421388) (lf 96768634421388)) (node (lf 1794259) (lf 7305658333195195957270) (lf 1794259) (lf 1794259)) (lf 3227943)) (node (node (lf 13745439023113) (lf 8412535036313332006936) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 125351037239360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510223393) (lf 999890383050309670) (lf 6510223393) (lf 6510223393)) (lf 3359063)) (node (node (lf 14966579351) (lf 837764096207568940) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1053962167626055770) (lf 14161584323) (lf 14161584323)) (lf 1630363545429098570) (lf 981868290710913048))))) (node (node (node (node (node (lf 286725) (lf 1053925885017407512) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 1026915279751872556) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 125352379449440) (lf 14161633475) (lf 14161633475)) (lf 131407411962027)) (node (node (lf 13490069641) (lf 1053942377691824182) (lf 13490069641) (lf 13490069641)) (node (lf 127005875298467) (lf 900818889037381684) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 999873890375893000) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577716415)) (node (node (lf 14026940557) (lf 119856096477274) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 8634103147273783115830) (lf 7449485359) (lf 7449485359)) (node (lf 14161584277) (lf 891813891356016662) (lf 14161584277) (lf 14161584277)) (lf 3195179)) (node (node (lf 18143619751945) (lf 8412553050711841521688) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 125351842578496) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181475939) (lf 101166881636400) (lf 7181475939) (lf 7181475939)) (lf 3342685))) (node (node (node (lf 1597575) (lf 94565516541963) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 828743704423596040) (lf 13490495621) (lf 13490495621)) (lf 13503521126143666798638)) (node (node (lf 1206988890464952330) (lf 102263641997370) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 15637717129) (lf 1035926877187604532) (lf 15637717129) (lf 15637717129)) (node (lf 114362766885004) (lf 7674512144379207122956) (lf 114362766885004) (lf 114362766885004)) (lf 3178761)) (node (node (lf 10403094675) (lf 9329115232) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 900822186498523194) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215052822) (lf 7453223280784909303834) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3506485)) (node (node (lf 828746454143238280) (lf 900803496411463704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622745) (lf 981894677446475848) (lf 12416622745) (lf 12416622745)) (node (lf 195719848542276) (lf 936856480538820676) (lf 195719848542276) (lf 195719848542276)) (lf 3359083))) (node (node (node (lf 4630683653) (lf 981883680853491719) (lf 4630683653) (lf 4630683653)) (node (lf 55528357404677) (lf 6863008549512073887796) (lf 55528357404677) (lf 55528357404677)) (node (lf 927851487757353094) (lf 7674566185375712411656) (lf 927851487757353094) (lf 927851487757353094)) (lf 811091)) (node (node (lf 385055) (lf 7516717067) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 8412553067204515938358) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027448519) (lf 7305703363693911605260) (lf 14027448519) (lf 14027448519)) (lf 3326223)) (node (node (lf 12147925139) (lf 128651921064042) (lf 12147925139) (lf 12147925139)) (node (lf 3959840787) (lf 102262635233338) (lf 3959840787) (lf 3959840787)) (node (lf 6107521051) (lf 1044943975939096608) (lf 6107521051) (lf 6107521051)) (lf 3440961)) (node (node (lf 10805797005) (lf 83570937692184) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1026940568519524438) (lf 1564735) (lf 1564735)) (lf 13208400242012121219110) (lf 3252619))) (node (node (node (lf 319495) (lf 98965375615028) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 837768494790950964) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039095364) (lf 101164197281800) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 7986667575)) (node (node (lf 1695919) (lf 125353386082390) (lf 1695919) (lf 1695919)) (node (lf 1351106279510458404) (lf 981884780365398070) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716465226540187664) (lf 101165002588180) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293467)) (node (node (lf 84023517546408279848181766) (lf 7379508360984463310872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 119852807929920) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909938767) (lf 891813892429758502) (lf 52232909938767) (lf 52232909938767)) (lf 3162443)) (node (node (lf 4228112407) (lf 819749695953223724) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1035947767908532314) (lf 35738356162593) (lf 35738356162593)) (lf 8781695141208057757862) (lf 9060679691)))) (node (node (node (node (lf 286731) (lf 810742499986800684) (lf 286731) (lf 286731)) (node (lf 10625612834976808763408) (lf 900814489917128748) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1459221259681833026) (lf 8634112179761805312100) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 130857655943338)) (node (node (lf 106507) (lf 100064618807350) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 1026919677798563892) (lf 15637733541) (lf 15637733541)) (node (lf 13893198019) (lf 5534689831825006821388) (lf 13893198019) (lf 13893198019)) (lf 3187075)) (node (node (lf 11879587985) (lf 125351037239303) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 1035927977370370102) (lf 4228243495) (lf 4228243495)) (node (lf 14094467220) (lf 127555698081814) (lf 14094467220) (lf 14094467220)) (lf 3391789)) (node (node (lf 10330573015638421454868) (lf 900803493190172696) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642841255) (lf 128650377510976) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181459523) (lf 107764488273988) (lf 7181459523) (lf 7181459523)) (lf 3490145))) (node (node (node (lf 1335443) (lf 94567329103916) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 981879284820557868) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 6051207670890045292552) (lf 15369543813) (lf 15369543813)) (lf 131407411994831)) (node (node (lf 1187981) (lf 109960223064128) (lf 1187981) (lf 1187981)) (node (lf 15637880969) (lf 8486529193584326639668) (lf 15637880969) (lf 15637880969)) (node (lf 1695823) (lf 8781316788803793485836) (lf 1695823) (lf 1695823)) (lf 3293449)) (node (node (lf 14161207443) (lf 1053967664244621323) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605713) (lf 900822188109135930) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426882121) (lf 101165405241370) (lf 66526426882121) (lf 66526426882121)) (lf 3522871)) (node (node (lf 50031738740763) (lf 1035911484024733720) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 1053952271081799752) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 195719848296484) (lf 1044949476047454278) (lf 195719848296484) (lf 195719848296484)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 98965106982964) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 819754094670823476) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 7305649318299359805448) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023651)) (node (node (lf 1187979) (lf 109960223178824) (lf 1187979) (lf 1187979)) (node (lf 129205167055019) (lf 981884780365217846) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 7674737324360576057356) (lf 14966972619) (lf 14966972619)) (lf 3277077)) (node (node (lf 12147957909) (lf 9060679792) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 1026922977675739194) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 828753601907441700) (lf 122610245001371) (lf 122610245001371)) (lf 3178821)) (node (node (lf 10738679956) (lf 7379508371979579588652) (lf 10738679956) (lf 10738679956)) (node (lf 35738356211759) (lf 119854821228630) (lf 35738356211759) (lf 35738356211759)) (lf 131407277777063) (lf 3449251))) (node (node (node (lf 1368199) (lf 900819990092513334) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 98962489475124) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 855758701897170952) (lf 110514274869385) (lf 110514274869385)) (lf 206716307161176)) (node (node (lf 2214731789) (lf 126453166162006) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 1053942375477067830) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 828750302432985110) (lf 14027399313) (lf 14027399313)) (lf 3244321)) (node (node (lf 6715326495144419672198) (lf 8412526029114077249560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217918100) (lf 128649974693952) (lf 101167217918100) (lf 101167217918100)) (node (lf 14967070879) (lf 999900283486847014) (lf 14967070879) (lf 14967070879)) (lf 3178833)) (node (node (lf 10805829783) (lf 8486322023603420708908) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 8486529214475047567450) (lf 175926222913568) (lf 175926222913568)) (lf 128108608659657) (lf 810731499300257803)))) (node (node (node (node (lf 548899) (lf 900814492534374444) (lf 548899) (lf 548899)) (node (lf 10805780625) (lf 900814491527741484) (lf 10805780625) (lf 10805780625)) (node (lf 125907571876035) (lf 125352379547748) (lf 125907571876035) (lf 125907571876035)) (lf 62129856929895)) (node (node (lf 1155211) (lf 900822189115768890) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 98964100268084) (lf 12416508041) (lf 12416508041)) (node (lf 15772246211) (lf 6124985642184786214924) (lf 15772246211) (lf 15772246211)) (lf 3318163)) (node (node (lf 1204243) (lf 126452897726560) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 102260353269818) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 891795195497594902) (lf 52232775720983) (lf 52232775720983)) (lf 3178801)) (node (node (lf 84122774184073) (lf 1035911484024553496) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 1026930672914841672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 111063023157322) (lf 15369789603) (lf 15369789603)) (lf 3424613))) (node (node (node (lf 872488965) (lf 837768490630152203) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 94566053838892) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 7231799291609604079624) (lf 56630687948871) (lf 56630687948871)) (lf 1076488969238724782)) (node (node (lf 11610988677) (lf 119856096297024) (lf 11610988677) (lf 11610988677)) (node (lf 1044936279761125512) (lf 8634112153373526245428) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449747535) (lf 6272631652368769122316) (lf 7449747535) (lf 7449747535)) (lf 3244301)) (node (node (lf 29138736029715) (lf 125353386246244) (lf 29138736029715) (lf 29138736029715)) (node (lf 11216124826914795126800) (lf 8412697184591615311930) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287234073) (lf 7674593220167616217120) (lf 53332287234073) (lf 53332287234073)) (lf 3473723)) (node (node (lf 12550660251) (lf 1026904284635856920) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 1026930673720262728) (lf 105015911276715) (lf 105015911276715)) (node (lf 127558718603460) (lf 1044957172628963398) (lf 127558718603460) (lf 127558718603460)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 1035926877187244043) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 819754096281436212) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 747672310840082440) (lf 40136939708425) (lf 40136939708425)) (lf 1859763)) (node (node (lf 1695889) (lf 1026930675263766600) (lf 1695889) (lf 1695889)) (node (lf 8633913991695816810634) (lf 100063074844726) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040845519) (lf 127552744783884) (lf 16040845519) (lf 16040845519)) (lf 3277079)) (node (node (lf 47830433718291) (lf 8043555118842196099096) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824099) (lf 102262635364410) (lf 12550824099) (lf 12550824099)) (node (lf 122060489179290) (lf 127555698196516) (lf 122060489179290) (lf 122060489179290)) (lf 3342661)) (node (node (lf 1302559) (lf 8412526040109193527340) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 8053850198) (lf 105015911309487) (lf 105015911309487)) (lf 131407143526567) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 100064618610742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 98963563216948) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 1044942874816839688) (lf 114912455598217) (lf 114912455598217)) (lf 2023663)) (node (node (lf 3288473609) (lf 119853210615815) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 8634058111277509328950) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 7305649325995941199894) (lf 5839151171) (lf 5839151171)) (lf 3326245)) (node (node (lf 819742003734659206) (lf 810731503863889944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 1053962166686400576) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 891803991590617126) (lf 53332689952801) (lf 53332689952801)) (lf 3293521)) (node (node (lf 12819095707) (lf 837764095133827116) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 1035947768579670106) (lf 5033746499) (lf 5033746499)) (lf 128108541542600) (lf 83571943931928)))) (node (node (node (node (lf 1335429) (lf 94567328907308) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 1035922479141011500) (lf 2885984291) (lf 2885984291)) (node (lf 1646789) (lf 5460866824533992112136) (lf 1646789) (lf 1646789)) (lf 62129856897071)) (node (node (lf 1155085) (lf 1026922976333217803) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 8634058110177997701172) (lf 11879620745) (lf 11879620745)) (node (lf 14027415749) (lf 7010429357724455305228) (lf 14027415749) (lf 14027415749)) (lf 3482023)) (node (node (lf 1812127763) (lf 7516979207) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 1053944574500143162) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 8191291199919214952470) (lf 65426780905495) (lf 65426780905495)) (lf 3375413)) (node (node (lf 88520954912905) (lf 900803494800850968) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 981894676372734024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442819) (lf 130857454469230) (lf 15772442819) (lf 15772442819)) (lf 3408231))) (node (node (node (lf 1409392645) (lf 900818890580885556) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404707) (lf 1026915281094344748) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217821735768226848774) (lf 8191029983444245594120) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1657386792661942320)) (node (node (lf 647185) (lf 128649974513671) (lf 647185) (lf 647185)) (node (lf 90067113590792198824411146) (lf 1053941276905127988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 828753600296828940) (lf 6375989319) (lf 6375989319)) (lf 3211535)) (node (node (lf 1243022085866012676) (lf 126452897808486) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1466419) (lf 1026922976333529146) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 101165807894560) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3326271)) (node (node (lf 14698373275) (lf 8634103130781108699160) (lf 14698373275) (lf 14698373275)) (node (lf 104466155454618) (lf 1035937873511891016) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892455) (lf 127558247759960) (lf 1892455) (lf 1892455)) (lf 3539313))) (node (node (node (lf 7231862348606289805445) (lf 98963563118603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 837768493180338228) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 792708307113869320) (lf 48933703852101) (lf 48933703852101)) (lf 8121147479)) (node (node (lf 1433735) (lf 109960223391816) (lf 1433735) (lf 1433735)) (node (lf 26941055131685) (lf 8486403093894271664182) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 7305631310497920057364) (lf 62128917192777) (lf 62128917192777)) (lf 3162395)) (node (node (lf 47832447049751) (lf 774702706844860440) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 1026930672914726976) (lf 29140480991253) (lf 29140480991253)) (node (lf 23354671194) (lf 828755801064947750) (lf 23354671194) (lf 23354671194)) (lf 3260743)) (node (node (lf 6375612447) (lf 810742498980167724) (lf 6375612447) (lf 6375612447)) (node (lf 12819325087) (lf 125352379449430) (lf 12819325087) (lf 12819325087)) (lf 131407143297191) (lf 9060401163))) (node (node (node (lf 10268778629) (lf 1026920779927552054) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 900818887963639860) (lf 12282290339) (lf 12282290339)) (node (lf 1044945627757707400) (lf 8191246156226359771144) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1958079)) (node (node (lf 5436219409) (lf 1026940568519524363) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1035927976699232310) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 747680007421476886) (lf 1728707) (lf 1728707)) (lf 3260711)) (node (node (lf 48929945346069) (lf 8633895965198249279512) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 128649974775872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287299617) (lf 127554489614374) (lf 53332287299617) (lf 53332287299617)) (lf 3178841)) (node (node (lf 14966841503) (lf 837764096744439852) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 119854821408858) (lf 15235326147) (lf 15235326147)) (lf 1630363545429098538) (lf 83571944194072))))) (node (node (node (node (node (lf 548869) (lf 83571944325144) (lf 548869) (lf 548869)) (node (lf 35736342700049) (lf 1053936877918748716) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235375299) (lf 126451891093600) (lf 15235375299) (lf 15235375299)) (lf 131407411765419)) (node (node (lf 13490135177) (lf 100064618741814) (lf 13490135177) (lf 13490135177)) (node (lf 8486322024707295297670) (lf 900818889574252596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 127552476348424) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040845503)) (node (node (lf 10805715081) (lf 119855828107354) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1026920778115612726) (lf 3154468903) (lf 3154468903)) (node (lf 1720516) (lf 936849887629803542) (lf 1720516) (lf 1720516)) (lf 3244331)) (node (node (lf 48930482233365) (lf 8486340027006813945880) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015777091735) (lf 125352379449408) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806339) (lf 7674737344151785357360) (lf 6778806339) (lf 6778806339)) (lf 3277151))) (node (node (node (lf 1204363) (lf 94566053412871) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 8486484153190006341676) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 7305577260705321746440) (lf 125907571875973) (lf 125907571875973)) (lf 13503521126143398363182)) (node (node (lf 1206988890263601156) (lf 102263642062906) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12416589961) (lf 1053941275965521972) (lf 12416589961) (lf 12416589961)) (node (lf 13960298636) (lf 666609716570521612) (lf 13960298636) (lf 13960298636)) (lf 3211529)) (node (node (lf 14161191059) (lf 1035953267681312868) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 8412616119798322495546) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348809) (lf 828753601236353050) (lf 53332287348809) (lf 53332287348809)) (lf 3522869)) (node (node (lf 828750302635278472) (lf 981868287690981400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717040857240) (lf 981894677983346760) (lf 101717040857240) (lf 101717040857240)) (node (lf 195719848542244) (lf 1044949475913236548) (lf 195719848542244) (lf 195719848542244)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 981883680853491723) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 819754092523339828) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 720650713075810312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 811059)) (node (node (lf 647199) (lf 9060679744) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 8633913996089433210934) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966989007) (lf 101164465717260) (lf 14966989007) (lf 14966989007)) (lf 3178773)) (node (node (lf 12147957909) (lf 128650377510923) (lf 12147957909) (lf 12147957909)) (node (lf 12282405043) (lf 8486529196882861523002) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 936836689329520672) (lf 52232909840411) (lf 52232909840411)) (lf 3473729)) (node (node (lf 10403094669) (lf 6715425585324827770924) (lf 10403094669) (lf 10403094669)) (node (lf 35738356244535) (lf 1035947767908483158) (lf 35738356244535) (lf 35738356244535)) (lf 13208400238163494748198) (lf 3375481))) (node (node (node (lf 581639) (lf 837769595309211702) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 900818886352961588) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460469257547055112) (lf 127555697967112) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 2023655)) (node (node (lf 7600842271574581133446) (lf 125351037157387) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510458380) (lf 100062001283126) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716473473078771728) (lf 7674737328758622568468) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3326235)) (node (node (lf 84023517546408279781031942) (lf 810731501582188568) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740181) (lf 6443155520) (lf 101716973740181) (lf 101716973740181)) (node (lf 12913153249393488019486) (lf 909828290939273254) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195211)) (node (node (lf 6375596055) (lf 8043600165833586163756) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1053962166686449754) (lf 175926223028272) (lf 175926223028272)) (lf 9076843046387410583718) (lf 774702707851493400)))) (node (node (node (node (lf 548875) (lf 810742494416699403) (lf 548875) (lf 548875)) (node (lf 10625756950164884619280) (lf 8412616112101741101100) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1459205866317692932) (lf 1035953266674679908) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 129207784521898)) (node (node (lf 221195) (lf 100063611633675) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 1035926877187522612) (lf 12416589991) (lf 12416589991)) (node (lf 14698537163) (lf 5682263784414951669772) (lf 14698537163) (lf 14698537163)) (lf 3195139)) (node (node (lf 14027071633) (lf 125353386082400) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 1035927977907241014) (lf 7449468967) (lf 7449468967)) (node (lf 1605780) (lf 1071957876451164182) (lf 1605780) (lf 1605780)) (lf 3440941)) (node (node (lf 10330573011789929414664) (lf 83568655597592) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 128650914381888) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 936857586492899398) (lf 15504023779) (lf 15504023779)) (lf 3514795))) (node (node (node (lf 1597587) (lf 819754091852234759) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1026915279752134700) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 6124994647185017716744) (lf 1630279) (lf 1630279)) (lf 16040943823)) (node (node (lf 11611021453) (lf 5771886603) (lf 11611021453) (lf 11611021453)) (node (lf 828759099600830600) (lf 8634103146174271488052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 7305586270103599759372) (lf 5436465227) (lf 5436465227)) (lf 3326217)) (node (node (lf 12013756563) (lf 1053967666459263076) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 102261024538682) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106505241) (lf 738678305724858400) (lf 48934106505241) (lf 48934106505241)) (lf 3359035)) (node (node (lf 10404224882845061103626) (lf 1053925882802651160) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814629402) (lf 109958679756872) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474425541) (lf 999907975236354118) (lf 128108474425541) (lf 128108474425541)) (lf 3309935))) (node (node (node (lf 13221568645) (lf 98962489376779) (lf 13221568645) (lf 13221568645)) (node (lf 12148056227) (lf 8412535051706494795828) (lf 12148056227) (lf 12148056227)) (node (lf 1646665) (lf 738665111585325064) (lf 1646665) (lf 1646665)) (lf 2023635)) (node (node (lf 1187975) (lf 109960491614280) (lf 1187975) (lf 1187975)) (node (lf 129205167022243) (lf 1026920777310011446) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714443) (lf 891789697939456012) (lf 16040714443) (lf 16040714443)) (lf 3162391)) (node (node (lf 12147925125) (lf 8053981195) (lf 12147925125) (lf 12147925125)) (node (lf 12550856883) (lf 1035930176930496570) (lf 12550856883) (lf 12550856883)) (node (lf 120410684874907) (lf 7305658340891777351716) (lf 120410684874907) (lf 120410684874907)) (lf 3195205)) (node (node (lf 10738679948) (lf 810742496698466348) (lf 10738679948) (lf 10738679948)) (node (lf 35738356211743) (lf 125351037239382) (lf 35738356211743) (lf 35738356211743)) (lf 135805324288199) (lf 3473785))) (node (node (node (lf 1630343) (lf 100064618528822) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 1026919677798383668) (lf 56628540137507) (lf 56628540137507)) (node (lf 128107132035271) (lf 7305793433487435923464) (lf 128107132035271) (lf 128107132035271)) (lf 25233924214)) (node (node (lf 3288473613) (lf 128651921014870) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 100063075024950) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912791167120) (lf 7305631311597431685142) (lf 114912791167120) (lf 114912791167120)) (lf 3277089)) (node (node (lf 711652314142883974) (lf 8486313005409049673752) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 828761849185206420) (lf 8053768256) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610177917086) (lf 127555698212902) (lf 122610177917086) (lf 122610177917086)) (lf 3211601)) (node (node (lf 12819112095) (lf 8633895976193365557292) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 8634103167064992415834) (lf 1597507) (lf 1597507)) (lf 15638257893) (lf 810731505138958360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563771711499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 981879282807259180) (lf 88521290481808) (lf 88521290481808)) (node (lf 1614019) (lf 1053968764695822438) (lf 1614019) (lf 1614019)) (lf 62129856929871)) (node (node (lf 1269899) (lf 102263641784378) (lf 1269899) (lf 1269899)) (node (lf 15637880999) (lf 981883681256456244) (lf 15637880999) (lf 15637880999)) (node (lf 15772377291) (lf 6272559594774731063308) (lf 15772377291) (lf 15772377291)) (lf 3326211)) (node (node (lf 1543675923) (lf 126450683084811) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 981886979388473402) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1044943975268007958) (lf 48934106488855) (lf 48934106488855)) (lf 3211569)) (node (node (lf 88520954929289) (lf 1053925882802470936) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925142) (lf 1035937872303800392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772475619) (lf 114361558040656) (lf 15772475619) (lf 15772475619)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 98965106720820) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 8486529189186280128556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 7305586267904576503816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856716849)) (node (node (lf 1417357) (lf 9060483136) (lf 1417357) (lf 1417357)) (node (lf 1044936280432230536) (lf 1035926877858742324) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302214727) (lf 7010501415318493364236) (lf 5302214727) (lf 5302214727)) (lf 3293453)) (node (node (lf 29138736029701) (lf 125353654681700) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879702701) (lf 8634058113476532584506) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769369) (lf 747685504979615776) (lf 66526963769369) (lf 66526963769369)) (lf 3244351)) (node (node (lf 14698143899) (lf 1053925882802733080) (lf 14698143899) (lf 14698143899)) (node (lf 105015911276699) (lf 1026930674257133640) (lf 105015911276699) (lf 105015911276699)) (node (lf 127558718603428) (lf 999913472794493008) (lf 127558718603428) (lf 127558718603428)) (lf 3441009))) (node (node (node (lf 11074183301) (lf 1053941277911760948) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436579) (lf 837768491032854580) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 1044926382142177288) (lf 48933703852103) (lf 48933703852103)) (lf 1728691)) (node (node (lf 1302667) (lf 1035937874518523976) (lf 1302667) (lf 1302667)) (node (lf 8633913990596238000266) (lf 900819986804178998) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 3293463)) (node (node (lf 30238650343447) (lf 774702705234247704) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 109956934729792) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 7674737337554715590692) (lf 120410617757850) (lf 120410617757850)) (lf 3162439)) (node (node (lf 2214846491) (lf 8486313016404165951532) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 1035953265466703958) (lf 105015911309471) (lf 105015911309471)) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1026920777309929479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 98964100087860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 7453376393276635529224) (lf 128106595131529) (lf 128106595131529)) (lf 2023647)) (node (node (lf 5435957257) (lf 119855827910746) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470540) (lf 981884781841825846) (lf 96768634470540) (lf 96768634470540)) (node (lf 5839151123) (lf 738672808166719510) (lf 5839151123) (lf 5839151123)) (lf 3162407)) (node (node (lf 1253401) (lf 819738700836945944) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 119854284357696) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288977) (lf 1044943976341749798) (lf 6510288977) (lf 6510288977)) (lf 3342673)) (node (node (lf 14966579355) (lf 8412553061706957799468) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1035947769116541018) (lf 13356277955) (lf 13356277955)) (lf 1925227) (lf 900803497418096664)))) (node (node (node (node (lf 1597573) (lf 1026915279751708683) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 1053936877918928940) (lf 3422855203) (lf 3422855203)) (node (lf 15369576645) (lf 7305541231908302716936) (lf 15369576645) (lf 15369576645)) (lf 61030076833871)) (node (node (lf 9887652990688889487364) (lf 1035930177937129530) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637815461) (lf 981883682330198068) (lf 15637815461) (lf 15637815461)) (node (lf 13624713357) (lf 7231790286609372577804) (lf 13624713357) (lf 13624713357)) (lf 3514795)) (node (node (lf 5570224147) (lf 9060614240) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 102262634971194) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 999881586957287446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391797)) (node (node (lf 101715631349909) (lf 8412616101106624823320) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 8412697192288196706376) (lf 12416639157) (lf 12416639157)) (node (lf 15772442787) (lf 891817185730150462) (lf 15772442787) (lf 15772442787)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 98961818288135) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 1035922480349102124) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768159698950) (lf 7305604282303086018568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 202317723467824)) (node (node (lf 253963) (lf 128649974513675) (lf 253963) (lf 253963)) (node (lf 90068884478223274941366282) (lf 98964100481076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 7305658327697637818380) (lf 7449731143) (lf 7449731143)) (lf 3244303)) (node (node (lf 10268876947) (lf 126452897874022) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 1035930175722487866) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 127555698163744) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 120409073868947) (lf 1026904285441196056) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155389082) (lf 1053952272021405768) (lf 104466155389082) (lf 104466155389082)) (node (lf 56631493189671) (lf 130857453863000) (lf 56631493189671) (lf 56631493189671)) (lf 3359091))) (node (node (node (lf 1105927) (lf 98965375549492) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 8412553066105004310580) (lf 12148056197) (lf 12148056197)) (node (lf 44535120437257) (lf 855785093397463048) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447)) (node (node (lf 1695879) (lf 109960491827272) (lf 1695879) (lf 1695879)) (node (lf 26941055131661) (lf 8633977046484216512566) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 720657310145576980) (lf 53331750363153) (lf 53331750363153)) (lf 3195163)) (node (node (lf 84022336846697872777953286) (lf 6715425574329711493144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 1035937872303685696) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 828759099599880230) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 2080595991) (lf 6863008545114027376684) (lf 2080595991) (lf 2080595991)) (node (lf 12819292335) (lf 128650914381910) (lf 12819292335) (lf 12819292335)) (lf 135805189808295) (lf 9060483083))) (node (node (node (lf 110511187370117) (lf 1035927978913873974) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515811) (lf 8412616116499787612212) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249747592) (lf 1044943974328483848) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1827007)) (node (node (lf 9731940489) (lf 1026940571136852058) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 1053942375477149750) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 8191102048734865047574) (lf 1728659) (lf 1728659)) (lf 3309863)) (node (node (lf 18143619768329) (lf 837753099346460696) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091763) (lf 8053850176) (lf 105015777091763) (lf 105015777091763)) (node (lf 12986944728738332016672) (lf 101166478983210) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277145)) (node (node (lf 1318945) (lf 900814488306450476) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1035953265466703968) (lf 13624729795) (lf 13624729795)) (lf 1630363545428901930) (lf 1026904286984699928))))))
set_option maxRecDepth 524288 in
private def p27924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d2044c069011105c6035817082df01ac0b7444980de1122225c06f089537b61ff8dec9b8b01b46e24ef9864a3a5277bc06b03da06640b64e5383da01ac0c98e529deb16740194ef3806e3a1607a8e850d931a9c3eb86c902753ace174873b8e461c463dd87108e0b03d474246d380d607b40cb816c8d7b0c0c07c83e50665032e38387050f8a1f5c36986bd019605822b2ceb307a51136037844c8197159406546ff8f121cea372c6e50dfd1dae39f876a9de31ac436ec7d50db93bbe04680ef05c600fc04f4eed822e05e40af4eeb812e07dc7714ee983da039a748ce910581375e04c8dd69bb7013c6ed427580ca09d2360c6c101953b9e03283770ded3b9608884c501cd3b8e0888ee1898e039a366c7ad0d9908361f2820c8d9f1b3c3ea86c702753b7e0488e8c9dbb396c35247bd8f7a1d2c3a483ec9db71b7c3ac4ed987460e5276bc5c30f821e72736c3f5019639b435e4ea39d46084237bc6f7019539061838e409dab044476a47678fae1d9a76ac0990626039a35dc06101961aec3ea86a500ee00147224e6d8fae1d9c242475b819639b40b046bf81961aec35f87d50f8a1a943ad8075000e10da765c0cb0d761afc3ea87c50d4a1d6c76584368937026c24d4ed38eda138a768c06d062a039a767c45f09c53b1e0f0808f1d8d3b3631b84e49d97001c03b4ec986ee3942763c11d06ee3a32051c03501453b0e257806107ea3b0a762c0611d87116421c4e499c92032a362c6c501953b0606586bb0faa1a9403b4ebf80c205fc0b04eab8aea3aaa75ec6a90ee13aee35d80ca9c8b391413a47578eae1f543a6840e9d673acc06547c18fb21f043254eb780c23ada38cc6a90e313ae6079807b80c201ea75bc03900e53ad60bf80f30602394273bc57509d139460308e770f121bfc1398011000a394273bc0610d5a1b5c73b46f78dee09e2759c6c10e731eb439c4eb19cde1b8272bc0170196395c347470b8f121c2a3a8c7c50ea13abe11382f68ec31cfc3b046e58f121b92756c6bd019539661d580cb1cb206ba6f0c0cb1bc2138a755c0cb09d237866f086ba9d533a7c1f64ea780c203ac04f80751d4b1aa435a42bd81220af2398c7d90e613a8e73786ec9d431c2c3c486b69d3f1f2c3a246958d2a1dda3c1c7d90f051f2e3e687ca8d871b0c0654e9d86820d823a0c3e70e5f1d043974e9b9c660d7a74cc34106bd3a5e1a083af0e5e1f6c3e3866e9d2b13240734e93857e3a460658e570e091c0e3ea87028df71f1437d4e8f8dda1aa63e286a89d0b01947424e8d80c6032c73681669d171f6c3974e8986be3a1e719866e8e2f1c1438b8334833b012c0ce4e85806e01ca71ace350cdd1ace3eb86b28e2b1c5419a4e7b8812141a735c09100ca088473d82bf0df2399e3eb87048def39ac37d469980ca39ea34ac0cb0d321b12346c6f70dfe1a3434a86a50ebe399a741c6bf0195399e73380769d03032c21c86bf1cff1f143ad4e7d8dfe1e243af4e7b844209d273cc3f50a3610fa73bc0730006057a73ac09f06661acc38bc7d70e2d39ce04d8e718986039a734ce69019539be3e286d29cdb1b4c735c7c50d7d39a63608df302bd1c6e34a871a9ccf001c21c4e658faa1b3a731c063007203cc0bf8e6180e61ee606587b90d491b8e3d686e29c9b393437b4e5f83be057a72ec7d50ded1b7e3eb86de9cb71f543ab4e598dbe395e3eb86bc9cab1ba41074e499c921b0a729c12302d91b5636a87ad0df939460af80731c9f1b3c726c7d50d49392e3eb86c89c8702647214deb813637aa724c2731c8f1a5437f47a78fb21e9a722c6ff01961a543614e43863a0b520e0c097038139061108272838304a40e04e3f8be616d238ac0cb0e2a1ee63ea86ba8d3b1a743dc4e3d885216d270ec4d709451cb604b81c08d431a8439642319c3a1cba117c22f0462196271dc0ad0955383e707872e9c730d0471bc6711c6b0d84719c7c90e3f1f6438f477b89f638aa34dc7cb0d361d141f346a38ef61a8c3e386709c630ca41f34e2f8cc210cc28f4e2d89f61422715c41d0a0d38a609983609c4f04cc2844e259bde00ca3a0c6a30e81388e10483e89c430fa41bd87410e531f6c3944e1f8292142270ec7db0e3938661d28e189c370cfc1b04e198692385e0a6836c9c2b14a43384e1382b60dea708c55b14491f0e3e1864a8db704bc32c469f8d3e1b6a707c7db0f8d38363ed877a9c170ef41df835505a51c863e687209c1308d418f82d29c0f0c741684e058662081c1f64e0386360b4a700c49709451e2e3e587cd0f1508a61148227078137fe1de83c10132089c18e82d29bfb026c26583ff093537ee37b87d50e2937e626881fb0add37de22b8c7e888b01bc222419d80d2041c0ce80889beb1d746f9c7ad0da9173e22385c90b9e19626f8c0d901be00ca6f7c229045619626f6c06f099611126f5c4cd093537a626a80e69bcf131c6f2c1f10add378e26384ee9bc31f543b64ddf8cce17d26eec4c500de11a41fb84469bb701a408584750111376632f85370ce1375e18f82d49bab08b41684dd38cde169c6e8c7c90f271f643c94dcf8cba14c43384dcd8cbe19c26e5c4fd09fe00ca6e4c32f0c7d371e1a183c707593716116831b050d370e6e185290a5a2d6a6e1cb570a662d9a56ccad915ae14cc5734ad98a5214b456c4dc1865e0b92232c43308c9) (q (ReplayFast.packedGroup 6 0x134c2254fc1844e0b426dfcdbf1afa17046d84fbf8b5a3ef66e8866e9f7716142d54fb99f3a039c04b83c09f6f3d3c2fe4fb58c763ece34e87ce9f633d846e64faf8b06162c5824f3b9e7610da7d6cca7030632327d5c17b0312340a7d4c10f0202329238bc5f90e2d3e9e2a384849f4b0fdc25241af83be04740d74e779cee1ad2752cea5013d3e8e0758fa1806a02827cfc04502753e7604c831d01cd3e6e23086c98d9201d27ccc117023a323a7cbc68f0d4d3e5603986a70d66028a3adc0630eb53e4e02d80329f2319ac32c4f8f85fe087416e82be9f1b07cc09481749ef7132c7bd4f8b868e0db27c4c1f507720c741f14f878772381a7c2c3c505720eea7c1c7210e893e0605b81d29eff160c2d34f7d8a0e194c2da4f7b87fe111a7bcc72706bd3dde20e850e9eeb191c2d24f7389f614327b8c08d01223d727b7c0b71edb06f40e84f67885214327b2c4290a1d250620f850e927706f4494c4970aad245e21485b892031ccc3908e9c91d70b2c1e048d9892e1542450c1bd0aa51e2e3c5867091031bcc3b747e18fc21ccc3c787cb1282245c44084090852107449488d90a6619b432085a49103245c2ad890110ab13ec28347e1811e024447587c90e3e1f844948f670cae0cf41d98429114214341a4813306c221523f0c8eb0f921e9c3c988811eca240433d8f510fc224ea7b5c4090b491f863f0808b092e13ec2ab8609037616042ce859f0b4a00cc2048f6982a214327b3cf651202220433b87e1011613ec214850d0cb205440a18e158b2a164c01948eb928223ac32e8e15122d220644089011ecb156c48b4881910224ec24b88bb89f61542440c8bb011e02442fb84fb0aa2154c24981bd1142371c1d98881067a0d0433488550cb2054c28683710b6208ac2d04f63812602442ff4f619d3e0fa27afc15306e13d7619782e69eb710a42834f598596182a7abc2cb07753d561a083b29ea7089c1694f51812602447a64f4f8f961ea27a6c5850c013d2e032875f1cfe391c741800d04e93d2604984bb0ec93d1e21c8edd00ed3d1626881eb0a9615ba7a1c1f1021e3b827a0c0630a361f0c6fa81668d6339943584f3f8b2e182279ec03b08aa10e479dcedd00e91b4e09486d29e27027c789820e9e730e8c0ba4f3783ca0ddc0af4f3587ee3c3273cc307044239e238bc2dd043a1c5a724c08f00ca0c340f08e489deb02dc0e745d98b3e3bd22e9c5d30bb21962799c4fb0aad3cc62d086588807100c20086589cb302441848e589d23024418483ab1d213cbe72682749e5b15841074f2b84363adc72682729e5313442264f2788d6111a792c4b30ec93c8e03581f901cd3c862c885b49dd301ac7744f1f81d600d40394f1d862e07f47714f1b83fa37a278cc57d09c53c5e1f884369df307e40358ef89e2b16f42234f138d661baa6f4c3251bd13c462c8860e9e1f3af42714e8f9d1e083a786c4d108893c2e36e81b09e0b03e401e8f049e1339ac03943ad86820eb2783c37507c53c1616f8e789e0713142224f0186be1c7c3a183e69dff15f41074efd83fe068277dc1611cca1b1a776cddb0a1d3b9628d81669cab1d9472a4eb182c23ac40d84ecf8c1e16442cf826a9d8f0fdc2264ec584423974381827305820dd474b4ebf8b7a113275dc6a900ed39d607a84631ce93ad62d982b69d4f192c38e4ea1898a113238bc2ff0e2e0afa74bc3a907c539f601b86c900e539e604f8ea1057d39de365813a87fb0ff41fd86589ceb18dc25a84e49bef03bc01f82e31bed39ae3538e638d6602821cdc17f1cbd0e4e1c986510735391673e84388197079c0654df7811a39d23edc0651c891bde03286f68fb3197c74b45cf80de173a346c0670d191f5e0ec8e628fab03dc76747cd896639da2b4c4c10ad11f161868ec68f8712e473c47bf811a3a9a3ddc1d91dd91ec60378ee48f5f076475f47ad83b23ad23d5c4b11d89028e04680a28f4b0c1c73547a188c637da03bc06100ed01ce030807280f3018403c407580c201d20d7c08f035d09ce0328272814f023405342bf81220afa0d8c08f036106ce04781b28877019c21d443980ce10e204fc08d013d121e0498486886f019c21b443f80ce10fa21ec067087909de032827684f7019413d427980ca09e20b3c06302cd0586031816082c7018c0b1416580c605920afc06302bd121604984848913024c24440a1811a0282052c08d01490b0604882c08917024c245479f8f9a1f0a3cac7cd0f3d1e3e3e687948e1b1f6438646918f8a1a42365c7c50d951d963ea8eba8d171f54345474b8faa1d923a4c74b0e911c9e3a587268e271d2c389478d8f1e1e323cdc7bb0f551e5e3dd87a08ec71eec3b147898f761e5a325c7db0c951e1e3ed87a48e7f1f6c3cd455d8e7e157227cc73f09f11e1639f87b08f031cfc3c047778e7e1dda3aac73f0ea91dfe3c487ae8ef31eb43c3474f8f5a1dfa377c7ad0ddd1a3e3eb868e8de71f5c3a746978fae1bca325c7bf0c9515763c2855c89f31de427c40178d2e005a349c693002d1a4634880168d1f1a3c00b468b8d16005a720c0651c81397e08e80631cbd382604c8e089c0702647014e078132381a6f1c10f1bc50a1e036828685b3026416c42d181320b42169c09905a50b5604c82d49bab02646ea42d781320b5a223c06f088d05b6035816c82e701ac0b9417580d6) (ReplayFast.packedGroup 6 0x1f6a6d9ce8f00e536967f285ac8d330c1c34c4da18dde083a6cfc94d065e231a6a7c62b1e7d32fe07a806f00da353c65f803905c63e52639c06f19d20aa46c384631b11318e037806918c2319422b8c62986b0b8c38a4c238cbe21fe7438e1a8c9b06f4813451d8cd240da26fcd9f09be2484037806d0a3a116422d8da51b66245432688e30cba19b43e487cf0f261a7461a86670bd6184c31c891e8a3b01a428e8da1190d14766cf84df1242308c03580691b42321461d8c730a0a36cc48a88e30a32147443f866d00de01b43e48793186a17ac32c862b067a24643e085850852243a6d9c43311c5369622a8459089e36926cfc4df0fbe308c037806b00d2414c26b90491b4236c463d8d911b5e345415180f71aae0aa46c4830120c2350c82881d90fae3b2425a8d9f0d0e36ca830c0db019e313a829c4df209e414a6d0c4df1b42248282ec7c90e3e386a829c92100de36846d4504980de01b46ba90491ae5355e6ac84631aad33a66d684631b61308e611806f00d2309c8278ce799ce118c674504f889e40c26d0c52d11c5308e611844f206233ae22d845919d5356e3368d1d8c961f1a614cc2b08ae30a2611c06900d6308c26f8c2b0a2e238a61ac4090b0216bc2d2890e89bf037c067844f186a13bc26f4c7381be036c034850709f615bc642845318e5137e0c8806909be320266ec30d1d9130d666e845b209e30d40c8844f01be033c0368d1d09de35e41518d5b0072086c1548d8b01ea0c046a380731e561a946d08e5d04e9351e0358d1b01b6033c0bb817f042e351a6d2d0311b49337666e90530a6614d40a48808a0a7064422790528c9b113c06f80cf08b61932829c0df019e01bc2778da8a09f413c26f806f1b61413e22d8191089e037c067864d89de36e22f4c71f06c917962f4864d0bc933760c8844f01be033c0378cdd09de339a66ec191089e116c8188cea986b064422780df019e137c2778d96832301bc0348191186a31842318d9099b3153424f81ca986b30d426c846301be036c8298c719c5a15ba61ac0db019e30d4627c19f042d30d626c8463032201bc2bd8d42985f05fc66c4c2d80de01ac677817b19b9230e24b860889b3136426fc5330a4e23ca26cc19100d201bc63d4203816e12aa0c8c45908ae01a463284dd20ba253422b86730fa61d24228845909b2137c0c887e300da01ac034805f18763154638842912620e9415482a30746230c42d8c5d189e221c121830106ee1c540ec83e88323417426e894d08ae19cc3e8869f0fc6114422c84d909be113c06d80cf00da01a4827819118aa31c421485f505520a8c2de8c5d189e0c0410d87db03b2085c623419180da01ac0348c2f186a064421482030bea0aa415185bd186230b4816c21b2059417e0348c86a0bb01a422c8457190d416e1fa84849fa3077c7e8487f80da01a462a806b187619a434086670d0a322443f8c6ca0b31c7c1af50578b0616927f3cfe70ce5415612185ac9cef39dc05048c3916e13744614f47802a00147a3487f86ee21fa829c06f00d2321422c8daea0a301bc03584591a2a05fc6a1504f8ffa1374403504d9d6e1a941388764a09705240d24f01867e3c0279ec3f11e794126037806d00d2115c2318c529b773de47bf4c8980de01a464485c118f53686037806b1a3636a41bb85c11b421a1c6dd4d3780da01ac0348c5519fa05fc69b5047a08e4124471853511994126295852f11a5411e3fe87f70a4e1fe2822c41d08f936ae037806b00d2321461e851718f93476035806f01be033c2778db71a3a36ac22d85171199410e63281811865410613d86d502cd40fe06d80cf042d40f62ad87faa07706f40e650398e3e0d8281bc06d00d60f641a7839ca06b01b40358347073140ce037806d0b1e179a818c0df019e13ba817c6ab0eba116421b800700e940b618087da8d1b1a3413a4e2183be0784710502b8ca6195c11b502985b2409e1a783bca04b0fc42298436a047086c810c30f04e9407e2718ebb9d761dc2024c04901fe0222012c01f004a00ac018850b9b96142a80ec4af2037121420787510ed140666f88446a02f134c22346118b2e18422a5c54b0e5940562a381b2a02707a418883d2a023077c08e8166a01f018c0f386c2880f101c32c500d819e03341fc80590065402e0c9816ea0130c1c13d4eb183be04740bc8eb0a00f0824802cf610ce5400e0e781d3024a1cb2800c06b02de009c0734ea18f921e4c2d2448188fa3a842404f8b8b0a16921d0c3a11f153ffe7ff87890b4e1904323866f1c660d8a7ffc7230f9e0d8c7fec6430cdd3fee0f78f9c9ff3125c2544feb8b1e3faa7bacf7506c105161a6814506e13fde30a858b0bf5109e05b82f6882b105421380329feb35746b385f91ae13fce3c787b69fe316142d38f799ef21e627f7c25906e53fb6211847c9e5f3cbc03b4feb8bda16d27f4c09b012e15527f3c7c90e3e3a727f2c7890e453f8e04a809703a13f863908e989fbf16142d345ff857617fa709c6651c253cce04d80971e653f6e1bd8fdb0cdd3f7632f837b0ce23f6e35087d29fb313bc2534235812a025c0e74233846608d432c4fd786aa3f5632c823507813c9e1fb8f269fa712ec1fa85c1087d3f4608e875a9f9f024c25c87649f9b086c12445678ae2159a7e5c10d1f9307bc0734fc7821a3f160f880e69f87))) (q (q (ReplayFast.packedGroup 6 0x401a742c0ed1e2539660f08e589cfb07847484e6381ee40ba704c3f32039159e25985669c07079c7a04de985fe3c12626c4d71899334e04a8cd29bab078c80a4db980723f326dbc0f1014136ce18b8fca9b4700f404f47cd81f61f322b4c1e90ad11f0e03387c28f7f00d43df4cbf895e32fa61bc03d186d365e0f6900a8f77018c3dd454b83ee152a1d0c1470741363e3028e089b170c6c6ea489d9aee22726c3c5c10d1935de04780911ea935ce26a831f01cd355e12182e89a8f04cc1b24d45837a333a69dc34f0729211e2ad88468d7f1afc000800f1e7534e67a786709a6719542f34d1d8b2216da68dc17f19b9345e31f8fb30ce5344e32b839899eb393c03a4cef86920ef221dc3f108751af616e86bc99d7133c18f86070c691a367a3868c99d308848044c4d88b23132673c3c105da37fa63bc03518ed152e098854a99a701a407f8de899a3086c1868272999f13ec2a94ccd8cb20ff4665c59b006533161fb8f02997f0fcc2424caf8b96405a640c10b08f2022263ec22d1c0531de0758f9498e3167424a860898df0b2c1794c6d8d2e1be23abc45d008212c41f88c6d0eae4092636c45d008203c42958881881e22042714c6b809e11dc0444c618cb6160c750866e9883160c61ccd1d0cdd1a8e2e09020832301ac22786a3032230e422d84592062346a61cc06b00d230ec22b904f187130862a9849a8f231a6c33947059c8e09d2367c53f0add13660ec80f90eb5067e1ba8f8883231a8c26c81910a3623ca0c8c6a309b224840c8845b033e05ec22c81171b1e04cc036806b00d220240d081ff0afe1e443a4904f1b7235e446382a91b161c143528e651e6e0fa226cc44f01be033c27786a30322116422d819f0266037c06d84d90a3631c46db44d9833e06440bd86a308b200dc22d8117026601ac03488e30ff219cc0d087d103fe1e34367857e83231a8c0c8851719d5064663084d9089e40c4034819f026601ac0d08c47190206443fe44d99b1e1a8c8278db918d6067c08b8c6100d2320425880df01ba036c02f8c2118ee31b46378c7d06ea0f8c1d484d90d821d6c371851b1b5606bc6f281bd18811366034904f190231f40ae84d911c531f66c7904f00d2320406d80cf042e13641d1887498d701b40348c55060231aa637c06918dd31de0348c2100da315402f830d06ee07947348c6f81fa31ae1548c5c984302340478c21038a3102367c6cf18b13186034819f02f2311c0bb903e98b7193c32b839c98b3079c616c51b02c1307e74f86728d47067c0358c1f0d4601a409981a5207d307e60f819f00de01ac6168c5918b63eac6c484631b0e01bc2508cc501d600dc63086a700e5318607580371cc5316e62c86a3033e307c01b8c5b02f6045c63084a11d0a4122630cc5b02f601bc0368c6119a635dc38286a70d663e8a630cc5b02f603d401b844f00de318482487050d4e1acc0508ccd08c6333a630c49d02f603d401b80730d4a1a9c35982a3197e0c040508de300de017c6688ccb03ce3f3a62dc0f5006e01bc0358d1508c6062468980731a2e1a9c35984a1195e027c17182a319e9316661f819e98a70cbc1f64c4d9b46117c6d64c2d855201bc227903119d11a8e03786a31a7630b469c806f05523512616c19f0d46307c037806b19de045c0998c2d00da3bcc69946a3983e01bc035904f0d4631340ec8d1308c63452626cc1f033e061401b806f00da01ac6268d731a26361c08b8e84989b307c0cf818501e600dc0c88db28d47307c079819f006e01bc03586a3032231348138d04989b1a8c0c88c1f033e03cc01b902700de01ac1548d168d47413c60f819f00d601bc6898117030a03cc73e451f8cba1a8c28f4c3f8266143a60fc06f00d2067c6308c5b183e31ea0c8c575032130de07680a0983f01a4037806b186e05f40998e2d189a307c6298c3f038a3162629c1331c5a01a4037806b186e05f408b81df02c21b4472586df189a307c09d81b1008a31bc24f8c770a8e314c63e4c5983421fe2629c0df01b615ba626c06900de01ac61b8117189a30fc0ef8efb19cd313601e806900de01ac61b811700da314c06d80210e5a04ec36386cb1cca1ad479b816118d602e41dc809f189a3162673c03d027531e62048f7298e7199c8194c5b80d201bc62d8c7a98c7194c2864c5b8a4e14b44904c4d85be0b8462d829b1899313e7d98638988b0ddc3d64c278d4a01ca3eec7cf0ce51a561ba86f689cf1a5427347a18576371a26fc65d0ce1067e26f87a1209e318c61387dd18f2067c06d80cf189e31ca0cfcc79089e01a422b8513208e238c0cf8c4498f301bc034806b18f231ec61b85710a2a238a3eecc6300de01ac3ee8ce708c6344c28a8ceb91e614cc4714ce780de33a4824806b1b52362468a84b306020a8c6ab90611a8615d43ef87d68fbb01b4035845b08b235e468d8d8b1a8e12f402f81e70a361f74614c0f506021d943ad86a5000601ca613c06f184e33ac6734c2780de01a46148c26988b15cc62247a1889e037c06787a109de318a6c7d04f18c701bc6318d8f08b611646cb4d8f9b22118c6c747a1a09e1e826dcc0691b72417c22b8c829b73116c6dc4c7380d601a46238c81187615d428d88e28f430ca40378069055240dc3d0905118e631e2828c45b190540de82f8c731b7311646dc502782fe07646d94e8f8442) (ReplayFast.packedGroup 6 0x70c0de8b7913662be45e6820902b633b2893caa121bf06f43424ae5829204cc1de83c50d0a2a845bc89b3224e2be2342c3bd09f61a12439c55b1c2e21ca481c65d0cbe2b92439d0df02a60dc46ff81bd06da269c1cf815306e237fc0de90fd10e6197c89f8903226d44fe0a98371047244d2439c873226d269e2948537134d437e2ad90dea27b1e3c2d550df82a60dc46ff81bd21be43f4483824f04be420489dcdcb2273105c286513784be093c6e58508a103093c12f8032888319ac14185990882179a389c7131b811f763c487dc85cf1f2c1734dd19ba219ca6adc65f1ab53a9e5808ea72101428e1ec8669219e0e8c85151358cda37466e88fde9fab0cec081810d039d33be0de8cef06921a167ea8685114144ce263856ea23706f427d911b0aae3da489150a3869e428c69d50df805a437a753c665067e3a9a898c0b303a51e7e19f879f09e242423cfc33f0cca1e7a88ac243222944be7c68171005a0d5c84f512d9fe63e2a895c32f22113ace1218eb2a25316142fe5127867e388a892c55b15391c4e3898fde9fab3f5484f47138e261e62891c49321b144862ad89d0a23f090c7f847bd8f7a18fa888c32f1b9244441f34f838ab629aa711ce231f060d8288ec41d2161446e84f83c109f608ca88cc4cd0add445e2678407093540be275902ea22b0cfc6dd511388061132888c69d0e8d443e26a856e9c3b120c70e4e17874a385a886c05503a1442e197863aa21308241f64f918b1e3e42883c2630b754416197869aa20710642dc4fb79f6e19ba759ceb306bd440600f80b3085a41727ecc0950136033406c8fd88fef06443fb50ffa1b20eea87ec0970052427a87dc10f1c7543e62ca82510b714386428884d21c129e62948a78a1ef2a842948a88a1eb050c28650f38b1618542fe50f18cbe197452450ef8ab62a7a876c55b14f543ae875896b0a622a2a875c5370a52259a874c1ef0399382e2148e0aa1cf0ef41df809921b143964ae852b1441438e04b8099077d266e4d9852b179908d629b85290a66266a06bc0cd01ae085c11a50e1a1b200cc86fc1b9213d433e85f81b9219d2e4e86f85310a722e4a86fc99d0a5a26a2867d0bf219e06d40b7507b87b219a486783bb033241ea86ec55b1459436e19782e6a1b30d541ab8032a1af0d3c1ec8c7d8cd231f41dd50d58cbe19745654d9f9b3e20a2869c4dd1b9143460e681d10202085a82ed05d09514336261849a9faf0cbc1f34e0ba19a13ec7998d45037a14342ab814302a2382a7cac65d0cbe2b9a705c1bd092619dc33f8fd71f2a382a867c34f07b219a4851839c9b1f0eec6c78658a19b141c3298657122e37fc86790cd0951433e32b8653122e37fc27e849b098612ac866c1c70a1d432e2498032a19319ac141858f0bde178a714c4f10c9238a2863c33d06bd41de3359076a18b179c2f190c389a61112860c1331c6d38a6714850c85cf1c3c3a283e707da0f140ff83bb03a60ae404e82e687d70cbc38787451b820bac15c809d0776074c1e281ff07d542fe1a783d9077942f615c90bb869e0f641dd50b9865e42de26e8d16a16b199c6665059865e090c7804e339c660d9263ecc7d1db141566e987c90c8e41627ffc2431ffe04cc82a90b38812143a82ac2431f7e41547bcc6431ef142c60a4850ea15f14a42998b9899e7056c67950ad893e143a855c66b2153166c32c50a797e642962ad8c04a14731f41dd4fcb9f962a92850c0b3085612aa84fc3c1077a0c74169509d9532156c551509b95f6156c579509996e2156c5bd50398ce214343e4813320714246390878f06c642442d5509788123ef284acdd10cd9424e27d8f5a8b6f165412885b6a0df0e8c8375091881204cc286508f81f240b2846c1331c591a6e34d866e87870d3c1e14fbd9f7a3e2a83cc32920f1422e60490898ab62fea6adc33f1ab541be141906ea10f10cc29690870ce11cfe39f87c6a10f1f3c3cb85c2a10b160c32d8dd28cc70cfc331864a9c630f1471850839fca0d92840cb0120e628d283fc24320d341a46e6507d84863a6e19f8e9b0ce141ee63e8d3aa0f307fc1f6507785063b6283ac65b0cdd41ce1219071867e0d7a203c405080d41be3358d3aa0d70cfc835506d9fca0d8a179c32905e541ae11c835ea0d30cfc74d4df1880a04c46f8849aa0cf1274261850709fa13ec24d5065898613ba831ce9d06c20cfc56250618ce61f2438f8e9d06c20cfc5634bc997ce14a45e44fcd9f9a19c282fc6470c0138ce7198672a0bb126c26184aaa0a741445d48539136941462998537133d3da62158f68a09f14cc2968bd2a0930f1c7d8504783222382456c1911159236e0c888daa06f00b401782d901ca126a818c1ab1ea940be27680e69d53080c19484d71a2d1ece75486708f0f1e1c3d950278cbe19ba810c21301cd40761ec901ca03f043c0e74c398b16196c61c501d8cd21a227fbc6670bd534e632d8d391fed3fae20f8feaa017163c8055015821e13ba805c5ef0bc1402674d8672a00f1f243374c1f983e0fb27e6c5e90f913f2e2ad8a9a9f573e0c1f642319eaa08c474c4fa38866170a7cac0dd00653d3e2f785b6884310842554f478e4e0d827a0d05d1b993c4e21682670b713c163988dc6907b064441e4efb84ba16ea779c25d0b6d3a862f885e4845b08b418d82d89d3f03dc80f4e918a6e)) (q (ReplayFast.packedGroup 6 0x437e27d84ff0e5943767f1814901ad049e09381d0a1b707ac39650d786a61cb2867c0330372439a172c2bb05c9432e8728a34a18f10a425550a385ba0f9a20dc41b004930ae04d8c2a977f06ec5df508986260c64305507f83e605ba6dbc0411b6d337e1a4836c985f07d43964c2b87f200ca39ecc4719be30bc61546258c4a1e1439e507d822e0582623cc47187606146784c4782f205ec6234fa39f462772836c399072a07e40b74fd18a363f420dbc1b70aa540e63358f790cb12e4e01b8074846b08d45c9502187323f5609686589f773de41ca4fa394ca0aec55e4141828200ca7cac34b069a00ca7bcc35106a600ca614c0651851332e66590d09de306ec2ab4145828a0dc41a580329cfb372c01981430a11385e0e981d104261cb2708c71f218d382e05b84a6828f051c1b94dd98cae0e5235fc0670d7d1b6e36d81d09b4b0354071821699df08548104ccb83e207325e4c2211cf92efe281855296af0b2c05b825d05f12b966d2835e92972d5c564815b131923ee32b8f69037a23ea4a4cad3132e056c5b6492583222052483c1bd0aad240e51f8243157123ee32b8f332246155a439c3f7089117ee2c285fa90b7102463041af9de206ba42cc6151f4520365218243157d0fae1ee81b507790b9e70583eb05ce3014406881b979e14b4298881a901b0fac70582e7121e244c60288590cae0cf41a4834f1546203457d485985ce382c1f5885917922bea42cc3eb05ce382c5e78c050cba300c42c8aa3145e0cfc71b867102661f2c86d8b7a90b3054c1b883eb05ce382c4878913226d215e4da8531179d206e5d4911d136920367b4865f101a43623cdc5290f352016204847c8f3714dc4d542e78f360fac705880505ce0d3c1a4833d0cae427484d855b1ed2197c47f88fb178a4364294880d882e40e2173cbc91c160fac4028e11101a1e6c70583eb100a426c2ad865f067e2dc45e28bf10a520cbc71b8dcd02660b9a406c80507d6382c84e90fd100a0fac705855b02a60dc447d9136900b1e6c1f58e0b09f606f486f8f33217e155c19e8651199604cc0a4880506c21c9c3e9911b0ffe376443c480589f633bc0de90bf0aae332c0a483a7101a437a3cdce0b07d6429c70583eb126a24dc48390de87d70fac19e8349069e1e6c4028aa7181228cc57f824306be1c9c3e99026900b1e6c1f5835706aa0cf432b880510ae1424283813302920544204885910e6206c40e8957006614e42098a0c90b30fac32b88570a1205440a48507100a1e6c1a4835512d6438429c841314f9215e42c8857100a16143cd83eb069e216c4f48a2320fa286242dc24318f921661f583490f36215c402834f067a293432f8a970b0a19c43e487c109e62a2a42bc8050f360fac1a7833d0cae06f42ab8f95199604cc71b885a900b1e6c1f58921124a0d5c1aa86571ef11e6e1f5835706aa195c3cd88570a12141c0a4815110b242bc29b84131006201486c4859929625244e180330a6a104c5df48578f360fac1a7885710b2240c2ad8af520fe28a2481c34f067a195c0de8557199604cc71b865d0cbe2bb242cc79b21121e6c4a4894b12060faa42bc79b07d60d2489283eb06921e6c42b885912070d5c1aa8657037a155c6658151219521ce121906d1f751e6e3cd887307d60d3c572855b12052b963cd887307d60d3c1a491210ab62b923cdc3eb067a195c0de88a10aae120c665813310b60d84391879b1e9a0ae470b485b87d60d3c1a48657037a155c6658149074e203632b81bd1142155c665814906ae0d3c2b681751e660d24328911b01ba1fac4068831106e210442d8fd502b60cbc6804f799ed200cc679c4170a0d21ce1f5887321ba20b441489078ca2446a439c87307d60d3c1a4835706aa195c70582430ab63de44858907179a2be47b4826b0066105c2868149136644bc1d38cf29ef30fac32b833d0b0a090c84887a9037a155c2418f4d057235140de8e178cfe0efa665c50d093e0742439c3eb0692194443288610ab6446c55043eb9c2e0fac6658a33048630244398bd30cba2bfc74d904f0a622eb488e89b69d4f3de42d34ccb9d4e385c1f5858521be332c50c8a2320fa2f244f4507d89e6356c298852d12ae44745064ccb9c2e090c753858507d621cc7ca8dd28b3316646654ea787d6437c5f58e17146a16145ea84f310e63a9a83dc4fd22713ace0de83bc9c2f41ec75983eb1c2e2a2c875852d223a29f270bc1530a1e102470b815306e208e41f590cf1f2a3efa83dc3eb21fa41f4553891920f541f675983eb20fa428c0a490d714da274c5268dcd0f96436c55450a3951625ac8678a4d074e44bc84bc15b1a1141f62c2815306e208e463e507b82a644dc1b84eb387d62aac1f5815306e2248487e913687d7156c1f54c7d8fba169a5e4c3d918fa433a439c243219e42ec0a4907b0572074c04e850f1aae3acc204870f0c8e44f21f5d0a310e60fac86f890392062f2451489e7142e161419f85291ab638dc2788133212e14325e4c90304862f242c28dd29793240c57a8bc920f921ce1f5887321be2744572d0f714d6292c6e687cf0fa61a743a4879f953e1a161978dc90af60fb21f5c55b21462b9443991270d0a06f45168bfb16f22be45e682430b0a1e7c1f58bfc8d0b0f040e88685057202745168af9227f0cfc7594ae590e605241d38ae5225e) (ReplayFast.packedGroup 6 0x415618682789bb3193c6ec4d2b8122023c6954d87897e361a826c0eb00ed412e0ed80fb0d89410e18f82d8a07f131422547419b8e0f1c3a0503d8c92148a681c2b70c7d3176821818b02fe3422618cc31031605fc6814c319862060462e5035823a0582812c11d03613fce11982d08e331ddc27143338e320cca234c46919893ece01a807495af197c32e8ad69f3704b40ba43af86860eba4fdc9db1d3a27ea7a7c1fb02e532ce048808f19653c66018802f06b20ff2751c1d91d46057a77fc7550d713bce07d8efe9dcb43440f681cc9dc304a483f4ecd820e085a760c17302e2034400d80889d4f132c1ff844c9d373d2c21c8e89801e00543ed4e7188ae3c62722c58f1e9d18a626086289c73018c032837c9c1318e465f85fa9b5701241574da79cde1a4427a907c9b27048c0b84d499a9219047534d49a0aa19ba67fc4af09c933ee0a98e2c98e73fcc2d2424184823a6262bc05b1855312e2e08d9298930b3416182e6988307ac04b810f1ce130f607e8ecc9283018476048d3897a4092463c10b00d207f4770489781320c6c0734895896e0fd421b489188d23cd243ac0371f3521a60f38ee48f770fc4229840e8d6330dc35887ba909b17cc2c88ef2906f164430547f5909a1d0a06fc17b01be21043fc88f30a6e19cc3e4871f0fea20dc0998e9d112e14741d3483781be23cc0bd87f90a6e036c067806b00d2085c39e47f582f61fe429b86730f921c7c0358069224a3a7444b851d1e8221ba06fc17b1122037c434833f0cca20dc0ad880910ea1fd2448c5290a56202241bc0df06ea01ac41b486981be0dd40bd806b0fd614ac0ad8837874e34223fad03d02f5148607a80768417107471440df82f6037c06d80cf041615bc10b87f50fe2147429047f580d601a42958c4709f61fd428e88371c5620f241bc8d30a5606443fd8e2b11291fd61d38869041234f2290c5210fd5082e10587f502f614ac06d80cf1122231c41b8921842e082448f489182f614ac2b080db019e085c48f820911223514459491f80de01ac48f48c782f614ac06d80cf00de01ac0348217188e1fec4638209123f33c428d8d428ff7197471c47f582f6082c2b087eb0fe21fec28e85218fe62024294865d211a38e2105c19102f6036c067806b00d2247c40487eb0fe214a432e84df0a3a1f243e382170fea1fcc38f8e0d041638e474c8521008604ec36386cd1cca1aac03a8c490f7630f248fc17b01b6033c035852b1b56347c48cc17f042e352228cc5190c952456037806d1d41243e2cb8f5891ef13ec3eb48e3837a195c1de48d39c56411a105c7d30e921f443c6820b0afe03f41f64521822e13dc29048b7897e086c7224875a18238b2426c7310fbd1ff61218f7e8fbf0d041d747d7883a1432350c5f70c6916fe20484d708f510d622a8da682f705ec47142b79f6619ba0bdc06d02f6245403789210322234c2f885e5056e243c32e80690c5624641a3c8051f790ade0bd89150bde31ca0bdc9210cba05ec43a82b7109a19bc3e987490f9e1a7419f8347086a1f7c03680691d1208e41598329116e0fb448f869b079a0ddc31d8c570c361f5a15bc43502f621d40ad87fd068e2484037806d00d20e9415a823904c235bc6c9890f0a2e16fc63e417b856e24841d187fd1b9e1f2438f839f109a033c06d8217068e10d4034817b1d3a33fa0bdc17b02f2312a15bc34712421974036806b00d20adc1c98329078a1a6c45b45418cd240d21a3c54110ea248432e819111a617cc48783470d42213244dc3410c950d1e036806b073e0d1c33483988d43248433787c90f26160c2d284090f8e147444d85e78e3e0d04714864a8a8310d4490815b0ffa064446985f3121e318420490b08a2315047044435924201bc03584351a2a14c43fe865d1a0a0e8c1d28875109a0cfc28881331c5a179c27988f68a231ff4035806f1a0a0e9442683a310ea0cfc71a8920886b248432e8cfb207e0e8c1d28875109a0cfc21a85110bce04cc71a45e78322234c490806f00da14244a0864f0ca6243c62089150be2179a21accfb207e0e9442683a310ea0cfc45b81770322234c35089210cba1f7c035806918763a6c7ee8e37079e04cc0d08d2103fe17c43d9891501ea10d4826503f924201ac03487fd0a6240fc39e815300d601a449087fd0a6233ec81f8c470cba21341d38e37068233fe28e889a99f72484035872b0ffa14c4684472b80d601a482546a180da01ac67c914900d601bc0368cfb1242197406f80db07460e9443a884d067e0df439586a10e3e1f4c1b086710266144c716856f19fd4526035806d12421ff42988cfc9f2f3e5c03b40038a36000a1bcc343078e0de2631cc630b7140a618f823320513cee0bc8f3aa28f02dc25444418be21102669c1fd19a5368e0768da29b2f048c6cb504d80ca4132734c0631cd138860eb8e209d8b0c1c76240cb80c6032a722c5c11c8a1a8a79dc1d920f9398e22f803b00e91ebe37e86ab00e6001413a400382fe398c22c8df30f5e004c0018f3a9f573eac74e5145809602228a1c6391f66373a8a0c5b50b6e105289ec6130c7144de0878e94a25f3d84337448f891e1542893cce5224b31940bd8d08a247182c6c585eaa237025404d84a8a1fb0e5c145839ca1ef2e9c2ad8bb0a1cf19ac14190c4a1cb09f411b50e18dbe1a9a2edc5db0cb1)))) (q (q (q (ReplayFast.packedGroup 6 0x3cac903520b853e324a904c6d71c8e467c64a83771956075466e8cd101ea481e649829f1931393e727807aa40b07bc0fc8c9102fe32328ffd1ed233e325403281d51cc2023c64781f303ea47fa901c23305b148062cb86070bc5346e8cf8c9503aa07ec0fe81f1191a346c64e51ff9d9232728fec3771939346e68d8c90a3f712e48fccea7194547de7d68c1ca3eb03d48f84c2d83aa07e40fa81fd191a3e646168ca89cbf07b40f58c8d1cbe323a1cdc1ef03f207d4648839b191946d68da8c9c887710ec64f51f3a3da47c63698c1ca3df1de43ae51ed994e3eb40c581ed19210a5e14b8c94887b146c21e51eba3b230728f4d1e51931467e8cf8caa87370e6c64751e79d6e324a8f2c28f1935478e28a8ca6a3c3134c22651df86060c4464c8cad0222132476851dd895e0fcc24351db88e232aa8ecc2951935475e64c90418552326a13dc3ab036500460f2806306ee41047418e8d0df6004413d5041801600348204dfb8c6e03f417e8321063a325464b91a919261a646fd91baa0230bf418a8317192a3274110837704f61b5480851d58a36474e3438ca89fab04ac7ea4e4d9c9a01da16ec16d19190af617f82dd1d2e0af2800c51b200147168e28c1ca3a317346554eab89663aaa8e7c44f01d232947d4810b1922307465391c9831601ea8d3c6370669463e64d828b192546362fb82d8a0ab469c6494fbb9fa6463438ac71519453b56034810901cd06860ed83030ec901fe03f81a102d7066464d408386020c1c64c8ed5192d01fe0cb807f02d6329203fc19b00d612c425784b51942328c656809b07fe3a9c6f680830cd6177403f8fba834306a41c48c95183a05dc1ba80bd095a329c0d4838b07060e1c64e816b194a12c42318ca100f6444c35285bd20a905ae0b4816b231e042c0d0518f82d601ac0bb8375194e463c60e81a907120e2c1c18c952392328420191cd9e06472e2378caaa0ab397482a51c9817a0324256845b096e12fc6518cad0136039c18f8c97044209cc726807a810712b404d84b1096612d46508ca9195a0ffc22280831e35471e64d838919293e4e1fe8f92a2cf07ec0b746d3a32232aa14cc21b060212c403380fd09aa133c6548ca301260a6464881dd0aea1d943b691bd22cd0a6604984b100ce46f414c875f1cfe391c741827303ce078c1ba8c8d0da6323a14cc299195547168de8c9901fa00e403b86a51cb6468465684d5099e32a465191b71129470e16e8c96a00305d464648c7897a231c6544c81a31a17043af8e4720450a661fa84b7112a10e46408cad0b820a6464a4c81a386392464681ed1901392628b8ca69903041c0cb816f1dc205cc800801b191e0dd418c8325063e0c8c6408c99193a325c64a8ca501fa088472451c389aa46dc65451c181ee01da8dfcc99054e326a8dec457194d46ee16e8334a3730e2464d51b78a26329a8dac385193546ce03286c50fb61dac00a848aa363035418e82ed06753a3e0488e8ea35f325c8d6cf89191d309e13c86f71cba000461351a99f0e46a28d5c5c1097e39fc37d8439213f00543514f8781fa0c3c22c8d86918f12dc2588ca3194a026c4634715893a327a1dac30100ca1f6c3618715043208843bf82db192e188c7c38e070bee0ed484f51a9983a469e1508c9a8f0b07a40f08ca90a9a323a313c7850c4d3cbe000800d1e5d3b266468fad1d9146967c68c9aa343326418280fd08b2361c64a91a123470a2c64d51a19932116425880fd192600e403b86af0eee30f28cfc297193546760fc919b02da006c653845708b6329460e8c811955466e64d9199833630748cbc45b194d3e360ea8f8d192206640b94f8d83ae3e3464751958d0e32b28c9c6a3194146461568c9aa31f066c64d518d8b820fc425f843ea31724043ef518988d632ba8c3c0ab03a533b683a873f230d310e69e8c43030633b28c3c5830b8d3aee07b8ebb19fd05960ec851702c93cb667f85f90ede1d9c24341b183be37cc37186ef02c23cb40d8518581ee118c2748ebd00e9451652689e904862bea79cc10b22890dbe840836e98eb11642288c74834306a479c81a09c1f37347078dc6a30710a488d518182a63f8a308c09b0132184276dc4f30cc534ce3288d32894b026c04a84a48787026404b83d907851f0e3e18edb1ba9178633385970bc10d66018802f06b1051e12c8146a2ff10a463150a98cce42a27a3cf8b1f7a1e643218f46a2fb197484ad0951f1545ee715841d09fa41728bcc417092612a28bbc09901363c422cac59504aa245a8bac42920cf080c8339146a2e717c46f651718922128a8b7c4910c1145b62f585f482c7045c0b142238436088c1af4277843609da743c65f1d0e41c28b5c64706bd1df672d877c80f301e48b4cedd112913e627c8016a2cf12c4271474d9cb61d328b2c1e520f9398e07b8e62a2c7197c89747bb808a1eea8b0c66b0739457e1a082bb07653ede2c586151f6d45762cb862b0c15454e15c91530c01456e1e38dc707ce0bce15c82f2a2b30f648abc34f217e3b841ce51558812454e24191468e270aec3895151881238a28a7cfbd0812179a8a6c395073207e4810816ea2970b1c1e045e18c5617828a4c5f1056938f62f7858f1c794496333862b0bc537de1f283031bed008e01880290046007487f433386663ada860c4b5187941fe04c831f226d) (ReplayFast.packedGroup 6 0x328c37385bd0d32325c303838e8dcf18d434ac6030c531a0432c45df896612f465085d78ba6473c80b45698042009c0b280e904e2039c2648ca4833704a464780bb192a00840138165195a066c074827101ce329426284c7098632846548ca30a8e46dc2b445d58bee0e3c64b45699fa647bc2b4419b995a175c0948c8f011e000c0f080bb192a01942ed86c50ed61b0c3bf802f033632a42ea85c1194232ac753844907a2328c2358ca50a8e32fc64f45d5800618a42fb85d48337176c0178f291942326c05d8c950b8201940948c8f011e000c0f08e830d5239fc2ef8f4f02ee066c8cc87191839177e05d8c950b8204a4647808f0006078434a45db897e12ec8fc8ca08baf199c2eb45d58252323c0f083c5017632540958003005a17522ebc5bd195a04a464781e1078a02ec64a812d0256000c01686590b2e17561c78c971d1e00bc010802702ca12d425f8ca5194240bc781438f877a0b6205dd1b9025a04ac016828701763284060c5d70bbe196205dc12d025600b41438083195a04a464780030182476460e838f0176078c65484c7194a0e468f291a0871f03d48f4430f89160ea48c640bb8106476460e8cad097e019c04780bb05a503068f580270042059407380e9025a04ac0168287010632b425f80670252323c047800301760304169ce610072463a060c0270042059407381e303ae32a46488fa91f8e468205dc16502ee05ca001c2fd01760304656802d00060b4c315828685a7000c8f28c99060646d2061c02f0bba4782060c0c1000502ee00180bb195a030618291e88177000c17e8115005a02ec26484d309aa133c6528ca11952328c060828706ea46f40618c8d0a3621a46fa8894818700b400182fd01820a1c094812d07220e3c64e90291a35030631980bb80060bf48e88634810717542ed400381760bf408a802f003600840138165192a0c3c1868301060e32b464e8c99192e020c65280c11b663b546488c1d00060ea486c83b9191e030c6738c930d0e18d401c8ca90aea0b4c0968503191a126c0bf8ca31d6e43846ea42d38192174c65084591d3d030e64a830d193a0c3c65691d3192a0c1c64b830f195a181c65185f7061a327400183b9191e0ea406481150a8e3754373876b0911000e64a83011932059401382fd01823b5460e830d193a00846d98c91010632941838c97061e32b406480bb005e00b416c83e306a61a1c738862b195204b48f08c8d00063282060cc95061e32b42678ca309a632841fa84d519520c1c64b830119320c3464e80c301820bf408a802d0c5e0b4c16c82ed07520ee46498c8f043637543708691007247c2041c30f195a059426480829ce31a0c30286589cbf07a47c683871939393e0ee8eaa8e6f00ec74f43d188de3c0a1c2c4b5097e12ec6528ca11946026c3d84071992207641ba80e9019a32640b2807102fe044c64d8385193a477c1f283d10e6e1aa414591e69a370c2464b4cf5896239c2616c3191d291de6079818b00e91746309842f20821792012c3f7004911ce64a85d119550e6e3438c9c83df391c6744165a3e205942398ca50363118c653416588e632941388165096632a40d88d1b183906c6653919f192a11cc6528165096632a40fe8c9d03f632341bb81f1192207dc7cc82710afa060467a8ea282cb11cc65281d503de32440b28c9d03f207d40fe8c8d1f3232a42ba8779194e14540b086d90f0214ea0b2c473194a09c40b281b1183a0e6c0f78c91233e325403281d5061a1b043778c2d191a07ec654857519ea47cc1084cf587ca46fa616d19f192a11cc6528271073607541868ee68ef30604653439b88e63294138919f192a023c0608c8f03e607d40fb8c8d193a32a48f18010836307bc6488473194a09c48cf8c950362023c000800b191e07cc0fa8c8d193a05fc67a8f36836307bc6488473194a09c40b2919f192a075468d86bb19520c3464e81f903ea48146468c8f1f3201ec0d886aa83df11cc652827102ca467c64a81d50da607ac0f78c1d191e3274047830d0d7509c607b91f082cb16f40b28ca104e230748ed8165194211cc07184471ef63e92138c779233e32541868271193a4814727839a8ef316f40b28ca101c61de43e2cc9f0f5f3c9c6554779807647fa38cc075000e10e22b3c4511e2d05962398ca50962059464681f3191e023c0ea919f192a01940f68c9101f607e464e830d0d821de40fd8ca9194e144c2b34165994e11cc65284b1233e325428b816519221b4c0f581ef183a323c64e80f70f8905962398ca508ae12c407d857d02ca1c6436c41658302467c64a8165185a47f2239ccab08e6464460e4473a33e325403281d519561ebc64e81ef03f207d40fe9205192232346478f99195203cc047847323ae328472f8c9b0552331464c8c9f060200ec7304e5f898212e46568e5f1945475e3d78c9d03ea323c04781ef192203cc0fe8ca903f232347cc92051956467c64a81d5097a146c62c8c291be632643558eb7241511ce227847308de327c650803b19ea31623d7ccab0f5e475a72fc3ff195d1ebe8f68e5f191a07b464880f303f632a40ea83e50f5e08442b98ca68f5f47b472f8c8d03da324407981f3191e023c0fd8ca9233e3254186806503aa1ba437787650f5e12f42de91fb1941397e8f6919f192a0ddc1868cab2412397c64880f3188a)) (q (ReplayFast.packedGroup 6 0x328c65281e7012609c48f18e8c833300bc22280bb089e07846f986ab0da630742eb8c95033232647d691f500f5030e25a80c2833305940cc8315070a030a2ebc6d3183a07846f986ab0dae391c22780030baa175c64c80bd0331175e22780030ba7174c03b45d58a42174e002827283c302ec64685d5018e077c647812f0262078464a85d3239632922e9c1991932000c017844d0b7a174c13c8cad0e0218dc31345d58176323408a815f0ba31b4c8fb42819e5e1bda0ccc0bb191a018c001802f05020c5418b8313192a327464b81e5012206647418271194a173e8e58444861f1b546744281817632340018115005e0084013816501ce3b54074810d183a32440bf81d902be39a46f9808f00021aac6478075025e04c42a341e18176323401781e703b2077c6548c91191e3d1409780c10899030e0618cac83331bec75f8ce882571b8437d822106ee09ca05dc02f050232b409586e701760a046568319193204a46478325193a0c7c64b83ab23ea078408a8c9b19560ab460e830f02ee46640cc807b19221a9435583e50dba1bbc108855b03650c3e05d8281195a0c8c64a830f063e325c720837502ca05ca187c0bb050232b41918c9500ca04a46478325193a0c7c64b83ab04420c6464c91f503c203940478003022a00bc37c86fb1cce1b7c74182c1036612dc2fb830e825702ec1408cad0646325418f8c9704420c6464c91f5064a32740728129191e04b409580030b7a174c65086290dca09d2140c0bb050232641898315192e32542e786f90ba216f434c45d18b9e1be405d828119320c5464a8313192e08848c980bb01ca00bc22645cf8252323c05d828119320c5c64e8313192e0eac18a8c95044207840728003022a00bc73386df058206cc2fb85f9061f14fc24d8ca285030c3c64a86d3183a01840948c8f01760c8464e831b192e47d408a82810bb639622e4d1f50b8240b482a4547889e173c655438f8d7625042de803b0f890c3e017830f096a12fc65291cd19410c3e8fa91f103c201940948c8f011e000c74180bb01ca00bc1878ca1232e46aa187c44d088a16f422786ba83c302ec07280d30252323c096812b000600bc01080270172078c0f08ca9193a3c6c3698321195a307464a8547194205a68cb8d86817704b4095802f02d202ec2a38ca08337328c2de8ea681770c3c6568027004205940b480e701d2066c64e80bb192a04a464780030b8212fc2e48c9103ae0e3a2e4c0e90da63ea42acd1bd1b0e30722a3c44d0cce19642e48caa871f023c37b8e9b06ea4672187c027004205940b480e701d2066c64e80bb192a01940948c8f011e04b40958003022a00bc01686830d0e196465481e3061e328c25c85470d821b14371876b1baa0ea41c782d9192e3a3c2de8634871f17dc2cb8d1a861f180c610427b870e326a0b4c0bb192a09ec0b48c97095a01940948c8f011e000c1c78ca109a2132c2698ca9194632b40f185470bf21b143b5830e871f156465280bb192a09ec0b48c97095a01940948c8f011e000c1c78cad09aa133c6548ca303c6151c736438f844212b40948c8f00061a8c2e087011d1e1d840f1838f19520fd42668ca28ab309ec0b48c97095a03540cd8c9d017632540948c8f0006009c2628ef9098e32846568ca90b82078c747427b817632540948c8f025a09c42b48ca5195a131426384c3194232a42ac8ca30b82151c3698c1d01ea326465385130ba22f1a0b4c19b193a05a464d83871f1905a625680bb192a01940948c8f011e000c36086c31d061b143718e471cfe1dac13d8cad02d2132c2618ca1194a170484f838f895a46f421c41698252323c0478003095a02ec64a80650d821b8c362876b04f632b47418e7f01aa066c64e8115003600b4651838f05b20ea46ea8ca909a2131c6508ca50b820fd47618439183a113c8ce816901110e3e65184ad011e000c03286c50ed617dc18785471952134465083f5090d0c3e256848884f712b408a802d09a613542678ca11952328c2a38dd507ea0c3a0cdc0bb192a01940948c8f011e04ac0018115005a0f140f0819b0ad2175c371827b095a134c26a84cf0d8a32846548ca30ed6151c6ea83f507561754245427b8bae1b8c0cd85690252323c0f083c501763254047812d0256000c016827b0b7a174c6508629192e0e3c2ef85f70c0e32a465184bd0a8e46ca314c1e100060454017822107563a3c34c81b3096e1be429f8ca31cce126c2fb82c08bbf0e3c302862884f7175c371819b0ad204a464781e1078a02ec64a812d02560454017802d0bbe339c38c8ca317920e3c6f58c970a7e09ea38cc02f0336339c2b48129191e078405d8c95025604b42ef85d70dc60f1408a802d0e320e3c64b83ab0a8a06ca38cc0650bee1a0432c86050e31339e0cd85690252323c047800303c202ec64a8065005e04ac09685df0d8a1dac2eb86e3078a04540168ca919ce328c2a38dd50756325c1c785f71a37122c1fa86e699cf323c6108bc980ca17dc30387199792325a2efc5df195212f4373d1e11941177e8f08ca10dce12dc65145d7833615a40948c8f03c202ec64a8065011e04b409580030d82175c25884af1942328c2e98ea68baf00bc095812d03361aac0948c8f03c2023c00180bb192a01942b486c1004e00840b284ad01ce177c65486fd078a00b42eb8ca1096e) (ReplayFast.packedGroup 6 0x1ec76e8895194633ac2de849d087503260b2806d0b9a225c1468635192e324c2fb8f8e81870fdc8c440bda08232aa05dc72d191d020e0ee8fce80e30f94108402b822230b2008cc91183a05fc008839b017a031c0368cdd19290046013816500220c647714027800600a400c802b0136328c65584b71942172c23790188023324460e8c99002212b40b280e7004e32543438071193a0f9460e817f017a03248d18cab192617341998dc52385009e622839a80230c8c1928c95188a3272001c02f018632840958c8f025e04c400184ad097e12f425b8cad1952328c2a686950935000e0958c8f0176323400181150042009c0b281e1195211cc0088083195a0b6426a80e702ce32947d48eeb0216324464c8c1d02fe13620b3c0c3194246f40418cad03c232a43698c1d01763234001806308e600441d582d9087e3b2a041c01103c232a4010812b191e059c64c8eeb194a030c6508083192a0eac00186d30ab1059e0618ca1010632542e081e1195200441d58473017632340018021004e06640ec8c910da63d0c60e8f87194900462398083192a030c65080bb191a000c0b38315195a17040088c9d062e0c7464c8c971bf61a6465287010ec23eea0b3c0e508e6020c64a81e11952030c65080bb191a045405c827123ea329464c85db06320c4c0b38cad192e1b5c2e081ee862b11cc0418c95017632340018115064a0c7c64e8c9703ca0ddc76f41b3854a3072041c0bb191a030c6508e490da630740418315193247d405d8c8d064232740f2831b192e024400181b281070784654812b191e04c409780bb191a000c08a802d075611cc1c88cad01060b6414383751d1a10fe0f2839a872310fc8ec8c1d01860e4465044738186328405d8e49191910fe0f08ca90756030c65080bb191a00840138165194a3d0c2638c9101ce07640858c1d02fe39240618ca10176323400181150eb61afc04984550e290eae010802702ca03a413880e7098e32920f0c1e1061f467c64a41e1875632640618ca1087e32b42e0830f017632340b2854708e607841ba837707c63272187c0c3194202ec646811506260c5c64b8c9d06ee0c3c4344547825606e464744738186328421f8cad0b8202ec64681e70a36000c0cc443f8756326405d8c8d03ce030c650851b0256323c001811502ca0c642b482d91d1a0dd41bb8c9d03720f8a16cc12b191e00bc01680910126325c16c8ca2875747c48fa80bb191a079c0618ca10a3604ac6478003005e00b40cc85c1195a0eac0488093192e328c18f82d9899e181c16c81bf09350eae05d8c8d0006079c0618ca10a3606ce08a8fad0eb506667a58e89087d04ae0958473195a467c64a80bb191a077c04780c31942000c08a8021004e059418c85690332039c76a810d022230746488ca502fe12c47e88e690c0632a20ccc473195a02ec64681df011e030c6508063000612b426784d509921b146518ca9194a1d841fa851b237a10da095c0bb191a467c64a812b06ee3274239867d195904ae64c812b233e32540618ca101763234010802702ca066464e81b3095a12c446380e71f5230743d68c90836732640cc8c9d23ea11cc65680bb191a077c04780c31942000c08a91d51d19066609591f5233e32540cc80c3194202ec6468021004e059425684b101ce32940858fa9183a3114648412ba3ea11cc656919f192a02ec64681df018632840018115005e0394192831f193a325c1bb83ab025606640d984b70a7e328c318849a88e7467c64a80bb191a077c0618ca10006170425f84730b9232648fa854706ee173c64e45c988e6030c650919f192a170405d8c8d0626325c724901088e7030c650919f192a170405d8c8d022a0084013816508e61724074827103c2039c6528377098e130c64e8ca919463a5c3e145c98186328425f919f192a170405d8c8d03be023c03180030d861b1472387610a8e189c64c85c90d46307400a8005087e056c7304627817632348cf8c951936030c65084bf03be000c04780630d86391c2e0829b2046324a2a3c0c3194212fc05d8c8d03be000c047919f192a170437b44738186328425f919f192a170405d8c8d03be023c00183750dee07860618ca10176323408a8021004e0594074827101ce329426384c31952380c65141998186328405d8c8d011e077c08a80031c923a32061c1e108e61b4c60e81e10b7a06641ba80bb191a00bc1bb80c3193a02e40f381df02ae32a464784d1025e04c47c48c970d323974352854700f5030e0178027017632340cc8377193a000c0f085bd01861b4c60e85cf06ea05943138c990f6232941388e8f192e3e24647808f0fb61aec10d844f192646c422246278da6307406181e10b7a000c01791f50c4e134c222844f1e5e1aea313c00323ea030c0f085bd1d1e325c05d8c8d03320ddc64e8375195a32ac31383b5011e46b2313ccad005e18dc1e88ca48b9f0c5c18e8c99192e47d474740c3833202ec64685cf194a12d42598cad1952030c64a860386ee0e6a2e7c02f095a173a2efcc9d1f3a325a2edc0bb191a008401381651e3a044464e8ed106ee32522ebc6372329139613884e483c300bc22680bb191a000c08a84ad09a2132c2628ca9194632940f3809304e207842e8875a83c302ec64684d123c632a20ccc0bb191a000c08a8199095a134426584c51952))) (q (q (ReplayFast.packedGroup 6 0x2f464a830d1e56324c14f8caa817b000c0b291b902e902ee001816502ea05bc03f817706ea009c07480d50da6307405d8ca51f52044464881a919320e241c3838b0706325464e91130602076c2de8c268177329c001816502ea05bc03f8375004e03a406a86d3183a118c05d8c99021a32440d4828f070e0e2c1c18c95193a444c18681db0b7a0a0205dc6d309ae000c0b2816f004e0ca40b58112804f04bc650812b004e134413b8ca8804f1b4c60e80271f5a04bc65080bd233e32540958027191a079464e816503be323c04b806f03ce32a478d8cad195602ec65286371f3a325c18091f503321ab438d91bb19360a8c649402781763294013812f194201bc05e919f192a0c043698c1d000605940ba816f06ea05dc0cc86a51cba39041398279192e00142de80991d4e3b1c0738ca3193e0c7c0f78cac833302ec652812f19421b4c60e80bd23ea032403d8c9f089e05b61fb844482af1dc4271412b81763294013812f194202f48cf8c9506021b4c60e91f50256327c01d845f12823cbc049819a8257009c0978ca1017a467c64a83010da630748fa806107ee04ac74180931946055c2de8f2f089e37b20abc12f1942024c65184cb0f5d04ae0978ca10256111409580bb194a009c0978ca1017a467c64a91f509a6132c6568ca30c6e024c22485bd02da0ed464e412b8da6307405e919f192a113c0f040c98076117c8e040bb819204bc65084c500de1b4c60e80bd233e32548fa816503c604ac0f48f9d192e02ec2de8ddd193e00ec0cc87690d521bec03981571c8106660f1812f1942131405d85bd088e0fbc0cc8ca3195a0594037812b03d23e7464b85f9004e121a0d6c1d9192102ee0cc8ca3195a04bc65084c502ca01bc0f1812b03d23e7464b85f9233e32541108027017a0c0400186990df2399c3b382c10752122429f81ad017504ae0cc8ca3012604bc65084c5004e01bc05e919f192a0c048fa816502563a3c0b685de825702f48cf8c95060247d40cc8ca301261b4c60e8027025e3284262838f195616f40958ca682db009c05e919f192a0c043698c1d23ea018400181650fb61bdc002837506ee39840b68c8c83d332740f481db1952378c64841e3825e472c6504199825e32840f1919f02ca04bc650806f1ce602f41948199064e32742628027192a0c043698c1d23ea000c2de8299089e11bc797816702ea0e3c3358785240237f214cc12f1bda32820ccc12f1942131403786d3183a02f48cf8c9502ca3e7464b8cab08de3dec2de849d0d32327c72e803b0d4a14842308ca6804f06640138ca483c7472c7bd419983c632a405e919f192a0c048fa86d3183a06640b38c9d025e328403784b5095e32b4651809b1e35009e0978ca1004e32b425d8ca3052f472c6f6402783c632a405e919f192a0c048fa86d3183a06640b38c9d025e328403780271e35078e05e919f192a0c048fa86d3183a06640b38c9d025e328403781650966130425c8ca5195a328c1928e728333000c0b2816f0006059403f817482af0dd4001816502ee055c16e41698b820662097c12f194a05a40ccc0c9195905a63698c1d017a467c64a830123ea05a2097c42f017a467c64a83010da630748fa81651f0e066422c84b1195a1a342de81e3192e026418f80e700d6323414b8299012604ba14cc0610eca3a0c4a08ecb0d4a1bec002807b02b609ca14bc1e5055a32720f1d19f192a1b4c60e80bd1f0e32b42178199052e32741928299055a32347918097191e078c8e942ad83ce474a14cd19f192a088404884b10da6307422c80bd060247d4030800302ca1d947418ecb0d4a1bec03d827302ee056c14c4297a33e3254110809109621b4c60e8459017a0c048fa80610006059414b87651d061a9437d807b04e605dc1bb829982de323214bc6d3183a116405e919f192a0c048fa800302ca0794646829704e63974352807b02ee05ba14bc1e5191a0dd48d242779936397c0f38c8c817b02f464c427188b247020f7c45f1d760fcc8e086150d4a1d2c24341b384ee00e4726416d82ee05b20cccca1192a066464981ef195a3e1c8f841998602019c13884ad000605948d48cad099e13546518ca901260fd48de81990d861d947418e470d4a39fc655843720020dd42e981b28333000c0b281e7191a1b4c8db8c1d112a1d7c3b08e470d5e01ec2e98177033107be1948299238904c68f284d1193211341fb8c9f00760ffc6518ca708c6134413880771d7618dc6558cad064604c20f0c30123ea000c0b286a90df601ec2ea81771f5a06661ba816c82cf32340f28ec882631abc3bb86a50e9612bc7938c9f07e630f424386a1195904ae22d84611942327c2628f26822b16442dc40c9993632ac14b8cab017a326464d80c9192247d40b2806506020ab41518c1d1926086c653818b1e563adc1ba86a50d561c0c72e86ef04ea04ac08a85bd193a1a1c15e8ca9192e020c097cceb194504560c58114825747d41928c9d022b076c1f28579042101c60ed80708193329c08791f5099204540978c970d4a1c0c0958c9506460322097c6d3183a13240018165025e01ec0bb816f1f5904be230845b193e32842e58f268257000c0b28e5d0d3239042de83751dee32341bb8c9d064a18d42fb8ec4822b1b4c60e810f0992059404c831f20fe3ba40378191191a32846538fad0a2e) (ReplayFast.packedGroup 6 0x15340cd83bb0e591b866d486371b1112fe03384bf1d01104602284108dbf1964281c5030a0200ca36ec4b50c6e13a236bc65b1f6d1b5609784cf1eb10c1e1108307057d1b4e2cf82c90c151b1616582f68d8302646b946bf81a2038c27746bb8bea366a356cdf509111a8e04882ff1d051a8608884ee8d2b08d45d8852b13491a3632b84fd09fe42047af4629846a26c45cd853517a9189e05b905c8c0708e474c45df8592167c87242ad855a17aa2eecf5b0ca6245a2b1c1ab0ac5176e2cf82368baf0f1c71145638fea0fa226cc3c7068637347d88fdd0f921f4c0bc81dd022e3cec39887491cde371c1d783e70dda024417f8eb101f213642b1820e8bab093412d80328ba70f1c1d74309861a0c246ae422d8caa194432b8233045a410c2f140d98ca21a2407180e501b243647bc83e28ba304fc0a58032897b0f8c344443d897a10f22e7c1f1042d173625b905a870f04441c345678962159a013c111004d051e1d281468b93165c89245b78b2238fa2b4c0eb1f65156601a904c8a9f144c46941f3811a32ca0e0c1f30381151e1a9902089cb197484344df934e266a26ac3512155134e2a78df0894f37b466284a6833f15340cf44cb80ae3892244c1df2069028e16f80a281df03bc61a44738c9e344a237c15102861662226c47908ee080a03fc07f157510ee195861d0c7501fe5488abd0cba2a9c294866d0fa61d24539843b154e2af4294865d0cda1f242378ab50f9e1a743c98a731b9218fc4ec8329016e01fc17d8aaf047211342d6446f957a197455385290cda1f4c3a48a7308de10ee26b84dd1506107488e8203087625c2237ca73157a197455385290cda1f3c34e87631b922764226846515061074833444d954e10242ad88551539112e19484d70c7d107e1e3841e888f10a4858418d82b6063221fc227208510ee89589d8885f13ec70f4285850a08da20fc3431c2507be2f981ee882b1f2c33744039f6a19ba1f7c41f0be63bea15ec5f305790ed60ac81551cad0eae627866c873714c484b439186f21e946e3438d8cb60e34630438f89ba11921c6c40920ea1f242f387c68717090c6dd43278b4e3f941934389892610642544387899213ba1c2c4970c1e1834329867b0aa10e0e334906c86e30244749436f821a085a1b1d04d01d63a92199c2cf046d0c9e1a08362864b420c7bf417f9a6233e40bf8c5086470f14344432186861f0215bc65b056e18e218cc69d0e450c56020840f1dfe0282187c2430f261c7c8b585a685bb14a426f42d983b2083a169c34115c90af620f85ba855b100c2224299897a15cc28984370efa14ea14bc11910e90a3e25c8fa68503015c02981d084f70aec8794279874a0534284865709fa13fc1b7427780620b4416b831f18e1044e2cf8112844b0b2c17c41efa28216dc70a8415220d07a6215850c83c719745e141e183fe3e020d8c2831d410636339818d0d3e1f420d6c09b099a3f120cfc1f72231066e1a790d683331074255416ba24e05ac66b8189186505ae0c1817d184905a6506855b141502f603680bc82cf317462141658e760d7a0afc6150c7104c63098836825f0b2c307412b8066167c1678113892e183a060d13b006502fe06790fb021e315c25340bb816610ac254407f84ba3912039c3251f91009e18c833a802303ec792400589223cfa001c30f1936000c1808c99055232aa001c003004e03a43698c1d000a00447d484b3096a01fc6548cad192a059c1cd4011800a1b4c05d8027022600446518073052e3282008c003191a1b4c25d84b9002102ee00280c70006323401380e901a61b4c60e8165022204341c28ca5192232b4259807f02fe32a464a868719ba327203fc07319421b4c60e84b3096a32a465685dd026101ce0018c8d004e1b4c25884bf097a32947d48011995a0044654400b86920dc2002c0bb0006323403981ad00e6000c64681e7195204ac0028c95001601fc05f838d018232840138fa90da630748d091948183009c7d48003191a079c65481df191e1b4c60e81311e8a030205fc02700e605ac3528703000632340ef8c8f0256001464a800b00fe326406981651f12325c8c7821d057901ce0958005192a002c01380e90da6307403082d28017000c646802701d2034c3698c1d02ca024404780bf0002002c64b8c8f00e60ee43528e651e0e057a002c0030da630747d6812f193204ac0b4800502d61abc3bb8027000632340ec8c911f52079c654812b0332175c2724199804e000c64681d919223ea436981b1183905ae0138003191a07646488fa901d21b4c60e81b100f500160978c990006323401380e901aa1b4c60e80610eca3a0c7308c290d4a1bec002807b04ea113c21985bd089632820b4c003191a009c07486d3183a024404780bf192e323c0cf8e50825f04ac0018c8d004e03a43698c1d021a32440ec8e5106ea01fc048808f235d01fe0018c8d004e043464881d90222329407486d3183a01843b286a500fd04ae0018c9d004e03a43698c1d233e059c64a40bd844a3e4a05dc0030ba101fe65384632391000e001816502ea471c05e80bb1942000c0b2816f004e1b4c03f8169042a044a03fc0bd19320c043698c1d01763284001816502ea05bc03f802701d2466c34640bd800605940ba80bd04f6327205ec027000605940ba816f02ee0dd407486d3183a)) (q (ReplayFast.packedGroup 6 0x1b4035806901ba1794309875f0cce40cc090807708fe1fdc46e88cd11b62354298865d226a34846be8c870806056c07a81b280ef0484037806d01ba199c3af90330bca184c0c8806909ae01dc06780db119a23bc472847d0c72102489640db8a2201bc034865d01b61fdc40183470ffd036e26b9142819f144406d80cf100e23c406f8531042e247a03bc0770a22081c03580691b7a348c0c18c8a840f1e143fc40df8a221df427c880680ef135c090806f00d601b406e86670ebe17943098d33032201a4343916104de037c46e847d081201da06fc06f00d601b469991610dce1794309819100d2037c1038805119909be373894501be23ba03bc06f00d601b406e8667024234cc8b086e7040e3ef403b420780de01ac0368d3322c21b9c81985e50c26037c7de88e481bf037c1d5412180de01ac03680dd002a17946998511004206443be80cf00d2238440487e511e611f423f849d024209bc15985cf0d0e1cf469b9161074e22341b4815b19ee344468c8d1519e2086c1e783cd096e081c3ed42b38a22202406d80cf00d601a468f8919190909be28888090efa036c067892102f50486295817a81bf144403780690a6241143fb40dd802a24fc28888010efa036c0678120802b037c13780150a221df440489350566037427cc20902f50ace034806f00420644470847f09ae11f420485830a2201b427c82b3047209641d3886105a6147445344f986522534639863e81bb24d42c1806901ba033c03684f906760aca27cc935105201a4037819111c211f4204877d047216ac3cc874918a6253206fc26f002a1444010877d00de01ac03480df101224d41548583129a14644148d9f09f1146601082a305520e0a27cc2b718621ef43a184d70f263dac23d439f87062052137c01504de17cc823426f80de01a47f680dfa08e005628880210322196c00a80770cde1f4c3a480df0fee23541cf826f0536097415b892484df01b40348d1d056609bc46d439f80420a8c0c885dd11a9037e00a85110a82037c2f987fe81bf15042f9801501bd0ade3be806b00d20cbc6188c5281bf1df4288802101b6033c035806911ca14c40bd821701be0824623839f031a21e2137c3290fe904860bd82170a6e08246a54077832201bc03488dd126217cc7f640158cb61df4010819100de01a402f858320ea1f243e787c70e621e5c394801500ee20c442d82b70b8617141cf88dd110e1f8c23e826f054631846e983f1008e146445283c70686174c1908e130242150c27c472d878e428c6e3451986923d7a15bc77d004241d400a80770fa21e3428880db019e01bc034885b056e11f423d82a309ae05ec10b8537041215fc69b8d2f1a86350448f8c80856f064446e41af82a6143a03bc511100d00563be802120ea1f4c3a487c90e621e4c2c185a30b7a1444037806d00d23dfc2d28239008e102441e83a706b606bc1948331065e0acc2fa847b09ae0adc30d8615002a1eb43f388030fe231bc8ad87f2802b184c83a87c70b06196c0c8872d0f8601dc35286a71cb61a5c1248db9002a087c6768519086d1f0e036806919123152396c06f00da01ac3968cfc8f5b14dc0bd41afa0ea1f3c34e85a30cb616f428881910c7606bc30987f70bea1f0c3d6483d80420e7c418c0df0a2300841d185108feb196c3fa45118322447428888e08feb185420147eb8c26442a288d11d004214441d2883c8a23064488e886d0cbe23743f588d50cde1f3c34e806d00d20cfc6a48e350472010c3fa8329056617d428886390c2619bc3e4871f0f8e01bc036875f1fee236c2c08fbd22a2192a288c65f0cde1f1c3e487a7032218dc3af88db0b0a3ef42fd85110c951fd60c8911d10da197c19f877d1c6a04cc33787d30e9201ac0348efd07d91fae88e8021032221b41d2883d0fd608e474347eb8042064488e886d074a20f419f865f0f8b38d4395c13322fd16fe7df89268a8301bc034904488e70ca41c1c0b705f506be037806918c216fc68140b9817201d2010c0db0e56033c10b817b004220243be87f901be0b741ad87c9035e1cc43f88153039a337c0d585d30fe506be2a087ea834f03cc07a87b28043069c3e2877d00d601a40b3816b026607240e1802118460e6c420402180d601a40b5813318ba00841d4851d10621b9c43785311a12331c69687b31f9a06bc777402180da01ac010883110820e4c6e783c51ec100860bb806d004211cc74e836110ce0cf41c1447380da01ac393871f0fa61d0c6e783e910de0f141c941a7834e01b403588f30fea22342398e2a8feb033c0bb806b00d2059c037815b1a0a342428985cf1a151f16035806902a605aa3d8c1530a1a195c1b641a78efa411c0c8806d00d61ec41c983c5034e233432e81ff225d069e0358069034e059c3fb47b1a08e0644436865f00d601a43d887f702d604cc0a9883d067e38dc3e1c53111991ec60c8886d00d601a40d28133208e197c0a6887f10791ebe28b8d6a8f5b01bc0368dbe8b6f108c2db477d82f61df42ad88b28f0b01bc0358dbd1b6a145c691477d8ef622b23afc06f00da1cee2cb862b1fed1cb62e08d148e330b3c1e0405980b24432373c65d0cbe21ba21ac6e7190610d46d64715943214b45064703851a45b218fc6090c1e0c7c7f946e7989a31d463f46e58c2e136c31c454d98020aec59e419b824a) (ReplayFast.packedGroup 6 0x3640c681491c3e38b428784ff0812144426c831d863a3ffc38a852914110c7653c8a7c81b31f640368669055a03640a48e1f1c5a143c27f84090a2205a426c40d98fb201b433482ad01b204cc18e84fb21ee0f8e0d48fe71646156c592431d82a2050c33485070812105c31484cb0d2a19642f282330b021f9c1a385a50fba0c7206cce2d0a12143c27f84090fca43dc06c862b08710ab65db8ba9055a14a45ca42ad817a052415641698ce61f240d4830f02d10ab65938bb7176a2d7453f83410ce640243e487cf0fa608e4398869d0e9210141e286890c26442c50782139f0241e41c141a9a1da29f206ccc611756156c5d040bd964e2edc5da8b5d1752267c53f867304120d043e990090e9208e462983ed08e6283a036c06d02920f8c32784fb09fe385c27e86570ca60364287849f00aa150c2888d4f017a069413f902a834b375c7218688817b02f486282a5054605d60d481a5042605d206cc7d901b20f8c27f84fb00da052428784090a220ab23f3c7f11a922cb45de8699868236ea288c0b71c2d13665968a87063a0b4a21cc6730f921e4c7c58bad0ab62e8a1f1ce1f00d90ab6156831d18c22ca45dd8b5f15ba284454083c7065e144218ec7e7150d0ab63f882d31a922cb206ccb27176e2d7456d843914fd01b63ec83a7045e0364329865709f613fc27e818d02e234244a586bb09b20544282854300da09fc862406d9b1a1aec2de84fd09f609fc6b5806d20561a6434482ad063a038c1f146998c56189c6eb406d844e0a9414f8d7f18ca3614036869889b3063435d8d99045e33943f284d91b351f963448701985e1f9486844d9822e16f431585cb222e36446ca8e030a362c8426c8b9a845f377c0c68d9a81b314240a881430fb20e9c3ff84cb006608bc11987f90b7a42a40c68d931ad636646bf8d090d321c043b0843d1b22430c06c84448ff317d415a87f905611ffe78c85068ff3042404447f79dc23b923f9cbab0a522e5a3f8ca87210a2a02156c6530cae0ab23f3c24314291f960fa90e88fc746043ecc1530d1a1422202c7df080a0fa23e1cba90a17156c5cf4015802a142a360c0150d811b7e00a86de8a07005428144cb802a132a346c0150d19175600a85d48ba300542e840d9802a0362237c01508dd09e600a8278835b00540d64599802a16623d6c01518ad00ae00a802a80e7005403940c1802a03023d5c01520711e1600a8e148efb005487f475f802a44da0f7c01503dd1cf600a90ce8dcf005467746e1802a30aa34ac0151cf918ee00a8f94828b00540a24629802a3de230bc01511f517ee00a902e8bd7005486c45e5802a42d22ecc0151999172600a8ffa8b7f00547e345ab802a3e722d3c0151f71162600a8f428acb005478d40e7802a039a019c0150065150e00a8dca8a833e2c7ef8409047204421cbd0bf1dc20e5a290c2391f7d14760d38f588a3337b42f5451187ce0c3c3a144f9861e1ed2193c243064d11fe00a80b71f02080c8a38c4103a111f61f382b90652109a191c613064510e61e3865f068238d43ec9163026610160d581ff03990eae2cb9122873f0f1c78043698e221e246e085a7057216043054347816e0be215bc2bb1b81044610191470706044483242b385061722028c0510a190aa64718906837f13ec49d412b802a24a40df812a84df0b2c1c2420787b241ba0d9c659034f00542ec41918c56243a0c6c6950c5104c615c8130824f0b1c05b812707f610142544127802a433c01983b9024d05ee86d81d282ab076c2018d03062212d407d8564828300540a781408243048c0b740f59faa05ba06fc58b10b103761f8840e81b714c40c640cf84720e0a03bc15300bd01be30a910a80db00ec72e86a50a4101ae258843680d300d474f405f9ebe195c286402184b23d7a00ac02103221df400a80770552036c03488d70546033c02f84d7119a1974681832f073d01a63be80210322005403b80db0a220a8c2f88801127e017c26b88e90cba373c2988d030f9e1f4419583310d3a1e3431c806901ba037a034c06f00d601a40368c7b0a3630ea036c06f00da01ac07a8d751a2a35640ad81b281eb01b40358d870a3633f206fc06f00da01a46428d7b1b0e36ba06ec4d70a2220043be855f02f608242bf40db91ba17c449e40cf8be2238202fc191002a01dc067805f11d217c446640cf8bde17cc46b405f80ee033c06d80dd00ee01bc034847b081217c432e866f0f9e1a743e48793002a14440c8806f00da01ac03488010fc2249c2df85310b4a18ec31c85890b0e03f402f8c7b18aa30ec25881592059017e037806b00be00e48e08f970d4a055472d87ab1a29037606780770042197433787d30e920aa400a851100de01a430980dd08f6102448a88010a620adc370861300ee1df4010866f0f921cc43c982a9002a0644036806b00d2017c15189150fc2249c41085bf1272169463785810c8e16242c3860b113e22dc15c83b318aa33f40d3811d00723e5a06ec07701b717d43af88da819f01dc010865d0cde1f243c982a9002a14440c8806f00da01a406d87f711aa14c47ef8fbd019e185c37083f1087222dc3b08c551af21abc06440cf804201dc154866f0fa61d2428887f7056e033a06dc06f00d211ec2048fbd0be2249a067c66f0f921e9c0c888d5102a3ef48aa85fa80ef0054288819100de))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4434f87cf0d3a1f243d387310f263e2c7a8840b008e09d4173863b061a294c41789c712be1b948858dc9047a381430c845f07690c3633987c90e3e20f4186896110422542186c7d10d3e1f1c39487cf0d3a107c0ad89c9031e117c6e442758ce61f243c981371f16102483341379c7a01b43f1807f0ce61f4c3a487c70e521f3c34e87c90e3e16f43d8830d17062f644968b05137a304432e833f20d2056c70281371c260df41e683cf044609d43ed86f909b61a5c6e4824a861b1f8c03687b1026601fc33987d30e921f1c39487c90f2616f47ff8d49048e08e411f835d08160c34109858792b60b9c4f78a1f083e27e2186c6730f8e1ca486a8949132e2b4c45f88bd1fba0df409a8693061a1c12205c40b0b0e16923d8c07f0ce61f2438f87930f6238cc7a0836104722c14588864705ce16942048ea90705142e33987c90e3e1e4c2c2850b1f151f5e8598f8a8f63418403f434b8cae0d2a1d2c66707491666059805c81df023407743a58b321f0a0a0c3a52302050420b87b086cf197c33687cf0d3a20846e484dd16790d3659e855b16690d2e1a5834d06ce07a489c8032876b0ed40c745a782b640f4709441387ba0f6c2d3407b80f612bc7874257a302095a13fc27f08251e6e19e8eb315891a3632f86710f8e2a8c486891118022f3c19f90691e82010c2c6c135043509a63cd885684371ca40ad8e1306fa086c18682750df21a3c2c684f50c95095e0a9868d0fad01de0a980770a1a09a412b442582e2364c27f850888270b1c11b425982663dda0a2c65d0cbe2ba202fc15300be10942098259028921a60dc803290b33a648388ac48f171e2c2bf463b80fe29a452c89cf0f422922210c65b10b10dce32990f50f09053e8348a6c8283053c12f824f02810db603f824320d23a64563436b816610820a7c36b06e6053c31d4141828218ec1b64867965e14c44c1486193c2090c56748598cba197c5754841a0d60e0a12bc2570a8520c603f883113b520f67a089fb00fe20c653a882114c520a66088b0714762d2c5c288218576383a28fc12322cd1066279851e80af164c20c85b480a7014c02b81d2902b1b9c0e9426184c21772404c5070b76201e27e880589fe1ffa401c423010e120624084fd0a0d200628185508fff098c12880328ff3108c85847f198ca33940c28d3c8fcf10a47be47e58a6e14a44d646339c5a18cc42a47dd97b2286c598915f15191f668578bac8f87150c32c47b389f619623c3c04b0a191c562a187aa87af0f7c07343d587aa0f5c07345d18e2a142428384170ba11c5627e85430ba21a86215850e8c9b365c28442b58f921f1c20e85e6836306c415a4633882617422f0c3d90c9917667b486948a833da4290c1430065110e3fd855b026623dc5b84399828600521cac55b178906c60d88441050619ac04080850c520e541cc83df1e4506c622186330361146611c84728933126430444d9a3021a32246c0b7045d10e628c8f3e871b160c1c643a1857644a2156c5430a11099626b913c84a718ac156405f8a1a017c27f84fd04ca094c019431d866e0ce407342ad98e211142f042898cce18ac344422f9c5a142427f816882f70d0488f416982f6074205ec0bd175d01b6144806d045e0b9c0df87c321ee05240b4831d0a1e0e84005840915ae14820b4ce1902d10a26036822f02923f8c05b81d10372387c28784fd0856049c2ea8346845f01b4117828905ce2ebc2ad81bf17490a26036822f055a2d745b1898d13fe3ffc5338b5b0a6e0a22156c06d045e0b9c0df818d055a43dc1448168855b2edc4cf8a0f17520cbc10487b30cba2e52144c6730f921e4c1a481531ebe08e485985ac845f01b41178b5d16c626345ad85370ce61f243c980b70a822d8411286c505360a22117c06d055a2f044d1822f150a2ebc29b820908722b841ec864d017910e6834865f047211cc3d942ad80da0ab426c85d907b242ec32682cb031a43dc6a48439047210241c186270406451c24686a08bb301b4156835b09b20e9c05b8289031a17642f2c6171a8a19fc75945d9a1ee352433984390472175e3e784090a970e0c34e844b8896080a144c2db0bee0894362819105960a7414485f51b02319c6b78cc9006a03ac73c4511a0e2386c11c81330425142e2048e291ab513665db8ba920a2136456d834f07b23acc28544d9867e3734834865f1c6e10163e9823902660f8e3a48212855b01b4156822f150e259453e85370ce61f243c980b70a8201fc112819104721fc2156ca7f045f0d2401041a9857618548798787221501b686e806c817b156c5d2406d8fb202f40368e1f09f643dc27d814909fe06a4288831c835313ec27f81490a2205a2089c4971a9d01b63ec806d022613ec87b818d0a9613ec665813307c5044e3ec85090266050c089866903522cb45b18a8717822ec44d282091f56156c194832f174e285405b838322f2132a0d4c1130cd21f6405e850902a2050c2838409082e132c31480330bb208cc3f3834718c228441218a8082271f64284813302262cb45b18a871762269457183410bad044e0c687d9074e08bc05e850902a2050c09986730f921e4c38f85070d76102478c85e51f1600cc19e823306c206a4089807e817b1f6405e8e1f09f61f0a05ecba9176e414405e40d98a12050c679803280db01b433487d9055a) (q (ReplayFast.packedGroup 6 0x1e5c34e87e3074e01940ac823d0866171c272862104021f2438f822304e61bf439c8e470c3e037c4f8888908520cb211ec9e500de2bba100ca4901be294a0acc42104ba0bd44458aef04be10cc4398d9080cb0e9c210866d040208f403289e11ffe2b3a032c58b084219b43e78797048a10cc2e380650ec61f2438f87c709ca187c310822304e61bf437d8e470e720d1443d897b13d60cb4204887308ca119c07b8e8303aa05640b98d04865b1394219866d0f8e38343e4871f1c52179c7178523201e404c196869a868b0b9c2c3424595d23ffc4f2423d8b161f3c3cb87c90f262924419882f149e271c21984e51fbe0b9c205823d048a171c3108a4504e61be434784f7068a1f02100c58b084219b43e787970f921e9c3c982008a4b04d47ef420184021b7226cc1371f15063e204818e86fb002c3f183a70236108433687cf0d3a2b4c35d837d13de2c446e484dd15fd0df644282748043002c3f1811b084219b43e487a70f262944568802106fa27b4586866d0f9e1a746e484dd15f90df644182758852097e12e85b918c643e42c981510a4100865858b0310da00847ef80478b0a04da010cb031f162c2a005c00b008e00845338b6120d23d042858239026645fc5ae4021823600840058047084219b412f827500da162c3e7869d0fb627340378a8484eb108433687c90e3e284c03f8fff20d2386c3958bb284bf09d45dc404784c201b2005c11b084219b43e3800b0a4a1f8c43a80470b1619b43e787970fb6215a023c525084219b43e7879710ae142c34f40258b161f243988a6906921ec42148b68801700943f1837d0016162c010811b084219b402387db0f9e1e5c06f82e71061011e2c584210cda1f3c3ed869d0f2e2a4c037883e804b1f8c1be800b0042046c1d3858b084219b43e7869d0f2e1f2439885f504be037c21984e50b8e0094023815b137d097e12f834985ce142c31d425f943601bc5ed400b86fa008408d84210cda002c127866d0f921c7c12f830da0e21cac70d425f8fa61d244b7883d04122a92127c66d0f8e1ca43e4873108920304173850b0496107c53040c18fc226ec3be8aac808f19b43e4879305ce3e2c28580470619002e3e387290f921e4c8c084d902a6098428684091f1621bc1a4800b1bfe093c12f80c086fb008408d84210cda1f8c1d3807f20d23d0413f8239026621dc19f917f0f8e1ca43e7869d137a2f6451c85f51822056c885802506f921de8bf8c0c84eb1f8454089a104ea2e5a43ac7e114e226543be8b6a8a4b108433687c71c1a25245b68b890866148c29284f109e6157c5ba8551036e2efc6f6816f1a291126547850b17ad00966868c4b1b2600942244021823600841d391750d7509d63e4871f0f8e41c413a8e1a90df26ec5eb841f168d0d2e288807e804346040a9802106963fba436c9ed1ffe2c0a42bca6914e2037c53a483f939e037c4ed483d956e314c4eb4821874e1aea395c2390e551f6e21487b18f921c7c3e38e290cc51df683482751e81036e09980da85eb162c36b86150fea0ae42e2832905ea09b46d5470584ba177236ecb0716062c1406f8ae88d3f2e1406f8b688d2f03f436e40a381d6028a349c0fb19e901de8c080768c673ccc31945cf821e173a08fc11f1b4d1a362578f2c817f02b405f429783120a5a0d0c0f9034100460ee80108c9714b48be45a78cb6171a2c6d0e30ef9037e33080de8b0f1e4c7ff85851f1627944ef84090cba179a08dc11b0fc60e9c22ac5f11b350ed66c98171074b13fc28643238e5a2d2213fc6730f8e1ca47ff8587140d092e4a887a112c1087e3e487a70f26086e2c282019f1605567ef8137881204d611c818e823738f409b86730fa61d243e7869d0f921c7c08d81550266087c09a8b07159e21f410089eb1b92314c2bd8afa8403084c05b823904b609340e88859018306e40604135826e01b408d8155043e19cc3e385bd0cbe41a410d81351172264c13a8b68826b16f409a823b067e1f4c3a487c70e521f3c34e87c90e621c343d08201049609d4173898484eb010c394833f1c721632125cf71126508064d588e717b61b94702910b18a6186410081790fb60df209ac959026a286a10dd0690cbe087c33982db0436264c09a8b68843741a411c81330ce60f8c3e9413580861f1c394833f1c721f243d3813502b6086c1be800d1ec6408c636824a843f04cc33987d30e921f2438f87930f8e16147c58fdf1ffe142c204823906ba38a4325865d21aa084c4f24155823604dc33987d30e921f2438f8e331e823f9c1b08239067a190c10f9063160e2b3c43b887b04ea27ac629832f02aa1a6a13ac87d159e19cc3e98749042605440a1846f04fe0e9210fc6730f921c7c1b086471c6608e47f38f410f4e1e4c7c58fff0812063c17389de831f454c1a3411b8fc604dc036867321e2063c0998047149e25b45468a6f0f8e1ca420f8a5f05ce3dbc84e404782661f1c70687c90f4e1e4c2c28f8b1fbe3d442058409008e1434278864b043e046c09e86c70d16018c0338523107d063e3f190f100da04dc33987d10d3e1f1c70687290f9e1a743e4879304ea29d45378a4714d2258c7c5815b031e199c22a845f0a4a169c31c855f064509d603681370ce61f243c983b504ea3f7a1dac7e30b7a293c4b68a8d01b608243464275826e1f8c33987d30e92) (ReplayFast.packedGroup 6 0x60e6b5818319f1095e6b284591ad1093e305860d0136069a120cd4d197a0b846ae422381e60842105c20b0a6a149c4d8420b937214bc5ea415b82b62c02100c15b1a1e341c31b8d00836317cc2118808829f460c2148372829b1cfc337414b87060d1c1899202826f3d3489483f30976406a067c383084e080c70582270132016c1fc87ad0e7a2efc81b4065850617c40d8400b80ca04dc576813700ca2c4457f8ad300161974294866d0f921f3c3c9869d0ab6052488e8af515be3dcc26e8409085218fc6e48b05065227bc06785ac828308e41744137826e002c0a68065001608040a08136828f076c72a414180ca19cc3e4871f0016051c0a0413fa30645fc48b813f02961e120a0c42902920b9c8bf8f73047205042ad8a4d1d322b0a0a0ca4b1d322b0209bc00b028201940058201026e019400586730f921f1c173822302ee05240a7820a844714fc2ad909b228a37420a7c7310e3e088c52789eb158a418c8af8241057604641d6813b0796053a111c7930b0e3e2c63c8a4a84172b3c2c38a46826f019400581370403447456c4137840219cc3e987490f921c7c0a4820b042604dc11c8a4f21363dbc42c420b8cba052410990f115d208e46a442018ce61f243d38793159e161426c8c7c828f10a40a491470406106c7b990cc823f08e48bf4065823e002c0a6806500fe197c33787c90e3e41c411c833f1c6a04cc8bf811f8416002c0bb8065028e088c03f82e71d0e197c33787d30e921f2439882010cbe19bc3e487310f8e1ca419f8e351d0e010c71c8fff047e208c4fc83c70ba6371c1bc869b06f6388417f82bf0f4a1c1c2c1811f1135088e0328b830446002c4608278844701940a38a071ffe01fa0a3c0650cbe002c111866f0f921f4c38f87490a22051c03f422380ca2db45be85290445092e8bf84290b2a099c00a422380ca2e3432f866d0f921c7c005911d028e2d8403f84dd1a060ca44204215842a461a0aac58502aa3ef2032c0650417050400540778a6614b45e8406580ca111c00540658016019432f81490a1e10247de841d02d50196105807700ca197c33787c70e521f3c34e87970f921cc400582e71052088c88e806d0dca0d9c06f881f145e27544fb84dd067e3a1c82483791a2e0574847420b80ca002c173824a80cb01dc005806504162a8c0a4855b15323e047b781ff2092297a105c20b00ed05761e7815d06f505ae0b58bcf0a662e52125c1490cbe19bc3e48585212a142c20485071ee613c41908a5d0ab6296a0a6c14d1ec9087e33687c90e3e0c320b5c52d00d9053e78586c680ef197c00580771b8605ac80340778016197c0a4866d0f921e4c03b8e2d0a1e10247c5909880ef052410f842922fe01dc11c814e843f0524214917f00ee3dcc11c90691f0505ae8588409085e1e4c7c587f92131002e005821f02d625f42988aec82d7087c0b5800b135e14a44db416b801614e4298821f0cbe2e64212866f0f921c7c3f183a700fe386c099817d0a1e05ac23b8d0c843f092c10f800b12ee14a44bc424b8016087c298853715cd09164b3852d12c908f63f18a68843f1f8c10f800a826f19bc3e487a7026d087e875865f0cde1f2438f87931c3604cc28782350fae108c13441378b0a3ef409b8dd28417197c33787d30e921f2438f851082b345fc48b813582a2050c3c2411b84061b8470540db88960e0a060c40902663dd2037c4dd02bd019632f80c0804b0094760839a804b0e6c010c1731b2607b43f8400b80160194010806f160a046c5858025084219b43e987490f921e4c09a80db00fd04d642d81ae81b72bfc4be8209160a09fc1f68329019e3dfa037c06f04ae002a037c0250042002c08d84210cda1f3c34e87c90e3e1f1c09a80db05ce161c52889c700de294a09ac421149e25ec5818afb1d223ebc1e2855b15e6082c61c889b0f35036e08d84210183087c336405f8b0a1362012c0210236108433687c90f262b445698acf1f5e3e2c20481af0cda1f243c98acf1fbe08e47c587a7148e063c43040218016046c010800b04ae03040ac811b0016017c17384210cda1f243d387c710ea009406d8a6f16f6110c58d40db8a16272c52b827b14e9017e21090dd00be1074336813514de036c5c041358cda1f243d3879302690566060800b0236108433687c90e3e2e0c0ac82e7140e10740d7836c82b32db4460899700be10941d3839a8183002c08d84210cda1f24398879302b20304173823d04ae0e9c127841d0b160b9c3e387290f921cc43d8824b083e29741cd855b02e23d3c5df8a5a847b088c7c58349081206ba111ca1b0f422cc2060c1590016046c21090dd00be1074060822281b7162c3d840c18cda1f243d387930182162c3d8852512da42745518f730412036a060c66d0f921e9c3c987c7018204d67ef85850269088e20e866d0f921e9c3c984490b161ec42928a8c82b3002c08d84210cda1f4c3a487c90e621c7c0ac82e7083a06bc03f827f20e208061918a3882b3002c08d84210cda1f4c3a487c90e3e437402f834a804317cc01040658be6046c010c423090216ec1508d9a8017046c210866d0f9e1a743cb800b00422b2456e8adf00da09841d3806513c601bc570406584ba0bd457040218016046c210866d0f9e1e5c010837d00ca2b2c06f8ad480cb002c010837d0b16046c210866d0f9e))) (q (q (ReplayFast.packedGroup 6 0x10b408a91008b331e14881873c892f125c5ca88cf083d165600590bd0dad150683b9156892f168c036437f86fe0e9a133c26704aa00ca0fcc1f902410b5617382d484d7089c3f1826a85a306fc24b914705a104be4758655025d0e2605b838909f6092c2ca85408b27090c1a085850356437c8af90910e65161e2e58fc28aab12bc3ea43638e9632fa01dc03b00ea398c0798d3483d7074c0f581d0855b05441b1408181020ab413e84f18a120e163278384894f0224635878688cf194c789854283d707ac1b744559d4e40fc43984a285a3164408a849705a1113632e865b17a1015e2f7858f00ae439a210c27300661ffc2168114883f15742ee83ab900a3d6a1ccc5af02690e5e537820912d90da61a78396865b0cb4885435186a20da202cc15100b21432119c35104fa37bc11985da864f160c19343858ca6195c8a6429b8aba0a6c34a437d869e3d5a1bbcded094e12a2143c669050d0dce1a783d91ead0da612685de86c710ac2cc432d8c260da2127c34f08cd01ce127860f099e01ca18dc74d01b901de03b87f285eb0b1c011421582920852153c279082e125417884a8850f0f6469d4225829215520ddd0a103ea067e20b8495094505a613582271d9d035e32981a7037624a201fc7e3007d02ee24a8032807f0a1c005803f016b125c05d88bb06fa0e1433d81bb05920cb201fc19f050e035c05b82db001617dc2d1803f02d201b429c8533132208942218979016a260a0b4c55d083a38ac7bb828902a20d1c1648542807f067c14380d7016e002c01f85971a9e06443158667092a05a436980330a86050c36d403f8b46067c410819f050e035c1d3800b083a451c24a803f0513093412d83990ba900fe6cd844f016e0b6c2268d53198e319401f8362850f0a24005828705433ccc18f4289833e0dca143c19f00160a2406b82a7050e0a841bb4287833e0e9c22a800b01ae0e9c1438239210a3f2a143c41d050e054417a4287850e194c27f84fd055f0ac433e81f4850f107430f850d0286069c15f82b10c6219f433a8d8f03ea0d5424a8287055d0a9e0058289033e035c3398fff07560a866a7915d092a112c14dc1510d410a26339800b05c20a9a0cfc1770016067c05b822502921232112c2db0d8a089414d829f053a18820cfc19f0b46447403684430a5a14cc7ff8a18833f002c2d18149223a0c6c05b82a103a2353c0cf82888637002c88e8fd9029241ec18f84210cce18ac8ae8d4f05c2107c225831b09221b9c898431f89f606fc24b8f69125223640dd81a711861a0418f4421a23a0dde2d1806d0ce61f4c3a487cf0d3a0eac7ff8377152e1e7c53543778842156c5368aa9149a2a9454591050b0613cc1bb43ab89e21f2438f87930f8e164c2ad89e7144e160c2c39056854f1f4c3a487cf0d3a1f1c1538fff075642145388aa50d0a2ada1d5c7d30e921f2439883ab0ab6292c52d872d14d50eae3e987490f921cc45368a4d0e5a2972153c4f10b26156c513838d13e50a862fa83ab0d760a841538382875702dc16d8177075518866338c771991187e2768e3a891f13ec24744c98922132425142578bea095a1a1c343011116ee0a891308367150c0d9441388260732247c56b091d104e86f850c8687042c71d42b198e2182c1678032855f0abc1588c6b0952128c23c804883eb16ec39e417987f245ba05ac65f0cde1f1c39487c90e62308c1e383791b8e0d0c8b1869b060e05e407c87090dde0b62057c2cb044a02d40578279012a17ac2c681f508260fe4248860c8b3b08942ce80b50bd5178e2798ed68b770b3c2c64593946227a450c859314450cce1aa83328b5b13ec26a86328b4f19a431582b3050617c420f459d9eae38c463745938b063b6a1b9c3731ffe43aa2c3d1510cc515fe141808722910cce2cf8332850b166c142455d89fa33ca2aacfe3102914d607d8e4e8a5f0fcc34645258be6200a285c66922b1049e04c8126833707dc0cd44f1a242274a1b6c36d0a5214dc4d7435986b2101a272cf3309f61eaa26cc6e11001126632e865b11d9120682787d888cf09f4199446589e6226a22cc3a31b3504d632981350a1905a600d815102d10e961d2816e850b0d44142444b859e1a52224c1ff088f02740e943778f8e38343e787970866169c1bb85228887110c2998a7888872a2c2968a7c887307dc07344358156407a16bc4350cb109c613882d6886b08dc2a1442f86e6432a212c62b106d0f5e1f083d6883f165c21c440b9bde3cc2144d15d1f120a221fcc6310c5e039a1d5cc8718ee33521a1c65f06863f6a1bdc37b10cd0df624b89290aaa194c33d88c286f714dc294897e86e70dcc29b852912a50dce4ab853114310db65e98531136d0d9e512855b145d0d2e05684a8869310b42dc43458a562dfa13fc27f18250b4630786090c623f02138c2d11c0e038407286310ade1a220dbc56d036d00e601c8270865b093c04c81a7093200ca191c0a10aba1ae2190c65d0cb62f5a0afc15f1c3a34e2170c6670c563cfc170917307550c4e1a183c71fb90c3626b84aa85eb02042cc42e18b2e182c6c585e283eb0eec0fa83c0857f422419d427f969a0aec51e427ba0ca12a213bcd9b1a7e060468642738b3a09dc13942798b3a09ce24a860e84c3156c5fb425f89ba15fa12bc4a31ef610d2105c25718a106360c682350415) (ReplayFast.packedGroup 6 0x11c46b587571ac900ee3598db68023004401d8ce1030e35aa01dc1770bf63144003804b01121074091817703f205c46ec8506806b06246b540119ad6060467c40079ad6001c6288035197a0404698818b020a35a42be81031abe018408580e90076359425880111ae20c1431b8697230a1db400080370eca33840eb81c71a4d004601a8cbd1ad6001c62881011a62062c0858eb9020a35a401a8cbd1ad6001c62881011a62062c2be81031abe004407486ab0dde1a1c0388d60807700ec6b180d507ee111402dc46b1add00ee6b5800718a200d465e81011a62062c0828d690afa040c6af8011021600ec35586af0dde1ddc34b8d710c1a031c11183e50c2d00d60038c511ad60344034805b1ac6033406a801101a600d469885bf1abe001c6288d6b021604146b485690f7e1a9435782db05c60b7c3a587771a9a357473a8f531ae217dc30391dd1acd016e06680d50022034c01a8d310b7e357c0038c51021602143df82db05c60b7c6a68d5d00b609ac2d98d6e814312bc6b34085800e31446b580d100d305dc0c181890bb100d60038c51006a35ac08587790d4e1acc050400781fe32f40828d6900d2358c0038d650212357c0858db70d721ddc8608d711ade11c42c34069800e18946b24007820a35a425881071a6203fc65e8d6b0216034434987710ede39fc3598c3719c201a400384370a2e33e40ca812080d303fc0508cbc80731a1c6b84011820a35a46b680110ae235aa008cd6d00d2359401c8cbd002234c4083816c8023023403381051ad212cc08580e9002202140828d690966042c07a8c510212357c18182ff1ac2357430687710ede39fc3b386b3014a359c1fa8895051e121428d8d270a7e33e41dc81c0814b03a406986071dde35347a982db014903d60828d690966042c0748157006a042c3548620810b35c40428d5f021231440868d3100ce042c0828d6901a203d40d087cd0ee21aa42b48177030a05fa0d0c0851abe0434698810918a204146b484b3021603a430e81570216034473f86a9087a15a467c8177030b06142ec40f59a6202340828d690966042c074801180223b4a042c08d00ce04146b4810b01d20c1431b86970a6a1dbc69886b3020e3e84628403980d235940338d6d021604146b481030202357c69880851ace024c01c8d71060a18dc29a403981fe31440828d691ada042c07a80391ac503d625987368073359c1fa81011a6207740818d5f00ce04146b484b3021603a401c8d5d0d4639fc21b80838a2635aa01cc0551ace040469881031abe03fc62881051ad2020c01c82f11d6a09aa01ccc5100723532041c3f50126077403381051ad212cc08580e901aa034406986a50d561abc72d808303421bbc3bb8ec3086e358427485bd0a360cac31a8cf904221a0c302817701e9021604286af0eee042c0828d690966177a042c0ff18a204146b4849f010901a66b68069020a35a4259810b0c1a1dc43b786a90d6615646af8103021a042465e8d3118a200d4310c7791ad5156608581051ad20c143108cbd1b6e358c2ac8c510c4b03541fb846d0889188607f8c511ade35c40828d69018602160648d6280d304146b48d6d096601a465e80ff020218346288d31020a35a408580e90bf60212306c10b020a35a42efc0e909c5021603087710eda1aa4008800100e901a60828d691ada12cc08580851a62041c0348c5082db314401a81051ad212cc0858e9e810b35b40ee808d020a35a4259810b01d23784085806118a20214468410b820a35a406a844f1ad6117422b8d6302da3592082c105021632f4628860d0bbe3c7a230c46108b6358c6b780c31ac9185e3438d608c1b042c628810f1a6217ee0c58d6a8bbf1a9c359810b18a2041465e8035014303a405045d9824233822e0c2430d3115e61728fe10e1d06b60d685891c1515de0e882b9206114666a485190ac510161a086731fce101480445638ac615ec2bb8c1e8ac7345c2bc87bc8a073a7438e8e8b06820d1c1c182b906520ecc7d581ab03fe3bd2130c3c704c111f62818ef1006510fe0ff8cd8878306fc17343ad870610fc2134389893e155a186c00b171e2c4c1e38b528337066c5a7830d07120b9a186cc0703360c345a74389980e066c5a7855b037e2fda186c943016e156c5fb81cf837a13ec30b917907820b1c2ec419b83362e2c0e78b0f078e1f8c1308ab8839f066c1d480b7039e19a44a18c070ab62fdc1c4917909f63da40a586290815098613081331d3a1c7438f8e8b0e8611f41d64261816e3e040e881ff0ac5073e0cd8c07016a09820cdc7e315722e2c51f830d181e240c74c87230e3e1c4434e874318320cbc6e08c5305ca0bac1cf83e7057207fc60b809d161e0f143f586690d12074c306819b039d0c3660c8a3f17160cbc21487e31572250c09a891704723a6439187110d3a0bac6e4809d0619046e2fd836b02350a765368aa9065e274a148c5c105560a4414e8d551ade22dc6ce45c198d21704633829318a1130618884c10c4a404a2ccc42d0b3116be0a88542817b2f043f18a85017a2cac2d782391d321c9c3e9866f0cba125a2d7cbc100da1f8c54280bd16560d047228bbb0cb61f1205ec06d1782237c05e85af0016176e2c889168b5f0f6485f90bb0bc206e42168599059e0b1c17340bd8fc62a145e082391d0e2b842f080bc885b)) (q (ReplayFast.packedGroup 6 0xc2435986ef0d82009c04081f7197a15f46938d69052e12846b1400980e235c401c8d61006a00240508303018b03fc6af40099ada00240338d6501d2034c6b140359ada07fc00f80fb01da03e46b48cbd1abe025401581fb034600d2050c0711ae200e46b08d6b03b603346b380930eca1ba47418751002202847798d5f1ad20e1c23a80c51ac5009e0ed801f19c200440098da301420b6c0138d5e80e300e46b081db1ad635b40668d670126007c67080110c260c4406e8d6300e232f401e80ed0026032407588911aca019c1fa84bf1e920a4437480a11abd03ae0308100819303746b18d6b1ada113c0648c5108b603aa064c071197a004c00f8ce101da03746b180391ac20c440ed8d6d019a359c04988911aca019c7568d6f0d660a940648da280e303746b18d6d00e203bc07a40718072358418881db1ad603346b38093003e33840388c5100c200dc07981018f721de2038c0dd1ac600e46b083111ad635b40748d6500ce01c407ac4a11ad101c60668d67012603ec2be8071209503a62368f3481a703346b383f3003e33840228011081e1d4c366813a818b03346b383f3003e3384022840e807300e404fc01f0a1d00e66b680d3013e31446b781fd000e131c2d58d5d054a0aac6a68d5f007208740668d67003e33842fc8de90147128465e409f81a635ac04f845b08d2359204fc0f3003e338401b8d6d03fa001c06984c70b5635746b587790d4e1acc2508cbd013e028c12080c51abd034e6b580cd1ace007c67080111ad2004c07d857d197a034c628803700f6118c3bc8d630d5e01c63bb807081a7004c65e8d6b1ad215f407d8d6d003e338407780e91aca03d46b180d30f7503d66b7847701ea03fe1558d6e81eb004c65e8d6d1ad203bc00380950aca35c46af8637017903a600380950aca35c40fe80cd1ace134407480e70b560bf418b8d5d1abe1a5c31b87750a5e1dfc6b1862307ee11b478a40ef9ad6113c22e84571ac603ae79a8d6481d303340038cd303fa16ac7fa40dd803e42ca069c7510ee21a4a066c0cd197a007c85640d1800e07b40cb8089003605ba066c01f0026127428740c99a9a0b8c6af8d6f003e338401e8011055631440758f088027004c06840c5853e35ba009c013054a35ba009cd6f01a2353400f8ce1019a04646938097022e33e40098d6901e200f40088007055631ac6af819705c63bbc6b58d310d6e15f47428df70e3603140ee8d61066a35b42b280c881a3314400f8ce11ad203c401e80111e1103366b480f1003e338401e80111ced032631b8d70802735a46b18013018f11746b540139ad2358c008801f19c236dc35a86cb01e23e7c0098314814b30dc65e40a181f20832042cf0f00e9020600881fb03e233e416c8d3080f7398c75e855480830044227846d18a203dc0204071893e0284271404b8ad203ac7354041893e01ec6b3401f8022007c6b48d6b008201c46b2808119f2031c02580a480d31454034404b80e2359402583f7003e35a46b580410ae201a67868d6c8097012c628801f1ad235ac02080711aca358c42a80850022398c35787770aaa01a2025c041000e012c0a48088818f018c22e84631ac635bc62882a50556030c0ce8d4d1abe35c469880fd096a0c1431b857d03b203bc65e849f09ce024c6b34081808235ac00f8d69000e020422e84631ac635bc6288505032a129a040cd6b003e35a402080711aca02046b68571002202960a4899c81033cd442a8df880e335ac00f8d6908ae010424b814900e101066b5801f1ad2113c6b7841d1ac621540528d6508f6031c02080811979031e28b8071032a33e2052c01108e2314473186af0eee02142aa8d671d4e172c6b884b50fa9020620e88551ac635bc2278d6b003e35a400880811aca11c46288e630d561d3c29d80858afa15c46988d6d09a23792040c41d1ac6113c6b5801f1ad200442b3875d0e9e14ec2be81c91a6101062b38041063501c628985171ada147c67c40699bda359a00fc01f1aca00ee2ae83d11add007e2ae8d6b0022007c69880691ac6215422983f1053200ec6b684eb0ade07540fe81f703f60e4c6938cf9023a145c0b086d10db21bcc3c0840d007e14f2034c429083a35ac003806d1ade052422d8c6b18a1007e6b5801100d2128420e849d085232f46b3801f033a064c6288cf908b6145c8b48568803f35ac6ed801f18a101a66b580111ac621546f381c31b2e35b46938cf90a2a1ab42a7403b9e06359422984970a2e144c67c8d6d03f644ca00fc45b00d900460088d31003e31446b581830312365c670401f803e35a40bb803b19c23ce423c8d6e8077007c6b481771bb630fa01acf770091007e00f80111a6207246708035003e004469881c919c200ec67c817d1ad50136033800718d60a946b18d4d07e201142b387590de6392c3478411047e04f201dc01f02ee01240088d3103da072404a808102e5007e01d801f0306314201dc177002234c40f68173070a193201ac03518a1007e00f8d63000e05dc6358d6e803f32f40788177000e00ec227845108be35946288d6f054a02241558d4d003e357c1718eef195e1adc6b8871b060a469a01dccbd009a3144064803b0d4d013665e8071003e01346a68d6f008201a41558d5f1dde1ad435c87510eee43046b88caf01ba3592038ccbd02ee001c0448d6f00d3) (ReplayFast.packedGroup 6 0x3f7c213864716820b142d4840908fd018658c8e331ffe19cc11c89f50fa61d240a4821280b71f8c59e8b45164a297429c8b191ffe19cc4fa87c90f9e1f4c3c9871f0d3a1d245a180559a9208e4027c0db0182084a026ca410c2a290a025c3f90a3901162f987e68087056c5ea40418ab626e201cc70118b500de19485628037108c00d401992e625d400c896d006e00e200dc5ed1e4100660208019003625ba020c041022625bc6308409007601064b4855b12d500ee7fc84fb1ee6071c494401b801619ac00d896a803325d403f85850cb6374c11c801912e61fd417986d68073091433987cf0d3a1c143f78e3d08521f9c1cc896f02be16e487c807f04c600540a184210ffe0ac4132819e806f1fbc0d840278586046a00fcaa9003e00dc3348026806f002c01f8ab108520b4454f855b1551009e013800b007e2ac421482d121dd009e53a8027078a19fc1f083d91d2240144b981ff0292074c209849f0ab622ec54f402794ea009c10489730292156c7168a9e804f29d433987d30e921f243d3885f0ab60fb454f832909f617847b480270cf600dc06b88c2806f13ec3c9807f21262ac401ace7b1f15009e53186890aa2236430983ad090601fc2ff89da803f14a4549401b8fde156c4b484fb1ed2006c05b870512ea45e405a800b0c5217843d9814b045616842378e2c803725d42ad89690fde0c7c00d896d003219744b3401b8ab6424c4b440198cde1f243d3807f0b0a002c4a880190c020ae415d90bb12c100664b1807f001619bc3e487a70f9e1a743e9874912a2006438687ed0fd212ec2fc8973220a3d746298dc90d0a18640788146803316141d085fd217a2582009c6530b621432008c0b70aee0d1a004c65b029a1712003c0070026037402d8d62800f004c00384450802002400f850c800f00246b1800718a2004c0668d67002213142688d691ada117c731807b092e1a942b083628013001c628801307ee11a42228d69095a13446b68d6b08c615c400d40079ade35ac009809f08da0fdc0048d31000e013c044819719f201a400f8ce1022e03346b380191ad212bc049801101860a941558d711a9a357c18280fd0c6e1d6c38b81e703ca35746b68d6109a2172200cc03b00270024698801f004e004c00c81971dd900666b28c510082007c6708037003203346b38d65002201e2009c013001234c4013844f01a2082a009cd69002603dc07e80c518a1004e0048d31004e004400f8ce1019a359c00c8d65112a1d843578b9318a2065c0098cbd038a349c08c8d69012601346b7401b803e3384008803701ee021200cc03918a2009c6b2801f1ad6116c2898d6d00c2006c8b38175003237640214019803200246988d65008a012c65e8d6900aa00d46b140619aca35ac2898d6d007231446b28d6b08b60024698802703da01847cd8027025a007c6708037001234c40668d671aca0fd40338093002237640228cbd012a07140258d271ad2046407b803500ea358c35283fb0d1608640194061803e1422025c3df0b1101160048d31019a359c6b283f5096e004400380130ad2131c6f386a50b9214fc343874b1fea122a021cd651ad600e4628845b003e338401b80110086012c65e4043803e00246988d651ad6144c6b6803918a2116c6708037019a00440e28d270aae04646f38d6901ee1b2201cc0091a62009c0f6801f032e13c40b940279aca33e43d78d65019a359c67c80390da21d9c2e680271ade0a946a680430a8a349a021c067019a359c049801f19c2045c1fa80430d1e007c67080431c961acc0048d310022071409c8cbd0476029a01cc0cd1ace359467c83f5096e009c00f8ce1022e019c049801102c63164244916506ea35b46938d611ade0a946a680430072121c3b48691043a3e246ae4039800e025c2b280cd1f123fd2013ccf91aca03346b3801f19c200446288037007201140138894808b31446b2804188b635aa01cccf90f5e359201ac0091a6207c40668d67096e004473180f70d4a1abc79e874b0eee477465f8cff0c2a14fc8878d70804f1d743b08df30d5e02e483e4009804e01046b180091ad215d401a806100ce31446b28d6f0556030c6af8d710c6e247201ac009004e35a42ba80fb019a359c25c81dd0126004472a80411ac600e40388035010235c418280451abd00d60138d691aca00d422b8d6a806b03346b383f51cfe009c6b4803500d502061fb90c280e3009c0048d690aea03ec0ee80110dda083a022c2fd004e004c65e800706163574177833a8083009c0048d690aea03346b384b903ba004406380fb09c636843b940398012009c6b4857501f603346b384b9003e338422780391ac601141f98880807300e46b28027002632f40048d690aea010201cc44f019a359c1fa8009004e35a42ba80fb0972138c3b880351cfe01aa01ac0830011009e04f8d6b001207740088573004e083c07680a2804f1bac35984a1003e02946704009819a359c6b68009096e12bc6b28d6901ba22446b140099ada002401380ef1ad1009e0388d711ad600242308c51006a113c01c8d6103b635b40ff80cd1ace024c00f800701ba358c6ed81a303f63cd43608d651aba0c2403386c31ade1c6c15282ab1a9a1af46af400980e235c401c8d6103b635ac6b680cd1ace024c00f8ce1000e0024628803701e61de407586a70d56)))) (q (q (q (ReplayFast.packedGroup 6 0x2d404582cb04f2167405a80a504720d941af8133067a3d5c1e281e107d1040e3f1810a816b02d407b81031ea21ea43e581068207251c48d80f7016a1f8c03f8fff104603dc05a8519014900de01b8382816b040c05a87e102121f243d3870d01ee02940468091022e3d7436b87051045045e0498091128e162c3004103816a1f8407b8091125a1b5c49940b582121f243d387830e6203dc00586690fc6023c0498091016a040c496810b069e0f647b186130c0204c43448645022e23f2081c103023203dc005834f1f22022c17380eb08cd046607b800b0126024408c8f91219239142f7826304a2410c6c184d31a55046608c85ef0459046607b800b06a6022c049809102320e0472285ef0ffe34cc1ff8d828233024408c410381ee002c33487e301220f641ef81031f22480c1bf81198bde3602081c58f0116201c48b40b582121f243d387310e1a1f8c07b800b0116034409183d9021602d408c8f91027e13fc27e823904ce04e40818824827303dc0528093011a02447ae880f1046417c804413182121f243d380f7001619a4049809109f61ecc7c885810c0224b2091c0f7001641dc08cc0f701a204243e487310fc6002c0478091067a0d3c085813f047240241d98834822f157c2a4410d90f641c4429410b913a214a081c093011a024430082e90b1608e472287e082032044386808d0122050207fc08d01220ba205ac07f1aee228a052c103118a029440980f7011a02447ff88b9016a1f2438682e9047239143f086d70bb622fa052c0b50f921e9c39880a5118a03dc04587e301fe0d3c1b990bb117e16541638f510fc222e42338f90816b03dc337865d115d0296081886b01ee002c04680910216204c08088b90b2202d438780a505d1042e08587051171042e01f80f6821303dc083c0d10ce504060468091227d03fe41c8d77112503de491810101ee223c07f85e1115103fe46487e310c6041c415808f012235dc07f82310e6204cc11c87430425041e49181011192023404887e310c6041c4548d770e6a1c447ae894e820f0b6c1e040f781ee248c045810710560424454855b121202dc0e7410984c22322083c8c90122041c4548741065e253a083c2db12460b9c2ad81bf1211041647582cb06ae0efc1ee804a82071f8c41c41018ab6242207fc9011aed03de3f1886281eb3ffc07a87e301ee19cc3e487cf0fa61e4c34e874901fe1a1400f40ff81ea156c3f182db107629ac27d831f01fb00d403f40bb894612ac05980ba81ef034c07ac7e31ffe019a06bc0d700cd03ce05b827b040503c66f7869481df3abc17d40ed806617ac8a540bb813602ea075c2f505cd03a620482d281bb149c12f40d181a603447168cfb10aa04cc0a48067081208d41b684231e8e09a2068c0dd031a0524287840901a61f8c0338481085203440368f8b1a923ffc2968799047228641f18b6681bb034c88e80dd0a62157420e8f77035e189c099800705ce28640308fff068209a471a8feb089903764d4865d0cde1f242ae841d1eee1c7c0d786270266006417380d79d3a0182069c55b0a6614a424b911d0ef6137a068c4291035033627d83891ee5032674c8060818f16dc00540c59fbe01fa061c1b904f2069c2c6867d0c15030618787430f6a1a1205cc7e3074d02d632f8414814f25fc05a89850fc600644c585dd0472018416e87c90e3e029c1b240b5931601841bd803f12fe0b743e487930cba156c4c08855081242544c485a720ae261a053c1331ec9029611c891681473dbc1e04005800a094a02bcfeb00ad02861d1857e813f167c127408983be4092042d1830495020e8c1841e8103007c55f40058c5a001203dc099089501e67f484d880eb19940ae40718a860d940998f6680cf2aac0388aa300ea2a94003885100ce161403f862b0da60a6a033caa900e22a8c0038067088619cc63e87c90f9e08e43c9869d0b4a102406d4067955201c45518007083a2a2c32e866f00ce374a03acaa9000e214403a8275154501d603a87890f9e41d45554075a0ae10247bf8239000e2aac83a854b0f9d01c6382800680cf1f3c11c854a800f2aac003806714da274c5528aa320ea1f4c3a487cf0d3a3184204865b1096213c55491050876442c6e48c530c36135c0ed904b01f61ddc72a90a109c605dc227834304ad019e0038aa50cb6274c0338591122e08e45368aa900d719bc3e487cf0e1a1a74034cdc10262442a033c007154a274c03f82e700c20aec36b8aa8800f38f4551803f0b4e001a032c73b1bda353a003c2e71c7a2a8c03f8aa913a60a74536806105761c4c11c8007074643ac3398d170f92135c3c9870d1f163d74204809d0955001e14183750b7a2144427800700ca29f42218d170f22136c27083cb07921bda030cb4516861f8c52e805b00c21074597865d0cde1f243e7871f0d3a0d9411c82bd167a3ffc06d89f480c304cc7bb805b968a018402d87e314ba019c561865f043d019e02d8e3d167e2d0c5978b4500c2196c33687d30e921f1c70687cf0f2e1f2438f870d06ea1f8c52e805b164a10cc06f8b410b22245c58c823904ba0d7c1b289f50c920cbc62985230d620baa030cb4500c22c9202dcb25168a016c030c52d165d016e3f18b3d14ba2d1402d898300c204cc58c8fff0ce627d43e487d31f021e4c3a481ff04260fb411c83292012) (ReplayFast.packedGroup 6 0x2fc2006c00d0e0a0034043806d011a00dc5b88bc501762f8c47f82dd0f921f4c38f87490a22024457940bb97c62cd45e280af8a5209643fd403780da00fc05780bb011a352411c803706e6034433987cf0d3a107406d4037806e2c5a048d0bb069e42fc16382c3012102ee04681e300c219bc1b990bb0f9235245f382b90f4e091c09b8fbc815f00fc04680af03c619bc3e487c7071a2f942d38be70b0a453a057c08d00da034c12c8fe6810f2e9c006808d010e2de405d8239015e2cec12c850281ef00443978212817703dc74c80bb05962cea07bc84d17e617dc5bc82db0e461c743c487291d163dfc0cd85f10566064457c8bcd167619941c84087974e021c00640bb9d3241c459d90bb15f102461f581b90235021e05b917a801b02440438ba7001a02962db82e6811f05946e0400d945a2de4048808d17e6090c0068af9067e41cc1c5872303361c446e082b922ba0b9a006ca2d04860cbc85d82b91b822fac38787110f1e1d1c7bf91090336081c006408781220234043808f014a19a41e1834f07b242fc07b82bd03de04a487e40a59ffe002c2fb80c716e22bcc050c0010cbe0cbc7ff88f907523a1c34d8c230cde100c681823b06220f3c09987c90fa612d4386874918a607fc07d86c30e160b042238f5c811f2d6419785631739021e0468a0b010e289415e826304a208e4052866f0f921c7c1b281331032023a043ca030122028401f800107b20d3c3348a0b014a19bc3e7869d06560cc40468d49048e08e45118101144e318420482e7013e0ef40dc80bb0c36040c1f28205041225044aa80870746317a081c6130d12157c31b80d30f1502ee31c84d7017504062f882b305cd029632e8a168143158c5114091811a024405280a1145a2fcc59d8b7904860d04197839f0af236ec57c80ff97f6169c0cd40a5811a024405080a501ef3ffc5b8832f16e2158c5f140a5944a27cc05280b5807e0e342d38a26814b28a42c280d1142e19cc32e82b481430af411c80a1145a2cec5bc832f0af216dc5fd40a18472029405089f2814b029458b832f0ac60182052c23901433a6439387d30b6e041a048c08d174e01b45058b5916460cbc04882390af22e8c049c06b0ac6078a048c08500d9023e2118014811b1f8c5508a7b14d6023419789d107de2a6401f808f0fc60fbc54c8091153641d42eb8c608123023c3f183ef153217c405084410566006403f80670a6e19cc3e487931f161024313408f8fc60fbc54c8239210a2a6c2f8803f056601fc0688dd0811b1f8c550808d0cba2a22046c0010fc62a8433787d30e92340c20184b514d621141f683e701f6076c188857b1bc1022e26e82090f790216216814f122d01062638438805b2664006c00d008226ca006c00d21262702006c7e300321794053848f09f6202c7b481b7001a22ec46c8ccf177e124c4e185930066257405b831d01dd00362f280a709f638b40a1855d0fc600640998e9d0e3e1d0c391869d1372202c33b89c509961a14281895c800704cc008400181ee00043e480030cde196c3f085a70169000e00087c901ee409c00087c901ee19bc32e887080031f8c0018239005a000405780b48003000439880f70cde19744218d771131000e0068085016a00b438f8b570005021601683730169003600080f7001a19ba016c7e3010a000438680f7005a022c337865d102d022e052808d01223d7442e8243126500b6386802c810b1c3405a8591122e08e43f1802d81fe000438f80f7101e003e7fe835e801b1cc438f808f0122190c1d9835f1069000e07b803f021900063f1800100061c34052808d012200b2000c001000602d43f1806704de211a000c7e3010a000c39880b5014a022c0478091106a174c1d98833067a19a400081030b22245c789865904aa150a000c08f01221cc405283b10ba60ecc3218647000620cc07b80b51ba61e4c2d2884305b61f3c3cb800f001a00042d382490fc21bc437a8e5d0eaa33442e38433081d0216001870d014a023404887e3005b203c7ae885c80071cc438680b5011a02441ad8d77000600b44088d57021616440808916805b000c1ad8731016a00b411c80850bb6042a042c0f7007e02d41a8808b053500b639880f706b61c7c1b2835f0266191c32180851ba6042a001c10906b602d40468091000600b4215842902d209ac24f8cc305463302016c71f000608e400ecc3f06c9002624884c90c11000e0458003003a0a6a001c55d0116029408487311aee1e0c3868793016a17dc0478093011a024408c86470c920cfc00482cf0a8600b48bf8015081204ac08a800306ba16a465c8cb1103e23f430383b91eba152465d84c1196d045604580b500120b3c00a808f0126045c24f8cdb06ba3492016c08b016a0024167852080130cfc32380b5011600b4098811503e604940d38033122e00240914131816a022c0478093012234a43078125034d045605a808b093e045409180090a41048e09880f6805b0cfc32380f7011645fc0168123093e00540048131807e21ea091c093012235441ae8ce2805b02340488cb506ba000a004c0f7016a022c01683330b3e0a14158826d0fc2184c004411982121c7c38680b501160d84099917f0232150c04f80a501ee0234048803f103e3d7449941198e3e389c1b04117811602d41678868821302943e987490e3e)) (q (ReplayFast.packedGroup 6 0x82007c55b001b00bc382800d005e008c007800b00ee1f243d387930fc601fc035805f153100360178023001e002c03b87c90f4e1e4c0068b7116ea2d9432e8154801b008c023802f001e002c03b87d30e921f3c34e87c90e3e1e4c01e8023008e003c01780d1001a002c03b87cf0f2e01545e280df17da101401b8b3480ab008c017800f001601dc3e987490f9e1a743e4871f0f26015201bc3d9006d011e011800f005e0344006800b00ee1f243d38bf917e22f2c32580471ba100f602a8bee806f0a0c335834f0a81000e74c8e9d0472000a017c00f005e00dc01e80571452008c00580770f921e4c5128f8b0812161438f87c71c520b9c4f9889b0cba046a02bc023001601dc3e987490f9e1a747ff8b710d0a2f8a01ec037005e003c011800b00ee1f2438f8127001a021401e826300ae0cbc45a807080af0214131881900e100f6011800b00ee1f2438f8e99011a1f3c34e863f0fea0294270803d00ae289a01ec71f0e1a0bac1b2803d06450236011800b00ee1f4c3a487c90e1a2dd45148b371fae37041a78f84806f00dc11c808500461f8c08c406b818a2a6201bc037005e008c007800b00ee1f2438687e314d601fc4e882b714b500de0178023001e002c03b87d30e921f24386834f0fc629ac04989d0805f00bc3f18a9e805f003c011800b00ee1f2438f835b006e0b9c59c86030109003e01187e3005e003c01b87e3001e2a7c5bb802300d601dc1b987c916721c7c065406b801e00bc5f8803f0045003e0078023005e1f8c006806b02321f8c011806708e60292035c02300d63ffc0468a0300962c5c01f838d0b4e2dca046c02300d63ffc007808d1032026c01f805d869e027c33490bf07d606e40d9842b00ba16ea04dc023016a27ca046c109007d01ae0078023005e1f8c5b88a99001a01ac59a8087144a0cbc0528be280d71f8c54c8b710bee008c1d4804b144a02840468af2801f08e4011802f00d6003c6a48b70801f008c0178e871a922bcc03b800f0f921c3c3a2871f1d320d7c59a833d06e62894049cdc11f0a3f5a035c239004600bc3f18a9914d621248428a9b0b2e01ac03b87cf0126093412d82a70e29024e34e8a99065a2742035c023007e2bcc7438a98805f1f8c011870500d629ac5018085047200bc7438acc80d70214011806b01262bdc03b87c90e3e1f8c54f8591013645dc094409380d6008c2c8809b22ee1c140958085047209442a1809313ce01dc33487c91c221962049c023065e024a095c7050fc6292c4e880770f921f3c386869d024e01a2035c0230e0a1f8c32f8085047204ac0358e8713a104ae011808504723a1c54f4129847201c61288070824f08e40424125869e0f541dd83bd059a06d4073412384e6041a07fc4eb22e1008e485800d01fe2ff45f584dd004628b405b81230f6a18fc1948383084e03bc12d80d9824e0362091c0ff004628b43828bf30f261e9c025821b17f5008e00680ff17fa2fac26e8b790fc62a84485832f02462fcc214813521a644443de85b90f6a0f140ff82390e1a1c7c6a38022824713e431f40ff97fa1f8c5508b3b0682048c5f98125145a2de41308af9010e08e46dd8ff101fd021e0438502824b048c5f98beb0fc62a840608b7882472fac59d87e3154200344858705085204d451685b916f208e486983191d31047e0d4819a82372f1407a8a16811b003403b87d30e921f3c34e83751b92442c6298fd721a612d4270831103b60f4c47a808c8233274407a8a98822f302c2958be0822b2ffc07a8a30821b02ec31340b1815602c41be834f07aa23ac36a81b9034d042e0018e9c821301dc3e487d30e921f3c34e871f0f26013a011c1d3039a40ec04e81b91eba0bac15c823900461662083c3ab122d01b6041806c804305dc010409b84c60d2204cc0990136183a082c3f90c0e0d2a04ac3550e3101f6005804b859601f417c86c50672096c025812f01360412025c2cb00fa0be412d86c50672025c025407d812a02ac0588105009706e40da804a80bb07140e1805d00fa3b32047c33f011d040e5788a21222a2f72080cc0500c20c9c03340fb969a090c53240f7899e034a06dc0e302f1034e3f1835909350326064806681973a6474e8239010f04cc07b40778cde19cc043865b0cba032c1908bd100ee14943f240cb810e19cc337865d01962f3c134816b0b5a0e52065c67301a218ac21286110bba006c11385d10469021e043866f0cba19cc06887e30cb6169c54740878ce603442d38fff0ce60344337865b0cba190c3208499143a0d4404383610e461e242d284090a1e16bc28340878266143c0438508817b28041b98b14811b1bfc04640af903a03d4489402f8472003c38782db015e0ae4174809d044e19a42c8917704c600bc3ff86290dbe1964138812d07b243f2017c669005e02ee20383fd095100be0179177069e1082057cf1105b619a42c8917704a2098c05785b505460a341438547084102be3d683530f85003e39087cb001d029629990b68003000472a40918002032a00bc001002d023600086c2810f10ac2a1400d801a2ff4043808d00da1f8c54f8b39179602bc5f4408d810e1f8c54f8b39017a0d047f58bf50cb638d433781330f921c7c08f8e98810f021c04683ef01790236043806d17e22414048803e810f1f8c01b80a5017900de54f8a2b1ffe) (ReplayFast.packedGroup 6 0x10a003c051007e352411c8007008a0f0c023c347058e0a6a017c417005d0116028803f00ee1f243d38793000e352411c8047000e00fc03b87c90f261c7c39887cf0d3a1f4c3a48051008a35240018054804f06d40dc80b7084e03bc013405584722d440278b1c80a300fc02280770f921e4c3f180c504721e9c03f8007008f16140c78f8a808b001c01f8351007b437414d400781ea001a01ac65d08c9001e003803d00c2156c00682a1000e018401f80770ab6003427d87c90f2600d44fc403d807e19a403b87c90f261f8c01e8045001a13ec150800b00da14cc02381331fce03f2023c4fb1e663dcc83d81e9081218a402385a4808b156c01ec03f00ee1f2438f87930f8e1f8c003806701920e3451885a7146600f42c284090bce197450c40078b4600fc1738045015e1f8c0038d4904720172022c55b0bc2003201ec2431f1628ca01dc7d30e921f2438682e7145e2dec601854d18a611247ae4033a14e015401d8b4d170e30143f18ab30a7e015c02883c7161219a460a86890c2600cc51e805f007a0cbc6098ccf18a606ac022915e8067015c01d8b4d170e01441e38b090cd22efc3f18ab3126e13ec45d80871ed2124c6f7803280af015c2af803b169a2e1c6028bdd0fc62acc49b80b7010e19dc60a82391d321c9427d800b0a0e3da48bc878d1bde01b42ea80dd08fa050c21f405780aa00ec5a68b87180a14fc49b8a3d00be304c13f805680bf24dc18f4057982a00f419784fb0a0e3da43a09109082e2c244e0811f0c5241da02ac3c50cfe014601d8b4d0fc62acc66781ab211a462a01dcd450cfe00ec49b8051037a3acc15480eb077e195c1ab8c49114206dc2b580e7015610d47b6900d0405014601d82e6808f16043d940458e6a1a742bd863c808703340e5403d801a00f43f18ab2807b1d0c38f8b4d211a3a7201dd0a5006f06fc00640318cd242ec16383c3069e02dc01d80bb005f10ac34a40258ab62f3a00acbbf00f1004e01287c90e621c7c3c9800b0fc629a45b78015131e22c4000801316d20c3c5008215000603cc05e84091f162db2009c14920f604fc0098106804b002c5b7807700010056012801516d1009601280770f921c7c45887e314d2056411c8365085204cc09a80298836041a012c03f16d2031c0004015847a2dbc0bb88b101ea00fc50080770f921c7c0128b6d002a17a474c8133162a0b2c05881eb05ed00565b780770f920dcc00a8b14804b2dbc01f80770f921e9c3c980f50436280200ac7e314d208e4398871f021500462ad806680171074287800b007a00a4018841d00220b2414483468023004420e90b10016187c01e802902a2050c0d38153076a00543bd800d057e00bc022802d01720b8401b819b1a1234040128117085e0cbc1a2402f802a054c20e90b102661dec0068011007e011413481450ce200bc3e44037806e00b2005c0110ef6005401e8031083a42c400585070c9e010c02381c9005a0ed425180b902ce11e413b404781a637ac07b80e501c612f2021c0310ef6107482e403d883a446c14d40378ab6010a017c55b0e3e035a00ac77b005e107430f911b0a1a41ec32984ff006e005401e80b7055e0b9a01ed11b03a641740fa82cf00e500de20e861f216202cc89881d1036a085a017c41d22361dec14d8151083a446c018802f20ba0b3c0618094805f02dc0e3809505cd00960818a94802310748588025083a00f403b87c90e621c7c01b911b0fc6019c01d80d70192018409982391ee6143483d80110c9e194c32b905d0166005413e823705aa390c070802f073900ee1a782e7016e19a42f0810c804b011c27584ed083a446c09287e3083a00ec006803d00ee1f2438f8c3f0049011e3f1841d2236080c25184910c3e04941b58199092a011c2d3809d0b6e00f403b87c90e3e1c343e3805100ce113406b80c9022a018471481330472226c28680150b02160c327827d145e2dec16b82b91eba300a028c41d1c02003a023c65700a218a201ec03d083a00ec006911b01fe187c09285b71eee0a6c09983510b4e066c3f1855b020228d201ec41d0ef61574313877b001a1f8c01e80830ab6429c6048a3500ce05ec030403d883a419c17340378ab61dec006402f82420e92012c55b01ad00662149183026a041c0cf8c7104f21afc0824001810600fc0008b6900022b3c32f806d16f614cc33887cf0ec6002c00c89930292156c0068f730812044c5c0838f170900660bb80b9004900063f18001149e01b457d801913d62c1c011c5332171006657d853300fa10145624001801617dc036865f000200641e3816b0ce2383c18990490f921f1c3e982b900c6076439887290e920ebc1bc83e7023a0c04110830701f24574383870906e239bc3718089004605dc0b0809108621062011c0b90d750066000865f0fc605ac33887c90e3e008c09981430292386c0b880b9151a0e6c00c40238cbe19c43e987490f921c7c01189f70a22297a011c07d01460d9a010c55b063e0032000c7e3004205dc005806d0cbe05ac33887cf0d3a1f1c39487d30e920b6c000855b05420032000cbcf00ce2434601833f1fae37246298075079a136c27080008043197c3f190530ce21f243e987310e92008400c89b51e8241a4099872d014e028c00740218cbe414c33887d30e9202e4010839b179e44ac5ed40219d82))) (q (q (ReplayFast.packedGroup 6 0x3f7c008c7990f261d2439387b51d3203240248685003900263f180390fc60022006c2430069002600483a90069000e013800305ce1f8c006915d0cce353c3158011003637b4805401180060b9c01b80110006000415c82e7006e0064121855b004a010c04780228033000c1738075006d003600182e7006e01d400182e7001a009c01580010b6e0062015c06f00060b9c01b855b222a008a006c7e300ce003433f855b0065003600182e70fc64374033800d012a0ef432b805919e61cf2006c55b0019009e00190bb18920f0c17382cf217e06e4334834f036600341f583d9004e00ac80e806d037500ae31783f901520892013d0bf00060b9c85d82cf078606e4334834f03660f642858369052a0a2c1564003800602dc33c8027012e06e41dc83b70079009e05b81d11dea000c1ee83db004e4374023814301ce08a405f40279dea02dc0e881491b49000e015800305da438c023400380560e0c00182c321c6012c2fb802f004e06b40f880d50d9d009e01380ce805f0e0c16390e300a60362013c2c70586438c0878041004e00bc0794041877a1944344875f00161afa001c2c70586438c00683bd1dea0a041ab80bf035a000a015c427077619441df81b521c60cdc18e833900821a24267802b1c15010602084cd1c15012e0258006807b0d1c05d85d4800700f4001805f01d901e62ad804480db131c367406b886601b2006c1bd0019017e280800c804f025c0134041812e010201ac03505b6019c02f8020806b00ec040800700f2185403782db00d600e4033855b00160034036807b006a434a03cc2db00d6020401c80670076156c006910b00f200d63da8f05006901e60038039010200ec27d81a900f201ba03dc4fb00f3135402f829a80ef38b400640758ab600c2039c55b0812215400640339a8a0032000c001006501c600080fa809b0004026406f8002066a035c0011f45018e000880c80bf0004432405d8002209a02dc0011195015e0008b3280ab00045ea405180022a52024c001163d010e0008b7e807f00045c8403b800229da01cc00114c900d60008a548063000451a402d800220b2012c0011815008e0008b00803f00044fe401d80022d5200ac0011155003e0008a20801300044ee400780022e3c00787e300fe306c00a8a41000e0024589830d20b200ca00ac001171e003c5a987e300fe001c1308b12801f000484581bd05ce3bd400085e118362f7c0de80a300022c4c7298ccf029215b433d802d0b9e02e41b78200800f001c004c0011812156c0068c1b09f6002c3828f6700da29040a4832f011600b2003c00116a61f8c03f8669006630242ad800d09f6306c0608a410296141c11c80e88007154c0064001803a020c005806d000e000c16d82e7003e000458d80231695000601c80150006020c003800b000201dc00f855b001a002421584171e6618a43d9858109f601b4299800f0abe1f1c70687c90f4e1cc43f182bb0c02120c2ab847d035613547aa83b3155a19247178a8c803f002c00080770f92020c0038003003a0b6c173871f0fc600ec06b40038106001c00e800b00021f8c0018b7b00ce206c51784050062016a001c0830016000403b87c90e621c7c3f18007004a007c53780031409007e0418007004a002c000806d0a661f8c00f89d51fce04cc007855f00ee1f4c3a487d10f1a1f243988a3b0ab6097c2b1800d07ca00fa00fc00b00da14cc00a800f0abe020c0038009082e10ac00080770fa21e343e7869d0fc6101486e8a8d0c52007c33f806f01ba2ab483b8396804b007404180070086437400a800f0abe007400484170856020c005800100ee1f443c687cf0d3a01b4003802516622d2c03780dd168e07fc02884e508de3e02012c00b0062000200ac083000e007400484170856002c03687e3170601fc600892f0a66005451c840516921a541268046802b002c0368083000e00746008b8300463042007c00f004a0032007c00f00720074004842b0106002c00080770f921cc43f1800709f635146678015035637bc0a587dc804b003c04180070049003e0418007003a002420b842b0016000403b87c90e621c7c036852d001e00d4272800d0092156c02880031fce00ee099803a806b003c004842b0b02166c00a803500a3020c003801d001600041a6803105cd01263f18010806b00340058083000e000403b87c70fc600d484e403d977e0032007c007010600f45ff800f00160004004842b082e001c041892b0c52007460687e3155a00e403b87c90e6213ec6a28ccf08162d1c0d5814b22be28da01ec00b001221cc036852d010610cc2fa8db08073002c3348000803b002c0008669003a002c0008657001210ac329809909fe06cc13e85050016020c003816b09f613fc00085a70bea11643fb850b007100760058001046600f2004c01d00160004283811100a21294850854304fa40ac25284a30016000428390a10a8609f427e84fb0cae194c327800905ce37ac0d240099c7612ac25280830016000403680090b4e0f5c12b8ed90091014600e911b0016044428386530002014405980ad0a8609f481584ef01ca036c16a40518a0e13f427d84a920ba130c00580010d7e405480185bb00f642ea022c4fb0019007611c800b000201dc3e4871f0fc62154006801d0021010e17389f6807f1f7c1f481ab03fe) (ReplayFast.packedGroup 4 0xc0008005002a007c01c84290bba007409a823900121c8c1b281330051002619780010e221a741758dc9013a135c86340058ab6000400485dd04723a6439187110d3a00c40128001065e01a4172800680030004005800500de003c008801700d6003200bc003000a002c2fa800f08aa02dc1178db102920632008c00b000a003c037800300ae01ac3308001003a1f8c01c80490b06004411c80170b861e743d187950f261c7c3a487b7009d005e00e86130c2a001c369801505350046002806f0006003c00087e300720c94099848c801f0004002806f0fc6000c004800f003e01c400887fc801f000c004800500de1f8c000800f00c61a62007c00300120d04002806f0002003c330800b00d6160c2e0805d1b7608fc1238019000e013476b85c309e613dc27a879d0f2a005c3c987a70f6e1dac704905680330004001800500de00242e0802d004200c2007c0570b82003a006c7e300a2004c043823905a601cc02a40058cce002c00680b706ee006400380050b2e18ac032870305260e0a00cc7e3000600042fb801b0ab6019c00c80608037002c7ec8003008a141c7b4814b082e03c200cc5f706823fc411c8087029601e4021400d800600041708009000e003400f80310ab6011428384091f161e643938e9d026601da006c7e3001a)) (q (ReplayFast.packedGroup 1 0x2c01f800300920d0400480071c7a01bc330806b0c2a162c2f1800c8013001402d8001085204d40044005800a003600080451eb500260018122800b) (ReplayFast.packedGroup 0 0x61c1400040038fc6000400280130076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27924 : (runProg 6 (evenMask 217) (s27924,get4 s27924 0) p27924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h78 h84 h102 h106 h107 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s27924 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,(R (R Z5238 u96 96) u107 107),Z764,Z764⟩,⟨(R u65 Z1700 65),(R Z5839 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u84 Z183 84),Z4351,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z950 84),Z5358,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1870 u108 108),(R Z6874 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z362 71),Z4631,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5492 u112 112) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z7238 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3506⟩,⟨⟨Z553,Z4818,Z553,Z553⟩,⟨Z1369,(R Z5638 u96 96),Z1369,Z1369⟩,⟨Z2507,(R (R Z7650 u28 28) u52 52),Z2507,Z2507⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4234,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z5283 u107 107) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1751 102),(R Z6727 u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2838⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4403,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1010 84),(R Z5395 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1963 102),Z6894,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3339⟩,⟨⟨(R u1 Z405 1),(R (R Z4666 u112 112) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),(R Z5523 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R Z7288 u52 52) u108 108),Z2212,Z2212⟩,Z3566⟩,⟨⟨(R Z594 u108 108),Z4844,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1423,Z5682,Z1423,Z1423⟩,⟨Z2556,(R Z7787 u108 108),Z2556,Z2556⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4278 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z881,(R Z5308 u124 124),Z881,Z881⟩,⟨Z1794,(R Z6775 u108 108),Z1794,Z1794⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z309 7),(R Z4456 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1049,Z5423,Z1049,Z1049⟩,⟨(R u7 Z1997 7),(R Z6972 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3386⟩,⟨⟨(R u78 Z472 78),(R Z4703 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),(R Z5568 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2300 46),(R Z7464 u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3614⟩,⟨⟨Z651,(R Z4892 u124 124),Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5705 u120 120) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2632,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),Z5335,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1833,(R Z6841 u28 28),Z1833,Z1833⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z330 71),(R Z4506 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,(R Z5451 u120 120),Z1082,Z1082⟩,⟨Z2049,(R Z7097 u28 28),Z2049,Z2049⟩,Z3445⟩,⟨⟨Z515,Z4785,Z515,Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5594 u96 96),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z7588 u28 28),Z2402,Z2402⟩,Z3651⟩,⟨⟨(R u7 Z719 7),(R Z5209 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1598 127),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2660,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4042 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,(R Z5249 u107 107),Z777,Z777⟩,⟨Z1712,(R (R Z5848 u112 112) u124 124),Z1712,Z1712⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z189,(R Z4359 u120 120),Z189,Z189⟩,⟨(R u84 Z997 84),(R Z5382 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1895 u38 38),(R Z6880 u108 108),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z366 71),(R Z4643 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5497 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z7253 u28 28) u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3522⟩,⟨⟨Z561,Z4822,Z561,Z561⟩,⟨Z1375,(R Z5643 u96 96),Z1375,Z1375⟩,⟨(R u57 Z2516 57),(R Z7714 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4246 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5288,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6743,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u78 Z284 78),(R Z4415 u124 124),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u84 Z1014 84),(R (R Z5400 u112 112) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6898,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3353⟩,⟨⟨(R u65 Z424 65),Z4675,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5527,Z1182,Z1182⟩,⟨Z2248,Z7337,Z2248,Z2248⟩,Z3572⟩,⟨⟨(R Z598 u108 108),(R (R Z4869 u107 107) u112 112),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1447,(R Z5687 u112 112),Z1447,Z1447⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7823 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4284,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R Z5318 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1815 u107 107),Z6790,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4463 u96 96) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1056,(R Z5431 u96 96),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R (R Z6999 u28 28) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3413⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4714 u124 124),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u121 Z1268 121),Z5573,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2321 u61 61),(R Z7483 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3619⟩,⟨⟨(R u78 Z689 78),Z5194,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1555,(R Z5792 u107 107),Z1555,Z1555⟩,Z2642,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4318 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R (R Z5343 u96 96) u107 107),Z910,Z910⟩,⟨Z1845,(R Z6847 u28 28),Z1845,Z1845⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z334,(R Z4602 u107 107),Z334,Z334⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5475 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2055,(R Z7154 u108 108),Z2055,Z2055⟩,Z3469⟩,⟨⟨Z522,Z4791,Z522,Z522⟩,⟨Z1328,(R (R Z5619 u96 96) u107 107),Z1328,Z1328⟩,⟨(R Z2427 u63 63),(R Z7592 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R Z5215 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5820 u112 112) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2664,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4199,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,Z5253,Z783,Z783⟩,⟨(R Z1736 u42 42),(R Z5857 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4370 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5386 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1900 102),Z6886,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3321⟩,⟨⟨(R u71 Z370 71),(R Z4651 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5503 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2191,(R Z7261 u108 108),Z2191,Z2191⟩,Z3531⟩,⟨⟨(R Z571 u28 28),(R (R Z4831 u96 96) u112 112),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1387,(R (R (R Z5650 u96 96) u120 120) u124 124),Z1387,Z1387⟩,⟨(R u121 Z2538 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4254,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5293 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z6753,Z1770,Z1770⟩,(R u127 Z2866 127)⟩,⟨⟨(R u78 Z290 78),(R (R Z4436 u96 96) u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1018 84),(R Z5405 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1984 7),Z6918,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3372⟩,⟨⟨(R u65 Z431 65),(R Z4682 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1202,(R Z5553 u107 107),Z1202,Z1202⟩,⟨Z2252,(R Z7413 u28 28),Z2252,Z2252⟩,Z3591⟩,⟨⟨(R Z621 u14 14),(R (R Z4874 u107 107) u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5691 u112 112) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2596,(R (R Z7828 u52 52) u108 108),Z2596,Z2596⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4288 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),Z5322,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1819,(R Z6808 u28 28),Z1819,Z1819⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z320 71),(R Z4485 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,(R Z5438 u96 96),Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z7019,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3424⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4768,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u121 Z1276 121),(R Z5581 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7506,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z5200,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R Z1578 u63 63),(R (R Z5797 u107 107) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2649,Z3863⟩⟩,⟨⟨⟨Z141,(R Z4335 u107 107),Z141,Z141⟩,⟨Z935,(R Z5347 u96 96),Z935,Z935⟩,⟨Z1854,(R Z6859 u108 108),Z1854,Z1854⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z4610 u107 107) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R (R Z5479 u107 107) u124 124),Z1108,Z1108⟩,⟨Z2083,(R Z7198 u108 108),Z2083,Z2083⟩,Z3488⟩,⟨⟨(R Z543 u107 107),Z4795,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5626 u96 96),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2459,(R Z7596 u28 28),Z2459,Z2459⟩,Z3691⟩,⟨⟨(R u71 Z740 71),(R Z5219 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5825 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u84 Z2702 84),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4224,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R (R Z5278 u107 107) u112 112),Z811,Z811⟩,⟨(R u102 Z1744 102),(R (R Z5866 u120 120) u124 124),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2829⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),Z5391,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1914,Z6890,Z1914,Z1914⟩,Z3328⟩,⟨⟨(R u1 Z392 1),(R Z4658 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5514 u96 96) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,(R Z7279 u108 108),Z2204,Z2204⟩,Z3547⟩,⟨⟨Z578,(R (R Z4836 u96 96) u124 124),Z578,Z578⟩,⟨Z1391,(R Z5676 u107 107),Z1391,Z1391⟩,⟨(R u121 Z2547 121),(R (R Z7763 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4263 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z5299,Z864,Z864⟩,⟨Z1788,Z6759,Z1788,Z1788⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z4447 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z5410 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6953,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380⟩,⟨⟨(R Z461 u14 14),Z4694,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1220 84),(R Z5563 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2262,Z7437,Z2262,Z2262⟩,Z3610⟩,⟨⟨(R u78 Z631 78),(R (R Z4887 u112 112) u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1487,Z5698,Z1487,Z1487⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z7844 u52 52) u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4300,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),(R Z5331 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,Z6822,Z1825,Z1825⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z326 71),Z4495,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1075,(R Z5447 u112 112),Z1075,Z1075⟩,⟨Z2035,(R Z7049 u108 108),Z2035,Z2035⟩,Z3430⟩,⟨⟨Z500,Z4778,Z500,Z500⟩,⟨Z1282,(R Z5590 u96 96),Z1282,Z1282⟩,⟨(R Z2347 u125 125),(R Z7548 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3644⟩,⟨⟨(R u7 Z710 7),Z5204,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1592 127),(R Z5803 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2656,Z3875⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4346,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z942 u20 20),(R Z5354 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1863,Z6864,Z1863,Z1863⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u7 Z342 7),Z4625,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5486 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2105 u42 42),(R Z7217 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3500⟩,⟨⟨Z547,(R Z4806 u112 112),Z547,Z547⟩,⟨(R Z1363 u28 28),(R (R Z5630 u96 96) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2467 46),(R Z7623 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3706⟩,⟨⟨(R u71 Z748 71),Z5231,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5832 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2735,(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z765,(R Z5239 u96 96),Z765,Z765⟩,⟨(R u65 Z1701 65),(R (R Z5840 u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2757⟩,⟨⟨Z185,Z4352,Z185,Z185⟩,⟨(R u84 Z952 84),Z5359,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z6876 u52 52),Z1871,Z1871⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z363 71),Z4634,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R Z7244 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517⟩,⟨⟨Z555,(R Z4819 u112 112),Z555,Z555⟩,⟨Z1370,(R Z5639 u96 96),Z1370,Z1370⟩,⟨(R u57 Z2509 57),(R Z7676 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4239,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z5285 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1752 106),Z6731,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2848⟩,⟨⟨(R Z270 u38 38),Z4407,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1011 84),(R Z5397 u112 112),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6895,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3341⟩,⟨⟨(R u65 Z415 65),(R (R Z4667 u112 112) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z5524,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,(R Z7290 u52 52),Z2213,Z2213⟩,Z3568⟩,⟨⟨(R Z595 u108 108),(R Z4846 u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1428 84),Z5683,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2560,(R Z7801 u52 52),Z2560,Z2560⟩,Z3792⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4279 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,(R (R Z5310 u120 120) u124 124),Z882,Z882⟩,⟨Z1797,(R Z6783 u28 28),Z1797,Z1797⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z312 7),(R (R Z4458 u96 96) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1051,(R Z5424 u112 112),Z1051,Z1051⟩,⟨(R u71 Z2007 71),(R Z6980 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3388⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4704 u124 124),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u57 Z1248 57),(R (R Z5569 u112 112) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2302 46),(R Z7470 u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3615⟩,⟨⟨(R u78 Z679 78),(R Z4899 u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1499 u125 125),(R (R Z5789 u107 107) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2634 u52 52),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4307 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z5337 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,(R Z6843 u28 28),Z1836,Z1836⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4594 u107 107) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R Z5452 u124 124),Z1088,Z1088⟩,⟨(R Z2052 u38 38),Z7112,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3446⟩,⟨⟨Z517,(R Z4786 u96 96),Z517,Z517⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5596 u96 96) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2403,(R Z7589 u28 28),Z2403,Z2403⟩,Z3656⟩,⟨⟨(R u7 Z720 7),Z5210,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u96 96),(R Z5817 u112 112),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2661,(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,Z5250,Z778,Z778⟩,⟨Z1715,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1715,Z1715⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z194,(R Z4360 u120 120),Z194,Z194⟩,⟨(R u84 Z998 84),(R (R Z5383 u107 107) u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1897,(R Z6881 u52 52),Z1897,Z1897⟩,Z3317⟩,⟨⟨(R u71 Z367 71),(R Z4644 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5499,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7254 u28 28),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3524⟩,⟨⟨Z564,(R Z4824 u124 124),Z564,Z564⟩,⟨Z1377,(R (R Z5645 u96 96) u124 124),Z1377,Z1377⟩,⟨(R u57 Z2518 57),(R Z7723 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4247 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z5289 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6744 u108 108),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u78 Z287 78),(R Z4416 u124 124),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1015 84),(R (R Z5401 u112 112) u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z6899 u52 52),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3355⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1191,(R Z5529 u120 120),Z1191,Z1191⟩,⟨Z2249,(R Z7341 u52 52),Z2249,Z2249⟩,Z3574⟩,⟨⟨Z599,(R Z4870 u107 107),Z599,Z599⟩,⟨Z1461,(R Z5688 u112 112),Z1461,Z1461⟩,⟨(R (R Z2585 u54 54) u58 58),Z7824,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4285 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z5319,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1816 u107 107),(R Z6791 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z317 7),(R (R Z4464 u96 96) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1058,(R (R Z5434 u96 96) u107 107),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z7016,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3415⟩,⟨⟨(R u106 Z481 106),(R Z4716 u124 124),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 Z1270 121),(R Z5574 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,(R (R Z7484 u52 52) u108 108),Z2334,Z2334⟩,Z3620⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5195 u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1556,(R (R Z5793 u107 107) u120 120),Z1556,Z1556⟩,Z2645,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4319 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z5344 u96 96),Z915,Z915⟩,⟨Z1847,Z6849,Z1847,Z1847⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z335 7),(R Z4603 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5476 u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z2057 102),(R Z7163 u108 108),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3470⟩,⟨⟨Z525,(R Z4792 u112 112),Z525,Z525⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5620 u96 96) u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u127 Z2441 127),(R (R Z7593 u28 28) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3670⟩,⟨⟨(R u71 Z733 71),Z5216,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5821 u112 112) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2665,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4203 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z785 78),Z5254,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u106 Z1740 106),(R Z5858 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4371 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5387 u107 107) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u102 Z1902 102),Z6887,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3325⟩,⟨⟨Z386,(R Z4652 u112 112),Z386,Z386⟩,⟨(R u71 Z1158 71),(R Z5504 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,Z7273,Z2194,Z2194⟩,Z3534⟩,⟨⟨Z573,(R Z4832 u96 96),Z573,Z573⟩,⟨Z1388,(R (R Z5673 u107 107) u112 112),Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4255,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z5294 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R Z6754 u28 28),Z1773,Z1773⟩,(R u127 Z2868 127)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4438 u96 96),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z1019 84),(R Z5406 u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1986 7),Z6920,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3373⟩,⟨⟨Z440,(R Z4683 u120 120),Z440,Z440⟩,⟨(R Z1203 u20 20),(R (R Z5557 u107 107) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2259,Z7416,Z2259,Z2259⟩,Z3593⟩,⟨⟨Z625,(R Z4881 u124 124),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5694,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2602,(R Z7829 u108 108),Z2602,Z2602⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4291,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,(R Z5324 u120 120),Z895,Z895⟩,⟨Z1820,Z6811,Z1820,Z1820⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),(R Z4486 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1072,(R Z5439 u96 96),Z1072,Z1072⟩,⟨(R u71 Z2022 71),(R Z7020 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3425⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4775 u107 107),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u121 Z1277 121),(R Z5582 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7527 u28 28) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3637⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R Z5201 u112 112),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R Z1579 u63 63),(R (R Z5798 u107 107) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2651,Z3864⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4338,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z5348 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1856,Z6860,Z1856,Z1856⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z339 7),(R (R Z4614 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5482,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z7205 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3489⟩,⟨⟨(R Z544 u107 107),(R Z4796 u120 120),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5627 u96 96),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2461,Z7613,Z2461,Z2461⟩,Z3692⟩,⟨⟨(R u71 Z742 71),Z5227,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5826 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u84 Z2708 84),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4226 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5279 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1746 106),(R (R Z5869 u120 120) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2831⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4394 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),Z5392,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1923,(R Z6891 u28 28),Z1923,Z1923⟩,Z3333⟩,⟨⟨(R u1 Z395 1),(R Z4659 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1167 71),(R Z5515 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z7283 u108 108),Z2207,Z2207⟩,Z3550⟩,⟨⟨Z580,(R Z4840 u107 107),Z580,Z580⟩,⟨Z1392,(R (R Z5678 u107 107) u124 124),Z1392,Z1392⟩,⟨(R u121 Z2548 121),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4264 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,(R Z5300 u120 120),Z869,Z869⟩,⟨Z1789,(R Z6760 u108 108),Z1789,Z1789⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z4451 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,(R Z5412 u120 120),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6958,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4695,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5564 u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2264 u42 42),(R Z7446 u28 28),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3611⟩,⟨⟨(R u78 Z632 78),Z4889,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5699 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7845 u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4302 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z5332,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1827,Z6832,Z1827,Z1827⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z327 71),Z4498,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1076,Z5448,Z1076,Z1076⟩,⟨Z2036,Z7062,Z2036,Z2036⟩,Z3437⟩,⟨⟨Z503,Z4780,Z503,Z503⟩,⟨Z1288,(R (R Z5591 u96 96) u112 112),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7557 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3645⟩,⟨⟨(R u7 Z713 7),(R Z5205 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1594 127),(R (R Z5804 u107 107) u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2657,Z3881⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4347,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z943,Z5355,Z943,Z943⟩,⟨(R Z1866 u108 108),(R Z6865 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u7 Z343 7),Z4626,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5488 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7220,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3501⟩,⟨⟨Z548,Z4807,Z548,Z548⟩,⟨(R Z1364 u28 28),(R (R Z5632 u96 96) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2469 46),(R Z7627 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3716⟩,⟨⟨(R u71 Z749 71),(R Z5232 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5833 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2740 u54 54) u61 61),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,(R Z5241 u96 96),Z768,Z768⟩,⟨(R u65 Z1703 65),(R (R Z5841 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2758⟩,⟨⟨(R u84 Z186 84),Z4356,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z958,(R Z5360 u120 120),Z958,Z958⟩,⟨(R Z1893 u38 38),(R Z6878 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z364 71),(R Z4640 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z5495,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2171 106),(R Z7250 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3519⟩,⟨⟨Z557,Z4820,Z557,Z557⟩,⟨Z1372,(R (R Z5640 u96 96) u120 120),Z1372,Z1372⟩,⟨(R u57 Z2512 57),(R (R Z7693 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4243 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z5286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1753 106),(R Z6738 u28 28),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2849 u63 63)⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4410 u120 120),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u84 Z1012 84),(R Z5398 u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6896,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3351⟩,⟨⟨(R u65 Z418 65),(R (R Z4668 u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5525 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2214,Z7314,Z2214,Z2214⟩,Z3569⟩,⟨⟨(R Z596 u108 108),(R Z4847 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1434 84),(R Z5684 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7808 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4281,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5313,Z883,Z883⟩,⟨(R Z1813 u107 107),Z6788,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4459 u96 96) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1053,Z5425,Z1053,Z1053⟩,⟨(R u71 Z2010 71),Z6985,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3390⟩,⟨⟨(R u106 Z476 106),(R Z4710 u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1254 57),(R (R Z5570 u112 112) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2304 46),(R Z7472 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3616⟩,⟨⟨(R u78 Z680 78),(R (R Z4901 u120 120) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R Z5790 u107 107),Z1553,Z1553⟩,(R Z2635 u52 52),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4308 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,(R Z5338 u124 124),Z907,Z907⟩,⟨(R Z1839 u52 52),(R (R Z6844 u28 28) u108 108),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),(R Z4598 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5473 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),(R (R Z7133 u28 28) u108 108),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3447⟩,⟨⟨Z518,Z4787,Z518,Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5617 u96 96) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2412,(R Z7590 u28 28),Z2412,Z2412⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R Z5213 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5818 u112 112),Z1614,Z1614⟩,Z2662,(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4190,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u14 14),(R Z5251 u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5853,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4362 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5384 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 Z1898 102),Z6884,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3318⟩,⟨⟨(R u71 Z368 71),(R Z4649 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5500 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7255 u28 28) u52 52),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3528⟩,⟨⟨(R Z569 u28 28),(R Z4826 u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1378,(R (R Z5647 u96 96) u120 120),Z1378,Z1378⟩,⟨(R u57 Z2524 57),(R (R Z7744 u28 28) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4248 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5290 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),Z6750,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2863⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R Z4422 u96 96),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1016 84),Z5403,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1977,Z6900,Z1977,Z1977⟩,Z3357⟩,⟨⟨(R u65 Z428 65),Z4679,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1196,(R Z5530 u124 124),Z1196,Z1196⟩,⟨Z2250,(R (R Z7358 u28 28) u108 108),Z2250,Z2250⟩,Z3579⟩,⟨⟨Z615,(R Z4871 u107 107),Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5689 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7825 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4286 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R Z5320 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1817 u107 107),Z6799,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z318 71),(R Z4478 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1064,(R Z5435 u96 96),Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z7017,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3417⟩,⟨⟨(R u106 Z482 106),(R (R Z4722 u120 120) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1271 121),(R Z5575 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,(R Z7491 u28 28),Z2336,Z2336⟩,Z3632⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5196,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1558,(R (R Z5794 u107 107) u124 124),Z1558,Z1558⟩,Z2646,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4322,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R (R Z5345 u96 96) u112 112),Z917,Z917⟩,⟨Z1848,(R Z6852 u108 108),Z1848,Z1848⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4604 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,(R Z5477 u107 107),Z1103,Z1103⟩,⟨(R u102 Z2069 102),(R Z7192 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3471⟩,⟨⟨Z540,Z4793,Z540,Z540⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5621 u96 96) u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u127 Z2443 127),(R Z7594 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3689⟩,⟨⟨(R u71 Z736 71),Z5217,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5823,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2695,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4206,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z795 78),(R Z5256 u124 124),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1741,(R (R Z5860 u120 120) u124 124),Z1741,Z1741⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4374,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5388 u107 107) u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1903 102),Z6888,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3326⟩,⟨⟨Z387,(R Z4654 u112 112),Z387,Z387⟩,⟨(R u71 Z1161 71),(R (R Z5512 u96 96) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R Z7274 u108 108),Z2196,Z2196⟩,Z3545⟩,⟨⟨Z574,(R Z4833 u96 96),Z574,Z574⟩,⟨Z1389,(R Z5674 u107 107),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4259,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R (R Z5296 u112 112) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,Z6756,Z1782,Z1782⟩,(R Z2874 u120 120)⟩,⟨⟨(R u102 Z292 102),(R Z4440 u96 96),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1020 84),Z5408,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1987 7),Z6947,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3375⟩,⟨⟨Z443,(R Z4686 u124 124),Z443,Z443⟩,⟨(R Z1205 u20 20),Z5560,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2260,Z7418,Z2260,Z2260⟩,Z3594⟩,⟨⟨(R u78 Z628 78),(R Z4883 u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1484,(R Z5695 u120 120),Z1484,Z1484⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7830 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4295,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R Z5325 u124 124),Z897,Z897⟩,⟨Z1822,(R Z6814 u108 108),Z1822,Z1822⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z322 71),Z4490,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1073,(R (R Z5440 u96 96) u120 120),Z1073,Z1073⟩,⟨(R u71 Z2023 71),(R (R Z7032 u52 52) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3427⟩,⟨⟨Z497,Z4776,Z497,Z497⟩,⟨(R u121 Z1279 121),(R (R Z5584 u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7529 u28 28) u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3641⟩,⟨⟨Z705,Z5202,Z705,Z705⟩,⟨Z1590,(R (R (R Z5800 u107 107) u112 112) u124 124),Z1590,Z1590⟩,Z2652,Z3866⟩⟩,⟨⟨⟨Z163,(R Z4342 u112 112),Z163,Z163⟩,⟨(R Z940 u20 20),(R (R Z5349 u96 96) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,(R Z6861 u52 52),Z1857,Z1857⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u7 Z340 7),(R Z4621 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),Z5484,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2097 57),Z7208,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3496⟩,⟨⟨(R Z545 u107 107),(R Z4797 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,(R Z5628 u96 96),Z1341,Z1341⟩,⟨Z2463,(R Z7614 u108 108),Z2463,Z2463⟩,Z3694⟩,⟨⟨(R u71 Z745 71),(R Z5228 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),(R Z5829 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2713 u120 120) u124 124),(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z5280 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6713,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z2832⟩,⟨⟨Z247,Z4399,Z247,Z247⟩,⟨(R u84 Z1008 84),Z5393,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1951 102),Z6892,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3335⟩,⟨⟨(R u1 Z398 1),(R (R Z4661 u112 112) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5517 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,Z7284,Z2209,Z2209⟩,Z3563⟩,⟨⟨Z583,(R Z4842 u112 112),Z583,Z583⟩,⟨Z1393,(R Z5680 u112 112),Z1393,Z1393⟩,⟨(R u121 Z2550 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4266,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z871,(R Z5301 u124 124),Z871,Z871⟩,⟨Z1790,Z6761,Z1790,Z1790⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4453 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1044,(R Z5413 u124 124),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z6961 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4698 u120 120),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1235,(R Z5566 u112 112),Z1235,Z1235⟩,⟨(R Z2266 u42 42),(R (R Z7449 u28 28) u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3612⟩,⟨⟨(R u78 Z635 78),Z4890,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5700 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2613,(R (R Z7849 u52 52) u108 108),Z2613,Z2613⟩,Z3832⟩⟩,⟨⟨⟨Z87,(R Z4303 u120 120),Z87,Z87⟩,⟨(R u84 Z903 84),(R Z5333 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1829,(R Z6835 u108 108),Z1829,Z1829⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z328 71),(R Z4502 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1077,Z5449,Z1077,Z1077⟩,⟨Z2047,Z7075,Z2047,Z2047⟩,Z3441⟩,⟨⟨Z512,(R Z4782 u124 124),Z512,Z512⟩,⟨Z1296,(R Z5592 u96 96),Z1296,Z1296⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R Z7568 u28 28),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,Z3647⟩,⟨⟨(R u7 Z714 7),(R Z5206 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1595 127),(R (R Z5805 u107 107) u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2658,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4348,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z945 84),(R Z5356 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1868 u108 108),Z6866,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u7 Z344 7),Z4627,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5489 u112 112),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7223 u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3503⟩,⟨⟨Z550,Z4809,Z550,Z550⟩,⟨(R Z1365 u28 28),(R (R Z5634 u96 96) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2472,(R (R Z7628 u52 52) u108 108),Z2472,Z2472⟩,Z3725⟩,⟨⟨(R u71 Z751 71),(R Z5233 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5835 u120 120) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4022 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4038 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z775,(R Z5243 u96 96),Z775,Z775⟩,⟨(R u65 Z1704 65),(R (R Z5845 u112 112) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2761⟩,⟨⟨(R u84 Z187 84),(R Z4358 u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z969,(R Z5361 u124 124),Z969,Z969⟩,⟨(R Z1894 u38 38),(R (R Z6879 u52 52) u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z365 71),(R Z4642 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5496 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7252 u28 28),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z559,Z4821,Z559,Z559⟩,⟨Z1373,(R (R Z5641 u96 96) u124 124),Z1373,Z1373⟩,⟨(R u57 Z2515 57),Z7713,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4245 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z5287,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z6741,Z1754,Z1754⟩,(R Z2850 u63 63)⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4414 u124 124),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u84 Z1013 84),(R Z5399 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6897 u108 108),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3352⟩,⟨⟨(R u65 Z422 65),Z4674,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,Z5526,Z1177,Z1177⟩,⟨Z2247,(R Z7322 u28 28),Z2247,Z2247⟩,Z3570⟩,⟨⟨(R Z597 u108 108),(R Z4868 u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5685 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7810 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4283,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z884,(R Z5314 u96 96),Z884,Z884⟩,⟨Z1814,(R Z6789 u108 108),Z1814,Z1814⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4462 u96 96) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1054,Z5427,Z1054,Z1054⟩,⟨(R u71 Z2012 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3412⟩,⟨⟨(R u78 Z478 78),(R Z4711 u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1265 121),Z5572,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R Z7479 u108 108),Z2310,Z2310⟩,Z3617⟩,⟨⟨(R u78 Z683 78),Z5193,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1554,(R Z5791 u107 107),Z1554,Z1554⟩,(R Z2637 u52 52),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4314,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z5340 u96 96),Z909,Z909⟩,⟨(R Z1842 u52 52),(R (R Z6846 u28 28) u52 52),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z333 71),(R Z4599 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5474 u107 107) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2054 u38 38),Z7153,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3449⟩,⟨⟨Z519,(R Z4790 u107 107),Z519,Z519⟩,⟨Z1317,(R (R (R Z5618 u96 96) u107 107) u112 112),Z1317,Z1317⟩,⟨(R Z2426 u63 63),(R Z7591 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),Z5214,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5819 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2663,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4191,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u14 14),Z5252,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5855 u124 124),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4363 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5385 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1899 102),Z6885,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3319⟩,⟨⟨(R u71 Z369 71),(R Z4650 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z5501 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7256 u28 28),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3530⟩,⟨⟨(R Z570 u28 28),(R (R Z4829 u96 96) u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1384,(R (R Z5648 u96 96) u124 124),Z1384,Z1384⟩,⟨(R u121 Z2535 121),(R Z7749 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4253,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5292 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6751,Z1765,Z1765⟩,(R u127 Z2865 127)⟩,⟨⟨(R u102 Z289 102),(R (R Z4435 u96 96) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1017 84),Z5404,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),Z6910,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3359⟩,⟨⟨(R u65 Z430 65),Z4680,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R (R Z5552 u107 107) u112 112),Z1197,Z1197⟩,⟨Z2251,(R Z7407 u108 108),Z2251,Z2251⟩,Z3589⟩,⟨⟨(R Z620 u14 14),(R Z4872 u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5690 u112 112) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2589,(R Z7827 u108 108),Z2589,Z2589⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4287 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z5321,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1818,(R Z6802 u108 108),Z1818,Z1818⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z319 71),(R Z4480 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1067,(R Z5437 u96 96),Z1067,Z1067⟩,⟨(R u71 Z2019 71),(R Z7018 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3422⟩,⟨⟨(R u78 Z483 78),(R (R Z4723 u120 120) u124 124),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1274 121),(R Z5579 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2339,Z7494,Z2339,Z2339⟩,Z3633⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5199 u107 107),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨Z1559,(R (R Z5796 u107 107) u112 112),Z1559,Z1559⟩,Z2647,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z932,(R Z5346 u96 96),Z932,Z932⟩,⟨Z1850,Z6856,Z1850,Z1850⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4606 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R (R Z5478 u107 107) u120 120),Z1105,Z1105⟩,⟨(R (R Z2081 u112 112) u120 120),Z7195,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3472⟩,⟨⟨(R Z541 u107 107),Z4794,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1338 u122 122),(R (R (R Z5623 u96 96) u107 107) u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R Z7595 u28 28) u52 52),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3690⟩,⟨⟨(R u71 Z739 71),Z5218,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,Z5824,Z1659,Z1659⟩,(R u84 Z2696 84),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4219 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5277 u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5864 u124 124),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z2828⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R Z5390 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u102 Z1905 102),Z6889,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3327⟩,⟨⟨(R u1 Z389 1),(R Z4655 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5513 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z7276 u52 52),Z2198,Z2198⟩,Z3546⟩,⟨⟨Z577,(R Z4834 u96 96),Z577,Z577⟩,⟨Z1390,(R Z5675 u107 107),Z1390,Z1390⟩,⟨(R u121 Z2544 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4262 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z5298,Z859,Z859⟩,⟨Z1787,Z6757,Z1787,Z1787⟩,Z2888⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z4442 u96 96) u112 112),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u84 Z1021 84),(R Z5409 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1990 7),Z6950,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378⟩,⟨⟨Z454,(R Z4688 u124 124),Z454,Z454⟩,⟨(R u84 Z1209 84),Z5562,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2261,(R Z7419 u108 108),Z2261,Z2261⟩,Z3609⟩,⟨⟨(R u78 Z629 78),(R Z4885 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1485,(R Z5696 u124 124),Z1485,Z1485⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7843 u108 108),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4298,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z899,(R Z5327 u96 96),Z899,Z899⟩,⟨Z1823,(R Z6816 u52 52),Z1823,Z1823⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z324 71),Z4494,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1074,(R Z5445 u107 107),Z1074,Z1074⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,Z3428⟩,⟨⟨Z499,(R Z4777 u112 112),Z499,Z499⟩,⟨(R u121 Z1280 121),(R (R Z5589 u96 96) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7547,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),Z5203,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,(R Z5802 u107 107),Z1591,Z1591⟩,Z2655,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4345,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z941 u20 20),(R (R Z5350 u96 96) u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1860,Z6863,Z1860,Z1860⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨(R u7 Z341 7),(R Z4622 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5485 u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),(R Z7211 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3498⟩,⟨⟨Z546,(R Z4804 u107 107),Z546,Z546⟩,⟨Z1358,(R (R Z5629 u96 96) u120 120),Z1358,Z1358⟩,⟨(R u46 Z2465 46),(R Z7616 u52 52),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),Z5229,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5830 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2719,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),(R Z5281 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u102 Z1750 102),Z6724,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2837⟩,⟨⟨(R Z268 u14 14),Z4402,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1009 84),(R Z5394 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u102 Z1957 102),Z6893,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3337⟩,⟨⟨(R u1 Z402 1),(R (R Z4662 u112 112) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),(R (R Z5519 u96 96) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R Z7287 u108 108),Z2210,Z2210⟩,Z3564⟩,⟨⟨Z584,Z4843,Z584,Z584⟩,⟨(R u84 Z1422 84),Z5681,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2551 121),(R Z7778 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4277 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,(R Z5305 u124 124),Z873,Z873⟩,⟨Z1791,Z6772,Z1791,Z1791⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z308 7),(R Z4455 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1046,(R (R Z5415 u120 120) u124 124),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6964,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385⟩,⟨⟨(R u106 Z470 106),(R Z4702 u124 124),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1239 57),(R Z5567 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,(R (R Z7451 u28 28) u52 52),Z2295,Z2295⟩,Z3613⟩,⟨⟨Z644,(R Z4891 u120 120),Z644,Z644⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5703 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2629,(R (R Z7851 u52 52) u108 108),Z2629,Z2629⟩,Z3833⟩⟩,⟨⟨⟨Z88,(R Z4304 u120 120),Z88,Z88⟩,⟨(R u84 Z904 84),Z5334,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1831,(R Z6839 u28 28),Z1831,Z1831⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z329 71),(R Z4504 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1079,Z5450,Z1079,Z1079⟩,⟨Z2048,(R Z7078 u108 108),Z2048,Z2048⟩,Z3443⟩,⟨⟨Z514,Z4784,Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5593 u96 96),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z7578 u28 28),Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u7 Z716 7),Z5208,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1597 127),(R (R Z5812 u107 107) u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2659,(R Z3947 u112 112)⟩⟩,⟨⟨⟨Z182,Z4350,Z182,Z182⟩,⟨(R u84 Z947 84),Z5357,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1869 u108 108),(R Z6867 u52 52),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨(R u71 Z361 71),Z4628,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5490 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7224,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3505⟩,⟨⟨Z551,(R Z4817 u107 107),Z551,Z551⟩,⟨Z1368,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1368,Z1368⟩,⟨(R Z2479 u64 64),(R (R Z7648 u28 28) u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3729⟩,⟨⟨Z758,(R Z5235 u96 96),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5838 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2743 u54 54) u61 61),Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27924 ok27924)
