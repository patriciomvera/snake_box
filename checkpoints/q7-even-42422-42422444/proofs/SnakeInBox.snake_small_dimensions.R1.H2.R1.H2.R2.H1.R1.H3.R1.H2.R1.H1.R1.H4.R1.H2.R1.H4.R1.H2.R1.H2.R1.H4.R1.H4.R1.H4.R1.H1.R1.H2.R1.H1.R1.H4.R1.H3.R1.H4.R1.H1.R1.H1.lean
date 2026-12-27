import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s31204 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8855446045267516456984) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 8634058123372137234508) (lf 26940786663461) (lf 26940786663461)) (node (lf 43985633099844) (lf 7969759141945038684196) (lf 43985633099844) (lf 43985633099844)) (lf 131957033582760)) (node (node (lf 113261375897744) (lf 8412526037910170271784) (lf 113261375897744) (lf 113261375897744)) (node (lf 95119165653132) (lf 1053967665184194660) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972254741) (lf 8560226106682844512324) (lf 48933972254741) (lf 48933972254741)) (lf 811059)) (node (node (lf 48929945346057) (lf 954857687056285740) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 7969930263337716285448) (lf 1499191) (lf 1499191)) (lf 52232909840411) (lf 3211553)) (node (node (lf 14966595743) (lf 8855491096656953032756) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 7674701299961603538964) (lf 5033730115) (lf 5033730115)) (lf 15772459235) (lf 7822122132363240767512))) (node (node (node (lf 1613989) (lf 774704905868115996) (lf 1613989) (lf 1613989)) (node (lf 3288670217) (lf 981901275053113428) (lf 3288670217) (lf 3288670217)) (node (lf 6376005711) (lf 8781559997477323096102) (lf 6376005711) (lf 6376005711)) (lf 130857655943338)) (node (node (lf 14026940553) (lf 837761897721184296) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 5903624711100845686792) (lf 16040468655) (lf 16040468655)) (node (lf 4353854988144777773126) (lf 8781650092559614853200) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 974903)) (node (node (lf 972865490711134344) (lf 8855256909476329340980) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120623157) (lf 7305577262904345001996) (lf 8120623157) (lf 8120623157)) (lf 6510338139) (lf 3309881)) (node (node (lf 123705863954585) (lf 8265096208204882935862) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821735768159698950) (lf 8560009908611962896406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 127558718357668) (lf 8855211858086892765208))) (node (node (node (lf 1155085) (lf 819740902141902876) (lf 1155085) (lf 1155085)) (node (lf 1044928033423917192) (lf 8412724221582542372950) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714439) (lf 7969885249331675054128) (lf 16040714439) (lf 16040714439)) (lf 132507192058063)) (node (node (lf 10537345173) (lf 1008898683561574440) (lf 10537345173) (lf 10537345173)) (node (lf 132503030849709) (lf 8191075019440519381000) (lf 132503030849709) (lf 132503030849709)) (lf 9076798002144061472918) (lf 1966304)) (node (node (lf 119859250970779) (lf 7896161325630509187124) (lf 119859250970779) (lf 119859250970779)) (node (lf 34088820228122) (lf 7969732107153134878732) (lf 34088820228122) (lf 34088820228122)) (lf 1008928926708973774) (lf 3187075)) (node (node (lf 55528357437477) (lf 8634085132875273601078) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047012361) (lf 8560289131788860375062) (lf 7047012361) (lf 7047012361)) (lf 135805189808295) (lf 7822239225953552613400))) (node (node (node (lf 918828892453732493) (lf 8855491083462813499420) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128655344124075) (lf 8855464095949909688410) (lf 128655344124075) (lf 128655344124075)) (node (lf 1080987069898670284) (lf 8191246185913173721150) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129789599792)) (node (node (lf 84023517546408279848181766) (lf 8855247897879028072492) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187603) (lf 7305766411889671651336) (lf 3557187603) (lf 3557187603)) (lf 66526426865689) (lf 3244303)) (node (node (lf 86321998758028) (lf 8412697181293080428596) (lf 86321998758028) (lf 86321998758028)) (node (lf 516127) (lf 8191327223218675843084) (lf 516127) (lf 516127)) (lf 123710025179297) (lf 1035930175722176523)) (node (node (lf 1368103) (lf 8634085135074296856634) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7674728328156437577760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7047274537) (lf 8043735262827291246616)))) (node (node (node (node (lf 548883) (lf 1026904285978066968) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 1008918474770874444) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 7969849213937586257956) (lf 114912724082885) (lf 114912724082885)) (lf 61030076604459)) (node (node (lf 5435957261) (lf 810740299956912168) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 1080992561483350122) (lf 3288719399) (lf 3288719399)) (node (lf 48384216432660) (lf 8781695121958818873412) (lf 48384216432660) (lf 48384216432660)) (lf 2023635)) (node (node (lf 48930482233353) (lf 1026915281094344748) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638307581975) (lf 8560262102494514708488) (lf 34638307581975) (lf 34638307581975)) (lf 51683154018330) (lf 3162407)) (node (node (lf 12819095703) (lf 8264979114614571089974) (lf 12819095703) (lf 12819095703)) (node (lf 5704818755) (lf 8560181044298291658772) (lf 5704818755) (lf 5704818755)) (lf 57731139264581) (lf 702645112806801432))) (node (node (node (lf 319495) (lf 7896017197248293535772) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 1008922872817385556) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731147) (lf 8560172049193664806954) (lf 7449731147) (lf 7449731147)) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 918826691014000680) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 7231799291609604079624) (lf 12819226791) (lf 12819226791)) (lf 119311441748167) (lf 16577781943)) (node (node (lf 32437539397651) (lf 8486340042399976734772) (lf 32437539397651) (lf 32437539397651)) (node (lf 434217) (lf 8191020978444014092300) (lf 434217) (lf 434217)) (lf 6510338079) (lf 3293511)) (node (node (lf 123705863905425) (lf 8855392018564662329398) (lf 123705863905425) (lf 123705863905425)) (node (lf 15436792007) (lf 7305766419586253045782) (lf 15436792007) (lf 15436792007)) (lf 57731273252903) (lf 7527082313574408159256))) (node (node (node (lf 9887652997286160605194) (lf 8412670146501176623132) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 58827831877675) (lf 8634103164865969160278) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223437) (lf 8781560002974881234992) (lf 6510223437) (lf 6510223437)) (lf 1080995317913796814)) (node (node (lf 14295441557) (lf 8855473075661373751336) (lf 14295441557) (lf 14295441557)) (node (lf 132503030833297) (lf 7010510420318724866056) (lf 132503030833297) (lf 132503030833297)) (lf 5973401685) (lf 3260675)) (node (node (lf 15944730714125) (lf 8486457135990288580660) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 8560054939110678544396) (lf 105015911211163) (lf 105015911211163)) (lf 1008928926440472734) (lf 1035913683047514123)) (node (node (lf 10773348923201055662114) (lf 8634103147273783115830) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047159877) (lf 7969849208440028119066) (lf 7047159877) (lf 7047159877)) (lf 9076843046387410583718) (lf 8412535036313332006936))) (node (node (node (lf 253963) (lf 7822194198753371848744) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1053962167626055770) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 8560226103384309628990) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16175194321)) (node (node (lf 118209782161559) (lf 7896026213243641315372) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550856883) (lf 7305793433487435923464) (lf 12550856883) (lf 12550856883)) (lf 8120901657) (lf 3195157)) (node (node (lf 2214846487) (lf 8412724202890844700724) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 7674539170375017906196) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101272273) (lf 1035947767908483083)) (node (node (lf 88859811120682653817520134) (lf 1026922977675739194) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 7969885240535582031904) (lf 129207314784459) (lf 129207314784459)) (lf 8121032805) (lf 8634031073187070640152)))) (node (node (node (node (lf 1220745) (lf 6641584557038233780252) (lf 1220745) (lf 1220745)) (node (lf 7046766631) (lf 1053954471044661324) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 8560289139485441769508) (lf 936861435992506508) (lf 936861435992506508)) (lf 58830449360938)) (node (node (lf 3288604689) (lf 7896026211044618059816) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 6051162634893771505672) (lf 4228243499) (lf 4228243499)) (node (lf 972894631594852500) (lf 8560262136579375169606) (lf 972894631594852500) (lf 972894631594852500)) (lf 1728691)) (node (node (lf 119307817394327) (lf 7527091336166825705524) (lf 119307817394327) (lf 119307817394327)) (node (lf 855784546461073558) (lf 5682263784414951669772) (lf 855784546461073558) (lf 855784546461073558)) (lf 120410684874907) (lf 3309863)) (node (node (lf 1318945) (lf 7822338321638029361206) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 8191327227616722354196) (lf 55531042086981) (lf 55531042086981)) (lf 57181383442468) (lf 8412471985918548705304))) (node (node (node (lf 9740061028098951421958) (lf 8633886960198017777692) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128104447402121) (lf 8634112170965712289876) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448523) (lf 8560289142783976652842) (lf 14027448523) (lf 14027448523)) (lf 7584210991)) (node (node (lf 1220629) (lf 8634031081983163662376) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 8191029983444245594120) (lf 3288703017) (lf 3288703017)) (lf 119311441649815) (lf 66528373178456)) (node (node (lf 85232590831888008332066826) (lf 7822338320538517733428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 335897) (lf 7453160222693544607756) (lf 335897) (lf 335897)) (lf 105784551419033653416149022) (lf 3227987)) (node (node (lf 1008894837821472912) (lf 8486466144289054965814) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5973270597) (lf 7305793441184017317910) (lf 5973270597) (lf 5973270597)) (lf 4353900032388126785574) (lf 8264952076524132401176))) (node (node (node (lf 13758505101) (lf 963856090218020892) (lf 13758505101) (lf 13758505101)) (node (lf 102816082665643) (lf 1053959968602800214) (lf 102816082665643) (lf 102816082665643)) (node (lf 7584096337) (lf 8560289146082511536176) (lf 7584096337) (lf 7584096337)) (lf 1076488969238724782)) (node (node (lf 117110136348821) (lf 1080956277599633448) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855234388183685070992) (lf 7969741112153366380552) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8120901719) (lf 3227913)) (node (node (lf 15944663597068) (lf 8043744285419708792884) (lf 15944663597068) (lf 15944663597068)) (node (lf 104466155389082) (lf 7969849200743446724620) (lf 104466155389082) (lf 104466155389082)) (lf 53332689952801) (lf 819754091852234759)) (node (node (lf 12148088997) (lf 1035927977907241014) (lf 12148088997) (lf 12148088997)) (node (lf 5973352457) (lf 8191327230915257237530) (lf 5973352457) (lf 5973352457)) (lf 62129454243941) (lf 819738703118647320))) (node (node (node (lf 647215) (lf 774711502937882664) (lf 647215) (lf 647215)) (node (lf 24741830492172) (lf 8855464099248444571744) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107619411) (lf 8560289153779092930622) (lf 6107619411) (lf 6107619411)) (lf 16175145137)) (node (node (lf 117659959230615) (lf 819749698234925100) (lf 117659959230615) (lf 117659959230615)) (node (lf 3557187605) (lf 8191237149027105013768) (lf 3557187605) (lf 3557187605)) (lf 123709622493337) (lf 3227927)) (node (node (lf 4228112411) (lf 1008905280631341108) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 7969714097152671875092) (lf 105015575691422) (lf 105015575691422)) (lf 1013431976446263456) (lf 1035953265466703883)) (node (node (lf 127005338443943) (lf 7896161338824648720460) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398221003) (lf 8191291205416773091360) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7584161833) (lf 8265105198911463276568)))) (node (node (node (node (lf 1351821) (lf 8633832917002489233436) (lf 1351821) (lf 1351821)) (node (lf 57727649128485) (lf 8634040113371674230868) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362968211596) (lf 8560145025396877279270) (lf 114362968211596) (lf 114362968211596)) (lf 131407411765419)) (node (node (lf 11879456909) (lf 8633895973994342301736) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 7305541231908302716936) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 8191291228506517274698) (lf 52232775721031) (lf 52232775721031)) (lf 8121147479)) (node (node (lf 720660063086346376) (lf 8264961099116549947444) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 6272559594774731063308) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 120410617757850) (lf 3309867)) (node (node (lf 6509830169) (lf 8633995060882726027318) (lf 6509830169) (lf 6509830169)) (node (lf 15369674949) (lf 7010483406417541988374) (lf 15369674949) (lf 15369674949)) (lf 127558718603460) (lf 6715389545532692463640))) (node (node (node (lf 106507) (lf 7822239228152575868956) (lf 106507) (lf 106507)) (node (lf 128104984289417) (lf 1080980466855444564) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893198023) (lf 7674728336952530599984) (lf 13893198023) (lf 13893198023)) (lf 110620845065368920025317422)) (node (node (lf 46732801155093) (lf 8412679160297501147176) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703081) (lf 7231844327605877866504) (lf 7583703081) (lf 7583703081)) (lf 9076798002144061571270) (lf 7919747134)) (node (node (lf 120409073885339) (lf 8412634130898297126964) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 7305631306099873546252) (lf 1531963) (lf 1531963)) (lf 123710025162959) (lf 3285391)) (node (node (lf 2886000675) (lf 8265123229802647207990) (lf 2886000675) (lf 2886000675)) (node (lf 7047094343) (lf 8560172038198548529174) (lf 7047094343) (lf 7047094343)) (lf 135805324288199) (lf 8855247886883911794712))) (node (node (node (lf 11611119757) (lf 1008892086491807772) (lf 11611119757) (lf 11611119757)) (node (lf 102266259734699) (lf 8855446081551400173658) (lf 102266259734699) (lf 102266259734699)) (node (lf 132506252353741) (lf 7969876249829001691198) (lf 132506252353741) (lf 132506252353741)) (lf 62129856716849)) (node (node (lf 47830836387863) (lf 8264952087519248678956) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 7305703361494888349704) (lf 1466419) (lf 1466419)) (lf 66526963769429) (lf 3195149)) (node (node (lf 86322065875085) (lf 8634040095779488186420) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341815) (lf 8560181039900245147660) (lf 4228341815) (lf 4228341815)) (lf 53332622835744) (lf 98964099989511)) (node (node (lf 125906229502117) (lf 918836586618650682) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7674701306558673305632) (lf 1663051) (lf 1663051)) (lf 66528037642343) (lf 8265060162915189489688))) (node (node (node (lf 1695889) (lf 7822230227550390878248) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 1080987063925211232) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 8560181070686570725444) (lf 14698602707) (lf 14698602707)) (lf 974947)) (node (node (lf 18143619768329) (lf 8265096202707324796972) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148162724) (lf 7969885227341442498568) (lf 12148162724) (lf 12148162724)) (lf 123159866687640) (lf 3195163)) (node (node (lf 6375858207) (lf 1026919679140855860) (lf 6375858207) (lf 6375858207)) (node (lf 4228259873) (lf 8191120062033862934548) (lf 4228259873) (lf 4228259873)) (lf 7181492323) (lf 126451891093511)) (node (node (lf 126455515512999) (lf 954875279242330188) (lf 126455515512999) (lf 126455515512999)) (node (lf 44535388921925) (lf 8781623044573571514400) (lf 44535388921925) (lf 44535388921925)) (lf 132506789404841) (lf 8265123213309972791320))))) (node (node (node (node (node (lf 286731) (lf 1008889887468552216) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 8855419052257054507084) (lf 2751782949) (lf 2751782949)) (node (lf 43985633099788) (lf 8560054952304818077732) (lf 43985633099788) (lf 43985633099788)) (lf 131957033566376)) (node (node (lf 1187857) (lf 8486313014205142695976) (lf 1187857) (lf 1187857)) (node (lf 96768634421388) (lf 1080989262948466788) (lf 96768634421388) (lf 96768634421388)) (node (lf 48384216547396) (lf 8191327254005001420868) (lf 48384216547396) (lf 48384216547396)) (lf 679987)) (node (node (lf 5972893719) (lf 963864886311043116) (lf 5972893719) (lf 5972893719)) (node (lf 4228309031) (lf 8191291192222633558024) (lf 4228309031) (lf 4228309031)) (lf 50033349713947) (lf 3244321)) (node (node (lf 10671579287) (lf 1053941276905127988) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 7674728321559367811092) (lf 5570601027) (lf 5570601027)) (lf 15772475619) (lf 8412417942723020161048))) (node (node (node (lf 882795696851353736) (lf 6715425576528734748700) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 7046832169) (lf 8412724220483030745172) (lf 7046832169) (lf 7046832169)) (node (lf 7449747535) (lf 8560262118987189125158) (lf 7449747535) (lf 7449747535)) (lf 129207784521898)) (node (node (lf 11879587985) (lf 7822338313941447966760) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 8559955857719852957704) (lf 11745452199) (lf 11745452199)) (node (lf 4353854988144777773078) (lf 8781695128555888640080) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 7986798679)) (node (node (lf 972865490711117960) (lf 819754096281436212) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 450601) (lf 7453151215494289850380) (lf 450601) (lf 450601)) (lf 53332690034719) (lf 3350935)) (node (node (lf 88521223381137) (lf 8412670160794827784246) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023109831) (lf 8560027923010472411158) (lf 127008023109831) (lf 127008023109831)) (lf 1892455) (lf 774702706844860440))) (node (node (node (lf 24740957921293) (lf 837755300651417628) (lf 24740957921293) (lf 24740957921293)) (node (lf 1044931881915957384) (lf 8634085150467459645526) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16040845519) (lf 8781541988576371720240) (lf 16040845519) (lf 16040845519)) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 8486529186987256873000) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030849705) (lf 8560009900915381501960) (lf 132503030849705) (lf 132503030849705)) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 1286173) (lf 8043735278220454035508) (lf 1286173) (lf 1286173)) (node (lf 32438948806682) (lf 8560027917512914272268) (lf 32438948806682) (lf 32438948806682)) (lf 8265145767599913156766) (lf 3219847)) (node (node (lf 55528894308389) (lf 8855446061760190873654) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352517) (lf 7305631313796454940698) (lf 5973352517) (lf 5973352517)) (lf 9076870068535266394310) (lf 7896026202248525037592))) (node (node (node (lf 253969) (lf 1053928082765594652) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 1026940569861783642) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 8560181067388035842110) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 62129386946608)) (node (node (lf 84023517546408279781031942) (lf 810742498980167724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 7674701293364533772296) (lf 3959873587) (lf 3959873587)) (lf 8120967257) (lf 3260687)) (node (node (lf 87971467526284) (lf 8486484157588052852788) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228341815) (lf 8560262104693537964044) (lf 4228341815) (lf 4228341815)) (lf 15101321425) (lf 1035944469373550603)) (node (node (lf 56628003282983) (lf 1008908579166224442) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 7969876233336327274528) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 66528037642341) (lf 8265096191712208519192)))) (node (node (node (node (lf 548899) (lf 1035911485232824344) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 8486529206778466173004) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 8560199067492894195748) (lf 114912724082829) (lf 114912724082829)) (lf 60480320979018)) (node (node (lf 2214731785) (lf 6863008542915004121128) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 5460866824533992112136) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530437) (lf 7969930297422576746566) (lf 119311307530437) (lf 119311307530437)) (lf 2023603)) (node (node (lf 5972959257) (lf 1035922480349102124) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841255) (lf 8781623031379431981064) (lf 105015642841255) (lf 105015642841255)) (lf 50033282596890) (lf 3211559)) (node (node (lf 14966579351) (lf 8412553067204515938358) (lf 14966579351) (lf 14966579351)) (node (lf 5704884293) (lf 8191264177221939052564) (lf 5704884293) (lf 5704884293)) (lf 55531981545509) (lf 6641584554839210524696))) (node (node (node (lf 581639) (lf 8264952078723155656732) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 8634103163766457532500) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 8781541985277836836906) (lf 6375989319) (lf 6375989319)) (lf 7584211051)) (node (node (lf 1543675923) (lf 7896161319033439420456) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 7305586267904576503816) (lf 16040452263) (lf 16040452263)) (lf 122610110881991) (lf 16577650871)) (node (node (lf 50031738724379) (lf 8633913994989921583156) (lf 50031738724379) (lf 50031738724379)) (node (lf 434201) (lf 8559955859918876213260) (lf 434201) (lf 434201)) (lf 6376087639) (lf 3342663)) (node (node (lf 725166411895472272) (lf 954863184614424630) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 126458200178887) (lf 7674701301061115166742) (lf 126458200178887) (lf 126458200178887)) (lf 61029808136231) (lf 7822230218754297856024))) (node (node (node (lf 9887797112474236461066) (lf 8634031075386093895708) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 90067113590792198824411146) (lf 1026938370838528086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965261) (lf 7969930285327948841008) (lf 7583965261) (lf 7583965261)) (lf 1080995317913796782)) (node (node (lf 117110136316053) (lf 1035920281325846568) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030800529) (lf 7231871349203642138632) (lf 132503030800529) (lf 132503030800529)) (lf 66526426882133) (lf 3318163)) (node (node (lf 18143888187405) (lf 8634031088580233429044) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 7305703363693911605260) (lf 102816351084699) (lf 102816351084699)) (lf 1843297) (lf 819747494782369803)) (node (node (lf 99517413531813) (lf 8855464076158700388406) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973254153) (lf 8560172040397571784730) (lf 5973254153) (lf 5973254153)) (lf 9076870068535266164902) (lf 8486322012608304431128))) (node (node (node (lf 385035) (lf 7895981175048344272936) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 1080983765390327898) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 8191327250706466537534) (lf 1728595) (lf 1728595)) (lf 16175194289)) (node (node (lf 118209782210711) (lf 8264961094718503436332) (lf 118209782210711) (lf 118209782210711)) (node (lf 102266796671155) (lf 7453367386077380771848) (lf 102266796671155) (lf 102266796671155)) (lf 123709622509781) (lf 3227925)) (node (node (lf 4228128799) (lf 8486511179185817124916) (lf 4228128799) (lf 4228128799)) (node (lf 105015844192430) (lf 7231844334202947633172) (lf 105015844192430) (lf 105015844192430)) (lf 123709622460577) (lf 1035951066443415563)) (node (node (lf 88859811120685952419553286) (lf 1035930176930496570) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314800843) (lf 8191246169420499304480) (lf 129207314800843) (lf 129207314800843)) (lf 66527500738601) (lf 8855392002071987912728)))) (node (node (node (node (lf 1351817) (lf 6715371533333206204444) (lf 1351817) (lf 1351817)) (node (lf 57727112241161) (lf 1080976068808933452) (lf 57727112241161) (lf 57727112241161)) (node (lf 936861435992506508) (lf 7969786164642314584102) (lf 936861435992506508) (lf 936861435992506508)) (lf 495454789460115498)) (node (node (lf 5436088337) (lf 8043600163634562908200) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 6272523563778688778248) (lf 7449468971) (lf 7449468971)) (node (lf 117112082825364) (lf 8781623065464292442182) (lf 117112082825364) (lf 117112082825364)) (lf 135255098540210)) (node (node (lf 119307280507017) (lf 7822239241346715402292) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161190) (lf 5903624713299868942348) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 122060489244874) (lf 3326247)) (node (node (lf 2214830105) (lf 8265060179407863906358) (lf 2214830105) (lf 2214830105)) (node (lf 125908377247941) (lf 8560262109091584475156) (lf 125908377247941) (lf 125908377247941)) (lf 468429893160960036) (lf 8486258962213521129496))) (node (node (node (lf 11342651529) (lf 810733702887145500) (lf 11342651529) (lf 11342651529)) (node (lf 97318121808009) (lf 1035944470581657684) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448519) (lf 7969849220534656024624) (lf 14027448519) (lf 14027448519)) (lf 7449960551)) (node (node (lf 46732801122323) (lf 954855488033030184) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695672361) (lf 8559964864919107715080) (lf 62125695672361) (lf 62125695672361)) (lf 122609976631495) (lf 7986864223)) (node (node (lf 85232590957989897410068490) (lf 7896125296833490157620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 991273) (lf 7674521151578461880332) (lf 991273) (lf 991273)) (lf 123710025195735) (lf 3277151)) (node (node (lf 1008894837687255184) (lf 8634040096878999814198) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 7047012421) (lf 7453367393773962166294) (lf 7047012421) (lf 7047012421)) (lf 128108608643271) (lf 8412526029114077249560))) (node (node (node (lf 95118293082253) (lf 981870488727535644) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 1080981566367072342) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298487312) (lf 8781695110963702595632) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1974385)) (node (node (lf 14295670933) (lf 6715425585324827770924) (lf 14295670933) (lf 14295670933)) (node (lf 1080961229026328720) (lf 6494019600652427411464) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 5973401625) (lf 3260681)) (node (node (lf 17594132365324) (lf 8265105214304626065460) (lf 17594132365324) (lf 17594132365324)) (node (lf 102816283967642) (lf 8191237151226128269324) (lf 102816283967642) (lf 102816283967642)) (lf 53332287299617) (lf 819754091852234763)) (node (node (lf 125906229469349) (lf 8855491097756464660534) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094281) (lf 8560027928508030550048) (lf 7047094281) (lf 7047094281)) (lf 66527500755045) (lf 7822257240352062128152))) (node (node (node (lf 81605370723245044590002182) (lf 6715425583125804515368) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 1026943868396666976) (lf 26391299260428) (lf 26391299260428)) (node (lf 102157552558725185994768402) (lf 7674737355146901635140) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 132506789224625)) (node (node (lf 117659959279767) (lf 837764096744439852) (lf 117659959279767) (lf 117659959279767)) (node (lf 3557072917) (lf 8560172030501967134728) (lf 3557072917) (lf 3557072917)) (lf 123159866687700) (lf 3277079)) (node (node (lf 6375596059) (lf 8486529193584326639668) (lf 6375596059) (lf 6375596059)) (node (lf 860289795624386718) (lf 8560009907512451268628) (lf 860289795624386718) (lf 860289795624386718)) (lf 1859683) (lf 125352379449351)) (node (node (lf 127005875314855) (lf 8265096220299510841420) (lf 127005875314855) (lf 127005875314855)) (node (lf 128657491853515) (lf 8560226086891635212320) (lf 128657491853515) (lf 128657491853515)) (lf 8121032745) (lf 8634040080386325397528)))) (node (node (node (node (lf 1613965) (lf 8855193845887406506012) (lf 1613965) (lf 1613965)) (node (lf 2751766537) (lf 8855401042256591503444) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 7305793449980110340134) (lf 1695823) (lf 1695823)) (lf 129207851638955)) (node (node (lf 14026940557) (lf 8855256902879259574312) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 7453115184498247565320) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 8560262138778398425162) (lf 52232775720983) (lf 52232775720983)) (lf 8121147447)) (node (node (lf 7969714099905612644488) (lf 8412535051706494795828) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653868811560468630) (lf 6493920523659648335884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 999919527894007962) (lf 3178801)) (node (node (lf 87046200935750735069642768) (lf 918834387595395126) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125358554316997) (lf 7231844335302459260950) (lf 125358554316997) (lf 125358554316997)) (lf 127558718603428) (lf 7822194189957278826520))) (node (node (node (lf 221195) (lf 8264961085922410414108) (lf 221195) (lf 221195)) (node (lf 792726454291169416) (lf 8412697199984778100822) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 7969876242132420296752) (lf 14966972619) (lf 14966972619)) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 963862687287787560) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703057) (lf 7305631303900850290696) (lf 7583703057) (lf 7583703057)) (lf 8191327264458147414166) (lf 7919616062)) (node (node (lf 120409073901723) (lf 8486421107193269551156) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 7674566187574735667212) (lf 34638576050203) (lf 34638576050203)) (lf 123710025162911) (lf 3309935)) (node (node (lf 6644129827) (lf 8412697182392592056374) (lf 6644129827) (lf 6644129827)) (node (lf 5436399625) (lf 7674737329858134196246) (lf 5436399625) (lf 5436399625)) (lf 128108608413863) (lf 810731503863889944))) (node (node (node (lf 13758603405) (lf 8634103132980131954716) (lf 13758603405) (lf 13758603405)) (node (lf 128654538801323) (lf 1008926171352268890) (lf 128654538801323) (lf 128654538801323)) (node (lf 123709085556881) (lf 8560172060188781084734) (lf 123709085556881) (lf 123709085556881)) (lf 62129454063665)) (node (node (lf 47832447000599) (lf 8412526040109193527340) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 7674638242969750470664) (lf 3691421747) (lf 3691421747)) (lf 53332287332377) (lf 3293453)) (node (node (lf 720662262378037388) (lf 8855401024664405458996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516155) (lf 8191264172823892541452) (lf 516155) (lf 516155)) (lf 53332220182560) (lf 98964099989515)) (node (node (lf 15369347237) (lf 8855392020763685584954) (lf 15369347237) (lf 15369347237)) (node (lf 50033081294923) (lf 7969849211738563002400) (lf 50033081294923) (lf 50033081294923)) (lf 7584161895) (lf 8855355973274968883224))) (node (node (node (lf 1433759) (lf 7896017203845363302440) (lf 1433759) (lf 1433759)) (node (lf 792728653582860428) (lf 8855473108646722584676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 8560199085085080240196) (lf 1744981) (lf 1744981)) (lf 974931)) (node (node (lf 2214797335) (lf 8486457131592242069548) (lf 2214797335) (lf 2214797335)) (node (lf 12148162708) (lf 8191246156226359771144) (lf 12148162708) (lf 12148162708)) (lf 123159866671256) (lf 3244315)) (node (node (lf 10805829787) (lf 8634112153373526245428) (lf 10805829787) (lf 10805829787)) (node (lf 401441) (lf 8191147083631627206676) (lf 401441) (lf 401441)) (lf 7181459523) (lf 126451891093515)) (node (node (lf 126456052383911) (lf 8412679180088710447180) (lf 126456052383911) (lf 126456052383911)) (node (lf 44535388921869) (lf 8560289137286418513952) (lf 44535388921869) (lf 44535388921869)) (lf 132506789388457) (lf 8412697165899917639704))))) (node (node (node (node (node (lf 548875) (lf 8486529178191163850776) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 981896877006602316) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336164282380) (lf 7969786163542802956324) (lf 42336164282380) (lf 42336164282380)) (lf 1925227)) (node (node (lf 1140957193) (lf 8633886966795087544360) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1053968764695822438) (lf 1433647) (lf 1433647)) (node (lf 48384216547348) (lf 8560262135479863541828) (lf 48384216547348) (lf 48384216547348)) (lf 64877763379250)) (node (node (lf 1677893641) (lf 981879284820557868) (lf 1677893641) (lf 1677893641)) (node (lf 4228309015) (lf 8560226073697495678984) (lf 4228309015) (lf 4228309015)) (lf 51683154083914) (lf 3195173)) (node (node (lf 12819095707) (lf 1080962874669400116) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 8191237155624174780436) (lf 5033746499) (lf 5033746499)) (lf 128658297356515) (lf 8633778871607937433624))) (node (node (node (lf 73735) (lf 7527082315773431414812) (lf 73735) (lf 73735)) (node (lf 7046766601) (lf 8486511196778003169364) (lf 7046766601) (lf 7046766601)) (node (lf 5302214727) (lf 7969786166841337839658) (lf 5302214727) (lf 5302214727)) (lf 1071985919098699946)) (node (node (lf 14027071633) (lf 8412634124301227360296) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 5903633718300100444168) (lf 12819226795) (lf 12819226795)) (node (lf 4353854988144777674774) (lf 8560289168072744091736) (lf 4353854988144777674774) (lf 4353854988144777674774)) (lf 7986667575)) (node (node (lf 1269787) (lf 7896044232040197341236) (lf 1269787) (lf 1269787)) (node (lf 450585) (lf 7674512144379207122956) (lf 450585) (lf 450585)) (lf 6510338135) (lf 3227975)) (node (node (lf 123705863938201) (lf 8486457137089800208438) (lf 123705863938201) (lf 123705863938201)) (node (lf 14362984647) (lf 8560081966206000955414) (lf 14362984647) (lf 14362984647)) (lf 61029942616135) (lf 6715425574329711493144))) (node (node (node (lf 42334217707533) (lf 918820093944234012) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044931881915941000) (lf 1008923972329013334) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125297862) (lf 7674755358550294872112) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 131407411994831)) (node (node (lf 117108525703317) (lf 8855464068462118993960) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390276241) (lf 6272631650169745866760) (lf 97318390276241) (lf 97318390276241)) (lf 1777753) (lf 3187075)) (node (node (lf 18143888236565) (lf 8265096207105371308084) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 7969759128750899150860) (lf 105015911276715) (lf 105015911276715)) (lf 1008928926708973726) (lf 756688302966505483)) (node (node (lf 55528894341157) (lf 1008906380142968886) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094341) (lf 7674566195271317061658) (lf 7047094341) (lf 7047094341)) (lf 9076870068535266394278) (lf 8043600154838469885976))) (node (node (node (lf 385041) (lf 1080949680529866780) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1035947769116541018) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 8781541996272953114686) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16175194345)) (node (node (lf 100615985504407) (lf 6863008545114027376684) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 7969849198544423469064) (lf 12282405043) (lf 12282405043)) (lf 6510288921) (lf 3293455)) (node (node (lf 1302559) (lf 8634058110177997701172) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 8560289126291302236172) (lf 105015911309487) (lf 105015911309487)) (lf 123710025113761) (lf 116556286296071)) (node (node (lf 88858040197222780681601030) (lf 8486529196882861523002) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 8191237162221244547104) (lf 120410416455883) (lf 120410416455883)) (lf 7584161893) (lf 8412670144302153367576)))) (node (node (node (node (lf 9518817198302440800262) (lf 1053925883742339096) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 57727649128487) (lf 1026932873280389196) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713566560397) (lf 8560226089090658467876) (lf 112713566560397) (lf 112713566560397)) (lf 60480320978986)) (node (node (lf 3288473609) (lf 7527091329569755938856) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 5682227753418909384712) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708356) (lf 8191291226307494019142) (lf 118761551708356) (lf 118761551708356)) (lf 1859795)) (node (node (lf 5972893705) (lf 1053936878858616876) (lf 5972893705) (lf 5972893705)) (node (lf 105015642841239) (lf 8781695088973470040072) (lf 105015642841239) (lf 105015642841239)) (lf 122610245066907) (lf 3227943)) (node (node (lf 14966841503) (lf 8486340043499488362550) (lf 14966841503) (lf 14966841503)) (node (lf 6778626117) (lf 7969930269934786052116) (lf 6778626117) (lf 6778626117)) (lf 57731139018789) (lf 6715371531134182948888))) (node (node (node (lf 1122313) (lf 8412526031313100505116) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 8855464092651374805076) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 8781559999676346351658) (lf 7449731143) (lf 7449731143)) (lf 7584211047)) (node (node (lf 1812111379) (lf 8265096200508301541416) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 7674521149379438624776) (lf 16040583343) (lf 16040583343)) (lf 122610110881943) (lf 8121147497)) (node (node (lf 50031738740763) (lf 8855274923874838855732) (lf 50031738740763) (lf 50031738740763)) (node (lf 991285) (lf 8781316788803793485836) (lf 991285) (lf 991285)) (lf 6376087631) (lf 3195211)) (node (node (lf 1008894837821505688) (lf 8265105215404137693238) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 126458200178887) (lf 7969849206241004863510) (lf 126458200178887) (lf 126458200178887)) (lf 4353927054535982596166) (lf 7896017195049270280216))) (node (node (node (lf 9887797121270329483274) (lf 954848890963263516) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 90068884478223274941366282) (lf 1035945570093285462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 8560226095687728234544) (lf 62128917192781) (lf 62128917192781)) (lf 1080995317913600174)) (node (node (lf 12147990677) (lf 8855491090059883266088) (lf 12147990677) (lf 12147990677)) (node (lf 797232803100295312) (lf 7305658325498614562824) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510288983) (lf 3350935)) (node (node (lf 17594132414484) (lf 8855392017465150701620) (lf 17594132414484) (lf 17594132414484)) (node (lf 104466155454634) (lf 7969786150348663422988) (lf 104466155454634) (lf 104466155454634)) (lf 53332690018385) (lf 1035920280117379083)) (node (node (lf 11611218085) (lf 1026920778652483638) (lf 11611218085) (lf 11611218085)) (node (lf 7046995977) (lf 8191264180520473935898) (lf 7046995977) (lf 7046995977)) (lf 9076870067985174806694) (lf 8633895965198249279512))) (node (node (node (lf 385055) (lf 8412490009113151242280) (lf 385055) (lf 385055)) (node (lf 26391299309604) (lf 8486529217773582450784) (lf 26391299309604) (lf 26391299309604)) (node (lf 5839167571) (lf 8560262132181328658494) (lf 5839167571) (lf 5839167571)) (lf 132507191877809)) (node (node (lf 100066162573463) (lf 8412535047308448284716) (lf 100066162573463) (lf 100066162573463)) (node (lf 1482805) (lf 7674728314962298044424) (lf 1482805) (lf 1482805)) (lf 119311441764505) (lf 3162391)) (node (node (lf 6375612447) (lf 8634085131775761973300) (lf 6375612447) (lf 6375612447)) (node (lf 105015844192414) (lf 7305631310497920057364) (lf 105015844192414) (lf 105015844192414)) (lf 15101272225) (lf 123153356161031)) (node (node (lf 88859811120685952352403462) (lf 1053944575440011322) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860593524939) (lf 8781541979780278698016) (lf 119860593524939) (lf 119860593524939)) (lf 7047258153) (lf 954846691940007960)))) (node (node (node (node (lf 1613961) (lf 8264898035527627112476) (lf 1613961) (lf 1613961)) (node (lf 3288670245) (lf 8265105231896812109908) (lf 3288670245) (lf 3288670245)) (node (lf 114362968260748) (lf 7231979452087373643814) (lf 114362968260748) (lf 114362968260748)) (lf 131407411962059)) (node (node (lf 5436219409) (lf 8264961092519480180776) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 6493884492663606050824) (lf 4228243495) (lf 4228243495)) (node (lf 118761551593620) (lf 8781650087062056714310) (lf 118761551593620) (lf 118761551593620)) (lf 991351)) (node (node (lf 119307280490633) (lf 7896026217641687826484) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220161174) (lf 6051198665889813790732) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 122060489244826) (lf 3195179)) (node (node (lf 6509830173) (lf 8412634131997808754742) (lf 6509830173) (lf 6509830173)) (node (lf 14295867589) (lf 8781623037976501747732) (lf 14295867589) (lf 14295867589)) (lf 55531914428452) (lf 756688308335345688))) (node (node (node (lf 92919001391241) (lf 6863008536317934354460) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289445) (lf 8855491114249139077204) (lf 128104984289445) (lf 128104984289445)) (node (lf 14966989007) (lf 8560145030894435418160) (lf 14966989007) (lf 14966989007)) (lf 7449960527)) (node (node (lf 29139004497941) (lf 8043744278822639026216) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288702993) (lf 5903651732698609958920) (lf 3288702993) (lf 3288702993)) (lf 118211661586583) (lf 7449862207)) (node (node (lf 102815008792731) (lf 8043699249423435006004) (lf 102815008792731) (lf 102815008792731)) (node (lf 991257) (lf 7305604284502109274124) (lf 991257) (lf 991257)) (lf 123710025195727) (lf 3318163)) (node (node (lf 2617548835) (lf 8855401025763917086774) (lf 2617548835) (lf 2617548835)) (node (lf 4765294601) (lf 7674728322658879438870) (lf 4765294601) (lf 4765294601)) (lf 131407277777095) (lf 8486313005409049673752))) (node (node (node (lf 112710479126669) (lf 8412724189696705167388) (lf 112710479126669) (lf 112710479126669)) (node (lf 129205167038635) (lf 8412724223781565628506) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573325) (lf 7305793463174249873470) (lf 123709085573325) (lf 123709085573325)) (lf 62129856913489)) (node (node (lf 954862087519273109) (lf 7822230229749414133804) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1080961229026295952) (lf 7010555456314998652936) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 66526426882073) (lf 3293449)) (node (node (lf 88521223397525) (lf 8412679166894570913844) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 8560172032700990390284) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332622901328) (lf 963869282075574279)) (node (node (lf 15369314469) (lf 1053942376416755766) (lf 15369314469) (lf 15369314469)) (node (lf 7047159817) (lf 8560081971703559094304) (lf 7047159817) (lf 7047159817)) (lf 7047274597) (lf 837753101628162072))) (node (node (node (lf 1302673) (lf 6862999535715749363752) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 1035951067651424352) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 7969885260326791331908) (lf 14430150867) (lf 14430150867)) (lf 16174948529)) (node (node (lf 1253401) (lf 918828890037256236) (lf 1253401) (lf 1253401)) (node (lf 29140413874196) (lf 8781532959386884407304) (lf 29140413874196) (lf 29140413874196)) (lf 1008925627905638552) (lf 3293463)) (node (node (lf 4228112407) (lf 8634103146174271488052) (lf 4228112407) (lf 4228112407)) (node (lf 516145) (lf 8191093040436098662420) (lf 516145) (lf 516145)) (lf 6913040483) (lf 125352379449355)) (node (node (lf 127005875364007) (lf 8486457149184428113996) (lf 127005875364007) (lf 127005875364007)) (node (lf 128657491869899) (lf 8191327234213792120864) (lf 128657491869899) (lf 128657491869899)) (lf 132506789404901) (lf 8855401009271242670104)))) (node (node (node (node (lf 1351829) (lf 756690507358601244) (lf 1351829) (lf 1351829)) (node (lf 7046766629) (lf 963886876543598676) (lf 7046766629) (lf 7046766629)) (node (lf 5436465227) (lf 7674728331454972461094) (lf 5436465227) (lf 5436465227)) (lf 130857656139978)) (node (node (lf 10805715081) (lf 819747499211669544) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 7674476113383164837896) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 8560289160376162697290) (lf 48934106488855) (lf 48934106488855)) (lf 974951)) (node (node (lf 972865490711134356) (lf 8486322028001467220020) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 450613) (lf 7010429357724455305228) (lf 450613) (lf 450613)) (lf 1826911) (lf 3211569)) (node (node (lf 88521357631641) (lf 7896161326730020814902) (lf 88521357631641) (lf 88521357631641)) (node (lf 1630279) (lf 7969714098252183502870) (lf 1630279) (lf 1630279)) (lf 1044961022799544484) (lf 7895981166252251250712))) (node (node (node (lf 352267) (lf 8412535038512355262492) (lf 352267) (lf 352267)) (node (lf 1044931881915957412) (lf 8855419057754612645974) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16040714443) (lf 8560172052492199690288) (lf 16040714443) (lf 16040714443)) (lf 132507192090831)) (node (node (lf 10182981046451145187346) (lf 8265123222106065813544) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 91882494582086001678942224) (lf 7674566185375712411656) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 9076798002144061571222) (lf 7382745150)) (node (node (lf 102265185861787) (lf 8633995059783214399540) (lf 102265185861787) (lf 102265185861787)) (node (lf 34088820293674) (lf 8560009903114404757516) (lf 34088820293674) (lf 34088820293674)) (lf 122610245099727) (lf 3342703)) (node (node (lf 1351717) (lf 981884782378696758) (lf 1351717) (lf 1351717)) (node (lf 7047159879) (lf 7674755344256643710998) (lf 7047159879) (lf 7047159879)) (lf 127008828350631) (lf 6863008534118911098904))) (node (node (node (lf 13758734477) (lf 1026906485001322524) (lf 13758734477) (lf 13758734477)) (node (lf 1053944579064430763) (lf 8486529214475047567450) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132505178579089) (lf 7674737351848366751806) (lf 132505178579089) (lf 132505178579089)) (lf 62129789796432)) (node (node (lf 84022336846697872777953286) (lf 8486313016404165951532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 7969786148149640167432) (lf 3959857203) (lf 3959857203)) (lf 8120901717) (lf 3162383)) (node (node (lf 87971467575444) (lf 963869284357554228) (lf 87971467575444) (lf 87971467575444)) (node (lf 516151) (lf 7969930265536739541004) (lf 516151) (lf 516151)) (lf 123710025179345) (lf 1035927976698888203)) (node (node (lf 15369412773) (lf 954865383637680186) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 8191210140623480274976) (lf 58829979623499) (lf 58829979623499)) (lf 62129454243881) (lf 918817894920978456))) (node (node (node (lf 1695903) (lf 8043591156435308150824) (lf 1695903) (lf 1695903)) (node (lf 96768634470564) (lf 1035953266674679908) (lf 96768634470564) (lf 96768634470564)) (node (lf 48933972369477) (lf 7969930296323065118788) (lf 48933972369477) (lf 48933972369477)) (lf 974899)) (node (node (lf 48930482233367) (lf 8634031084182186917932) (lf 48930482233367) (lf 48930482233367)) (node (lf 99517749035156) (lf 8560181037701221892104) (lf 99517749035156) (lf 99517749035156)) (lf 1794139) (lf 3277083)) (node (node (lf 10805829783) (lf 8855473082258443518004) (lf 10805829783) (lf 10805829783)) (node (lf 4161142816) (lf 8560081965106489327636) (lf 4161142816) (lf 4161142816)) (lf 7181459491) (lf 6641530511643681980440)) (node (node (lf 126456052433063) (lf 8855401037858544992332) (lf 126456052433063) (lf 126456052433063)) (node (lf 42336231399437) (lf 8781650066171335786528) (lf 42336231399437) (lf 42336231399437)) (lf 131957033582820) (lf 981868289704280088))))) (node (node (node (node (node (lf 286739) (lf 8855464059666025971736) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 8634085144969901506636) (lf 57727112241189) (lf 57727112241189)) (node (lf 43985633050636) (lf 8560081973902582349860) (lf 43985633050636) (lf 43985633050636)) (lf 61030076801099)) (node (node (lf 2214731789) (lf 8855247895680004816936) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1080990362460094566) (lf 3288719403) (lf 3288719403)) (node (lf 46734747664404) (lf 8560289157077627813956) (lf 46734747664404) (lf 46734747664404)) (lf 2023651)) (node (node (lf 2214797321) (lf 1008900882584829996) (lf 2214797321) (lf 2214797321)) (node (lf 3691307031) (lf 8191327221019652587528) (lf 3691307031) (lf 3691307031)) (lf 51683154083866) (lf 3227941)) (node (node (lf 14966579355) (lf 7822257256844736544822) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8560172037099036901396) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 8855139800492854706200))) (node (node (node (lf 188423) (lf 7822230220953321111580) (lf 188423) (lf 188423)) (node (lf 3837138962656239321096) (lf 8634085149367948017748) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 6375989323) (lf 8560081977201117233194) (lf 6375989323) (lf 6375989323)) (lf 1957999)) (node (node (lf 14027202705) (lf 8855355982071061905448) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 7010438362724686807048) (lf 16040452267) (lf 16040452267)) (node (lf 4353854987594686316566) (lf 8781695132953935151192) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 16577781975)) (node (node (lf 50029859676187) (lf 8412553066105004310580) (lf 50029859676187) (lf 50029859676187)) (node (lf 991287) (lf 7969660049559096819724) (lf 991287) (lf 991287)) (lf 6510338127) (lf 3260743)) (node (node (lf 123705863938193) (lf 8634031089679745056822) (lf 123705863938193) (lf 123705863938193)) (node (lf 15436726471) (lf 7231979443291280621590) (lf 15436726471) (lf 15436726471)) (lf 61029942616103) (lf 6862999526919656341528))) (node (node (node (lf 42334217805837) (lf 8265096193911231774748) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 8486529212276024311894) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8560199074089963962416) (lf 1712209) (lf 1712209)) (lf 131407411994799)) (node (node (lf 12147957909) (lf 1026913082071089192) (lf 12147957909) (lf 12147957909)) (node (lf 132503030833321) (lf 6493992579054663139336) (lf 132503030833321) (lf 132503030833321)) (lf 53332287348821) (lf 3195139)) (node (node (lf 18143888236557) (lf 8412670159695316156468) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 8191120057635816423436) (lf 105015911276699) (lf 105015911276699)) (lf 1008928926708908190) (lf 1035911484024225803)) (node (node (lf 10773132750418941878306) (lf 8486529194683838267446) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5436383241) (lf 8191120065332397817882) (lf 5436383241) (lf 5436383241)) (lf 8781695141208057757862) (lf 8264961083723387158552))) (node (node (node (lf 647185) (lf 6641602578033813061672) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8855491117547673960538) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 7969930293024530235454) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507192074449)) (node (node (lf 118208171548823) (lf 7822239236948668891180) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550840499) (lf 8560145008904202862600) (lf 12550840499) (lf 12550840499)) (lf 66526963769369) (lf 3326223)) (node (node (lf 2214846491) (lf 981883682867068980) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 7305604288900155785236) (lf 105015911309471) (lf 105015911309471)) (lf 15101321377) (lf 1035945568885194763)) (node (node (lf 88859811084653856798556166) (lf 8634103149472806371386) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 8560172043696106668064) (lf 129206509478091) (lf 129206509478091)) (lf 62129454227497) (lf 8486457120597125791768)))) (node (node (node (node (lf 1155209) (lf 1080947481506611224) (lf 1155209) (lf 1155209)) (node (lf 2751782921) (lf 1035940072535146572) (lf 2751782921) (lf 2751782921)) (node (lf 114362968260804) (lf 8560262117887677497380) (lf 114362968260804) (lf 114362968260804)) (lf 60480320782378)) (node (node (lf 5435957257) (lf 7822239234749645635624) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 5903588682303826657288) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708308) (lf 8560226107782356140102) (lf 118761551708308) (lf 118761551708308)) (lf 1859763)) (node (node (lf 88520954929289) (lf 1080958476622889004) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 5534689831825006821388) (lf 105015642742935) (lf 105015642742935)) (lf 122610245001371) (lf 3260711)) (node (node (lf 8191210140627843104918) (lf 837769594302578742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6778691653) (lf 8191291198819703324692) (lf 6778691653) (lf 6778691653)) (lf 57181383442500) (lf 8264898033328603856920))) (node (node (node (lf 2751602697) (lf 8486313007608072929308) (lf 2751602697) (lf 2751602697)) (node (lf 128104984289447) (lf 1026937271326900308) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449862223) (lf 8191291210914331230250) (lf 7449862223) (lf 7449862223)) (lf 7584211023)) (node (node (lf 1812127763) (lf 8412670153098246389800) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 7969669054559328321544) (lf 1450033) (lf 1450033)) (lf 135804250415303) (lf 8121032793)) (node (node (lf 85231410240267290920763402) (lf 837768494790950964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606745) (lf 7231799293808627335180) (lf 8120606745) (lf 8120606745)) (lf 6376087583) (lf 3342673)) (node (node (lf 1008894837821505680) (lf 8412679167994082541622) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436399685) (lf 8191210135125922136086) (lf 5436399685) (lf 5436399685)) (lf 4353927054535982596134) (lf 8043591147639215128600))) (node (node (node (lf 11611021453) (lf 8634040082585348653084) (lf 11611021453) (lf 11611021453)) (node (lf 90068884532267569981440010) (lf 8855491115348650704982) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395921) (lf 8560262124484747264048) (lf 53331750395921) (lf 53331750395921)) (lf 1080995317645164718)) (node (node (lf 14295474325) (lf 1053934679835361320) (lf 14295474325) (lf 14295474325)) (node (lf 1080961229026328744) (lf 7674593206973476683784) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 66526963769431) (lf 3178761)) (node (node (lf 17594132414476) (lf 954862085102796852) (lf 17594132414476) (lf 17594132414476)) (node (lf 104466155454618) (lf 8560081960708442816524) (lf 104466155454618) (lf 104466155454618)) (lf 53332690018337) (lf 92367030124555)) (node (node (lf 125905692598437) (lf 8634112154473037873206) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159889) (lf 8191291202118238208026) (lf 7047159889) (lf 7047159889)) (lf 1908841) (lf 8855256894083166552088))) (node (node (node (lf 647199) (lf 8855211866882985787432) (lf 647199) (lf 647199)) (node (lf 26391299309580) (lf 8634103170363527299168) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 8781623061066245931070) (lf 6107603027) (lf 6107603027)) (lf 16175145169)) (node (node (lf 117658348617879) (lf 8633895976193365557292) (lf 117658348617879) (lf 117658348617879)) (node (lf 3557187621) (lf 7969876220142187741192) (lf 3557187621) (lf 3557187621)) (lf 123709622509721) (lf 3211543)) (node (node (lf 2080595991) (lf 8855446060660679245876) (lf 2080595991) (lf 2080595991)) (node (lf 105015844126878) (lf 7674566191972782178324) (lf 105015844126878) (lf 105015844126878)) (lf 15101206689) (lf 123153356161035)) (node (node (lf 100617059377319) (lf 1080966173204283450) (lf 100617059377319) (lf 100617059377319)) (node (lf 128656686547147) (lf 7969930276531855818784) (lf 128656686547147) (lf 128656686547147)) (lf 8121098345) (lf 8043744270026546003992)))) (node (node (node (node (lf 1220749) (lf 8486258964412544385052) (lf 1220749) (lf 1220749)) (node (lf 26940786647049) (lf 8412679184486756958292) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713499443340) (lf 7674701309857208188966) (lf 112713499443340) (lf 112713499443340)) (lf 131407411962027)) (node (node (lf 10805715085) (lf 8412535045109425029160) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 7231754255613330292744) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8781695123058330501190) (lf 1761367) (lf 1761367)) (lf 8121147495)) (node (node (lf 119307817394313) (lf 8043600170231632674868) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 6124985642184786214924) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 122060489179290) (lf 3244331)) (node (node (lf 2214797329) (lf 8486421108292781178934) (lf 2214797329) (lf 2214797329)) (node (lf 15369609413) (lf 8560289130689348747284) (lf 15369609413) (lf 15369609413)) (lf 57181383196708) (lf 6641602569237720039448))) (node (node (node (lf 92369178460297) (lf 7527091322972686172188) (lf 92369178460297) (lf 92369178460297)) (node (lf 128104447385737) (lf 1053958869091172436) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040730831) (lf 7305793455477668479024) (lf 16040730831) (lf 16040730831)) (lf 7449960495)) (node (node (lf 46731190542357) (lf 8265105207707556298792) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703085) (lf 7010483398720960593928) (lf 7583703085) (lf 7583703085)) (lf 122609976533143) (lf 7919747166)) (node (node (lf 120407194837147) (lf 8265060178308352278580) (lf 120407194837147) (lf 120407194837147)) (node (lf 11511308763640348606488) (lf 7674539165976971395084) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 123710025195679) (lf 3342687)) (node (node (lf 2885984291) (lf 963870383869182006) (lf 2885984291) (lf 2885984291)) (node (lf 5973352519) (lf 8191237156723686408214) (lf 5973352519) (lf 5973352519)) (lf 131407277777063) (lf 8633886957998994522136))) (node (node (node (lf 112711552868493) (lf 8634085118581622439964) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 8634085152666482901082) (lf 129205167055019) (lf 129205167055019)) (node (lf 132505178595533) (lf 7674728344649111994430) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913457)) (node (node (lf 1237015) (lf 7896017206044386557996) (lf 1237015) (lf 1237015)) (node (lf 1080961228892078224) (lf 7231916385199915925512) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510288981) (lf 3178765)) (node (node (lf 88521223397517) (lf 8486466143189543338036) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 7969885229540465754124) (lf 1564735) (lf 1564735)) (lf 53332622901280) (lf 1035926877187244043)) (node (node (lf 12148121765) (lf 1080963974181027894) (lf 12148121765) (lf 12148121765)) (node (lf 468422745127436356) (lf 8781442900588476366880) (lf 468422745127436356) (lf 468422745127436356)) (lf 57731273498665) (lf 7822338305145354944536))) (node (node (node (lf 1433745) (lf 7527082322370501181480) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 1053965466160939104) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 8191246189211708604484) (lf 14698586323) (lf 14698586323)) (lf 1085498367650955440)) (node (node (lf 18143619768341) (lf 7896161321232462676012) (lf 18143619768341) (lf 18143619768341)) (node (lf 99517816152213) (lf 7674737322161552801800) (lf 99517816152213) (lf 99517816152213)) (lf 119311374647448) (lf 3326231)) (node (node (lf 6375596055) (lf 8855464075059188760628) (lf 6375596055) (lf 6375596055)) (node (lf 516129) (lf 8560027921910960783380) (lf 516129) (lf 516129)) (lf 7181475939) (lf 1080990361923141643)) (node (node (lf 100067236446375) (lf 8855392030659290234956) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679437) (lf 8560262115688654241824) (lf 1679437) (lf 1679437)) (lf 128108608659625) (lf 963853891194765336)))) (node (node (node (node (lf 1613973) (lf 6641602571436743295004) (lf 1613973) (lf 1613973)) (node (lf 57727112224777) (lf 8412697198885266473044) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 7674737338654227218470) (lf 5436465223) (lf 5436465223)) (lf 130857656139946)) (node (node (lf 11879456905) (lf 8633913988392851816488) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 5682263782215928414216) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 8560262142076933308496) (lf 52232641372183) (lf 52232641372183)) (lf 974935)) (node (node (lf 972861642219094152) (lf 8633895980591412068404) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691421721) (lf 7231790286609372577804) (lf 3691421721) (lf 3691421721)) (lf 53332690034775) (lf 3211577)) (node (node (lf 123705863954589) (lf 8043735279319965663286) (lf 123705863954589) (lf 123705863954589)) (node (lf 6912925767) (lf 8191075027137100775446) (lf 6912925767) (lf 6912925767)) (lf 125909249589412) (lf 8633850929201975492632))) (node (node (node (lf 614411) (lf 8633895967397272535068) (lf 614411) (lf 614411)) (node (lf 8560081976655523119240) (lf 981902374564741206) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972615) (lf 7674737344151785357360) (lf 14966972615) (lf 14966972615)) (lf 132507192090799)) (node (node (lf 10182981059645553180693) (lf 981877085797302312) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 97318524526761) (lf 7969714090555602108424) (lf 97318524526761) (lf 97318524526761)) (lf 9076770979996205891734) (lf 1974497)) (node (node (lf 119857371906203) (lf 918833288083767348) (lf 119857371906203) (lf 119857371906203)) (node (lf 34088820293658) (lf 7305649320498383061004) (lf 34088820293658) (lf 34088820293658)) (lf 122610245099679) (lf 3252619)) (node (node (lf 29140078370853) (lf 8412724203990356328502) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 8191291199919214952470) (lf 5973270537) (lf 5973270537)) (lf 131407143297191) (lf 7527091320773662916632))) (node (node (node (lf 112711552966797) (lf 1035913684256079900) (lf 112711552966797) (lf 112711552966797)) (node (lf 128655344107691) (lf 8634103167064992415834) (lf 128655344107691) (lf 128655344107691)) (node (lf 132506252353681) (lf 7969885257028256448574) (lf 132506252353681) (lf 132506252353681)) (lf 62129789796400)) (node (node (lf 84023517438318590189256710) (lf 8633886968994110799916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 7231979435594699227144) (lf 3557187619) (lf 3557187619)) (lf 5973385241) (lf 3211535)) (node (node (lf 87971467575436) (lf 8265123228703135580212) (lf 87971467575436) (lf 87971467575436)) (node (lf 516143) (lf 8191291194421656813580) (lf 516143) (lf 516143)) (lf 15101321433) (lf 100063611633675)) (node (node (lf 1026919682631073957) (lf 963872582892437562) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99739700883462732043010058) (lf 7305793446681575456800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8121032807) (lf 7896161310237346398232))) (node (node (node (lf 1695919) (lf 8264952085320225423400) (lf 1695919) (lf 1695919)) (node (lf 96768634470540) (lf 8855491123045232099428) (lf 96768634470540) (lf 96768634470540)) (node (lf 46734814781461) (lf 8191291225207982391364) (lf 46734814781461) (lf 46734814781461)) (lf 811091)) (node (node (lf 1677910025) (lf 8855392013067104190508) (lf 1677910025) (lf 1677910025)) (node (lf 12148048020) (lf 7674755336560062316552) (lf 12148048020) (lf 12148048020)) (lf 52232909905995) (lf 3178785)) (node (node (lf 12819112095) (lf 1035926878395613236) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 7231979442191768993812) (lf 4765294659) (lf 4765294659)) (lf 15504023779) (lf 6715317487938654404632)) (node (node (lf 1384489) (lf 963882478497087564) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8781695102167609573408) (lf 44535388872717) (lf 44535388872717)) (lf 128108541542568) (lf 8412724187497681911832))))))
set_option maxRecDepth 524288 in
private def p31204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c30e4dc98a7a11e42894dc7830604f26e2c50d027d0b4611a82d09b870c1406e4dc188f214cc28942bd84ca06dc15e4dbf853e0b4a698c03d052234c26dec475091936ee0bf836e9b7306d4697870903c936de17282f89ae3029c6b84db5831202026d9c18b01d936c618380dc9b5f194c31c4dad8b0216626a2c28f037200f40148d4b0dca1c3438c8d449b571afc16a4da98526352a6d3c07f08c536962b281ae9b470dbc6d0c37105d20d4a66cc29f031a360a380c18d19b11b6631e80808337066c02586d90e01364e2218d9299b30ab466c4d9f8de607aa6cec4350a911c0e381819a9b370c1c69a4d9985ba0cf26cbc3ff0095365625583a499d70a242d3865719d6079a6c9c2ad0c9d0da618083689b231b6c0244d4583ca35141274d7788820e9a6bac44101010af614382bd04993516180833906d1041608280308e2f00c46968d348e0f0ab41b841c7838e1c1c38b4d39814a118a695c44b080134a607c8d3499db03bc18cc6ab06250c46188868b0631339e0148d288e8700a469c474182d234aa25dc4bb0979092e01e824a8e7f109c6a2473d8b9e33b207bc16901ed1cee0b48d768e2305a4388473987a2339a018c025006104be01d812e83cb00a40f2404d80720132126c03d049904c601d8130826700ec0994049807201221f0c03f07c10e8601583a083d300a40f441ed805207b20f3c02903cd07ae01481ea81c7009c07140df804e037a070c02701c1037601380dc87bf00fc1ef43e3807e0f8a025c03900951cde2268400849f00f412744738e7e11ca383c73f0e0d1bae39f86ea8e6b1d046ba46c38e821b0a391c7230e791cce39187368e5f1c8c39747318e6a1cea390c7350e411c1639c87328d8f1d0c36346c98e861c12239c73108e50036364800c8d8f1b1c00646c38d860032693c0291a4d34d605780271a69363e0d286c09b1b16043114d8b82fa043c0764d6982e200a41848d689b1315ac23346e384161b8a6b9c5470a921c7623c85188dc702346b946dd860e1b52362c091007e1c742a986c50db903de05580f701b9140e281868480e71b8c039471d883a1c726c3c0a71b0b10cc0404d83814e20d621a80808de30d7441a46e1804a01cc01286dd0dc21d0439f86cf0de200c406e81ff060207da69ccd3900e5349e1478d269b03029c6bf472d8e861cb26bfc29b010135f616480809a7701cc69d80de9af70a740404d7986121b526bbc02501f2037a6bac6dd00e534a669481e69ae703fc36a488b86b6222a6b8c67305a934be012820500611c4607c808b04160a2436ac0250daa1cd438881e5000e34ba36ac0250daa00c269ccd3903d50b4633982d08dff003403986ff0d8d1c6639a87189adf062c6b6c4ad01dd1cae391872a8dbf1b7c0394d31867601cc698812e9ad701d41664d69815e0372125c33b0495359e2388d658a3e141a6b1c29f06dd358601e824a909705ec0b146db8e321cd436d46cd8d9a1cba3c2c785016a02e442547858fd202ec3c24d5f853a07da372c6e500e535760f983129ab70cb44f64d598d3e355e29286ba9aab06141b94d5385c60d8c19f4d51886e0202386c73f0e191c0e38186d18e7e1b426a7c02700e634ec071471d812a01ca38ac0a50ad606c215ec7150e3a0af236cc7430db11c6e38d82bc9a9b1d0c38a4d399a721c326a3c0291a8d1b9e007801102c11b3603986cd0dcd352e37080728e4b1cfc3924d498e221cd43944d478372079a6a2c385093e0e826a1c027011a08846a0c0ff1a491c763a1871c9a7f10c40404d3d9a7601ca69bcd3700e534ee3788d398e7e1b8269bc6e319c60372376c7410dd934ae013808b01f2349601880731a4a1b3a37ec7390df91c2669587089a6b05bc06e4d338e821c2237cc7430df134c637c86ff8e861b7a362c6c50dfe066a379c6f30e721c3a697c0dd006234b63768d2b8e821b3a374c7430dd11b2e36587109a531c4403986cb0dc9349e0dc81e48e3701cc38d8d258e821b72691c2a903f1348634a86b886db111c207436b86da01ec1b54d1f89c634762f786b09a3703a418b4d198d2e177c3584d178256053268ac6950d75344e0618d0e9a231a8c1cf84a09a1f0b9417d4d0d8d421aea685c2e705f5342623a84ed1a0f03142474d0585ce032c17d4d0381460b32680c25b06a133fe153825a99fb0a9412c4cfb8546096a67cc393081d11a61f4840e88c3118403c846899ef132467ac46d090533ce1a7835319e30a9412d4cef88720fd2676cced16020ee457c4ced99ce2c141de8af699d70af438487410e3533a603a80790a8d339e1e783b715f933963938ce38e721bca2dcc3a70b6616e43494ce185ce0be225dc6a70976337e21c83a699bb10e41d24cdb88760fd266cc4430101335e343868d0979150e0c0854299ab107422941b38a4215620d6c1b300ea06b2669c07b035d334605182d2999f0a843274ccd88720fb2260c4c10d1212ea2a2c1d30b4115062a2807d0a81332e21983a6999310c41f64cc788660e92662c3dd0a09330e1ee860e99831a4434481f3062d32fe1ee850a997b033417d4cbb8b7e32da65cc2b70cc50d661718359067932de15181fc996b147c659c4710a090f5e266844907ad32c626884e3135932be1938333112a133c4484cad864e0ccc44d4cab856e09b2654c44b08a228221ebc39f07ad) (ReplayFast.packedGroup 6 0xb6c3424ef98b563be2799c3af16053cc6237848295ff06d457f4d3b82d2024469d4d619ac21c647434f2f86023552672cce507413cb60bb8f2b893e037a63ccc79078e0f346474c7998e60f4c63c4f298296021c02546fb8d560c6a05ec14901791bae37586fa8337052c0cd4f278b323c9634684929e4713ec27c8abd88ea124a55dcab9157a0ebc55d4aad875e2ab2785c3b91e153c8618487108e0703e438180308d9b1b342294f1f8c5a16b278ec62d06ba39e278dc08d04160a2469243bd877a0f245744f199e3231d41ea8c789e330f2c1e68c909e2f0ed41e083bf19093c561df83bb0782327a789c1b919cd351e1478d469b7308146dc4e8f8d563a3a788cafd07622bca57fc2011e012a7657f83fd15392f8609c8efc97bf2f7c1dd8be09e1f2fc41dd8bea9e1b3c341e883d319213c3664583d5191d1c9e393872519c6352c00080de9e170ecc5764f098afe166a5e1c68d0d0e12fa59cc6030c0215fc2cf45cb852a35e22e3c5cb0d0e171a59acb351786052459c4b358296051459a4e818dda037255ac3e90c392a8602f8418953f0d6c68a4a8f82de3a02546ca8d15422a2c0a38a9e951b2a34547814915692a360a5814515192a960e285968207040c55240e383da1bcc0714f0784ea0b32782c1d90e9b1d3417c4f03847200da780c28919cd1b7607f86dc9dff098477ec2e9069d3bee0da8ef9852e079a77bc5bb1d091df63c4832d0ef93bd603e8079022206c2779c07900ee1942778c0ad029204c2286c50d028102be0b780af01c53bbe14781ec9ddb0a7413b825a9b930f946e44ea59d4a18e2775c331065622223e7c3350f9d3ba621e861507dd3b9e23c867d0a2a049419f4ee58d2e1ac2771c4750d561a4a770c38f1dbf15dc2c74edd81d21aac76dc4790a26337c2614ed9871a17a42c74ed782fe397276ac67f0c1511fe33f847f0b293b4e0af801702b93b461f484169d9f1754766c5750b1d3b2e02384069d931aac25c4ec78aee182a762c5210a093b0e31485790c153b0602f827e9d7f13c47144ebd855e197a75dc1d905013ae6225865c966715d43424b2f9d722ccc1fc8b2e9d730fec1fe8bb49d6f11342aa4eb5855e09ca759c67f05fe02c42434eb185c60d8c7444eaf8c4e1ae2756c6950d613aae34782f89d5302c40b04ea789d61d72752c7310dc93a8e2bb85909d43173c2cd4e9f89b611bc2424e9d87ba184274dc57f0d253a66237852119893a5e290850697932f245ed814716a12cde0a58145166d3a5615181f89d2734b406e4e91853a08a40fc48a3915e0e344514e8f81d211d425e84bf1d1b10fc1d34e8b8c6639e2744c24906793a1e01e82870dc93a1611581f89d0710a41c285ab07413a060578d3a9cff00fc21387349cfb0a540bc8d4a9907031c17f4101820203825f1cbe30a9a154c5f24be3990615445f14e7b830a0d2409e4e798d3a1ae273bc0a31ceb05fc0404e73814639c60c080809cdf11041d54e6d853609d412c4e6b88f21d1a734c5770b29399e1fd83f9163d39965938101161d398e0528097164939862df81fc9cbf01dc0d84e5d854a020272dc61f19dd396605580af162134ee0138d3a9caf06dc1348d609cab1aa43494e53850e06dc132824c9ca301fc0fc4e4f830603ca726c4ab087e0eaa69ec1691a7a0382725c34919f939263068e4786ae3916123834c85af19e435b42cf85ae01dc1674e4380be058a720c5750b2138fe23684c7090938f61ae8d0c9c77030c17d4e398bd61ac271bc4790a2938d631586b89c670e1c2414e3185d20c52717c2a506e138b623b848c8ef716042cf877187d2006420b403980721dea3b3c05f05051d8e0de82f88e9b1a3c2cf403980721dc43b1874d098a123c23a84d10ecd38ae29085569c5311dc247477189ba1d363a687711c031a547004e2787d23702712c4770925388e17382fc9c43017c3bbc13902c11dae23b87578726124a3a6c6950eee1dac27186b10be61d3401c87569c3f074c17e4e1d81d2386e35584c29c331aac18a449188ea1242708c1d305fd1dde34a8e110eed385e3468e158b36384e01085989c2300e426284dd09a21d8c3b3875d88ea123a3abc32d064e1d5c3ae81d31c1f0b9417e4e0d803a167a705c1391c070fa428c47778d6217bc3bb4e018bd21ac23b4c3930b3d1d2635580e906290cbe0ec8ce080731d243b480b1007600fc01c8dd702a20cbc3b147499c1602c43a4476184aa0d4a3a4c03b007205443a48e010ec2380c09c8d150a3a1452705c0b108d611dc23c87630ece382626584849c0f18ac30747778d7e1dda702c5810c39380e1ab8139069e0ba41ae875c9c0300ec01e834186b60d026ffc3e90a2537f635580e909da12f23a3c1390a290cbe3a480d1018a1d5c19787469bf714842844df9854a0dba6fbc0cf092537d622385549be711dc2894d7d858235f20d3c1a7033e02026f8c0d105f937be15b826e9bdb02ec0a84deb8bc61ac26f4c2550c3d379e2c0859a9bcb09541a64de384aa3786173834c9bbf0b741a14ddd81a20bfa6edc195029d117e21a845f010137662bb86109baf11bc2854d55854a0d246aa4dd580521ca439286cb1a96000c0f34dd3807e10a439a4dd182de37426d2c0a51b4937460b98171175d373e0c080a5106901260138087009203dc6e6c6ed0dad01260a580489b97)) (q (ReplayFast.packedGroup 6 0x3fd439e4ff78e723fd627984fb01d204627e6cfcd1fe7017420c4ff190fe0ccc4b84f0f92ca20c44b68521032a3c3c5604fe7865a29a27e6c40d1f993f8e6ec831d0652225a7ecc78507e93f3e12882471dfe37647df4fb9863a26da7cbc4c31fd13e26194832d119d3cf619988809c7320cc408c3331021279e33a841893c31664495c66f0831227e199887e8f0b1e144958e3907ca017c495889f13ce278414149e79256279a71cce39003a0084721856f154138e602f89e70505388679e898293cf0a6c13049e184c201dc0108467154124ae02f83e5027238840af85150d220d3c73b88b1803a0a0a44fc05f07ca091c1ec8f971256227c130829b0506076c0e688b1172237647dc48b192960ca4458492b9f2e017c0b0815f0d7e3f3c060826100f606c244fc3e51f2e017c12383d9024a0984152829b0506076c0e6802115421164337892b113e37646ef832d13d1227e6ef89e713c227b444f84d718b71a5471c492b9f1224ac442898312ea0d6c2f5838f18b53e5e02f813902be14543488fd91dae0d3a493c94b1c0e2532430c35b0679213e1cf85ac8f0b1e1442785150d1a38dc1ec8861124e3e5c7d78fe28c2715e431986129fc7091c7ed4f979f5e091c1ec86bf1bb23f247cb832d1ab23f7e1ad89e89f2f0cb45254927848e0f644938faf1fb9249e35f824707b23ebc6ec8f97124e25547a9c35b1ab1356e1c78cf690c31e1442785151c6e091c4308d5b06b636626f5c3a50b9928b605d8e3e925b035c25148618d1a091c495886112da1afc7f1486186b624b242dc9811bd625d2427c5150d221a342358e37048e0f641a78f531fce1afc4278a2d1f81213e1ec884f1f5e3f6a427cfaf1fe202ec430884f10c63f7c42d4ff19fe213242424ff1865a29427f3c2471fcd28b67d78a2c9fdf008420c4fed863a27327f5c31d13a93f9e1ab83d91f5e3f9c6ec8fe99f920cb46ac8a4a9fcf3f2c1968fe59ab229427a9c5150d1a38dc1238f531fc70f647d78b911a623f747f0c98112b225d47efc695099637aa7eecdd90c1e18ac4bb4f538a2a1a441a782510d1a38dc12386bf1ea63f641f283d91bb202041b38faf1f7f25e47d9c32712353ebe1cb8f8783b6167a7a9c35712da24b66ac89588f0b091c1ec81251f5e1afc3c2892d1ea6381c0928f869f4f0cb451c4f87848e0cb46ef89ee9ea70cb41238fb2925b0f641238f871c0e091c49647859f4e0f9435f824707b23e5422d80571f7e10641c3801f00420a0c7a982c50f0a3f6e6ec8e07119b0cb45414785898a23343c28a2b146e178c7564785898a12242418785017611b4277884e919b180c51a886114fe2a2446680bb0bd2070c5bb4fa78d7e0f9412383d91f2a116c02b84191f7e0e1c0108b9105063d4c7d384c51f613f6602b8fce925b0d044964fd78666221a7eac62d1cf13f4e0bd80809f7f3efc7e8c39708313f3e22e82c908323f3601082829f970cb453b4fc9865a29ca7e3c321137d3f1653b8321138134f60138d3c9f5f01747d78f9e9f870cb45174fc1865a28da7dfcf95014e3ef60ed8282945b37647038a2c9f5f3ebc1f28f9508ba1b027ddc38f1cd13ebe7d78f9e9f730ca44574fb78ce2166a7dac2a70ced3ece6ef89ec9f6319fc2414faf88320f940108f9505060b243604fad8bca3b827d5c0bb1f5306540a64fa78c2225d44c085e50b1d3e9619388229f4706542ad4fa1854609825b8c0bb032a2dc27cfc26100f604f27cec9831f370c9c48f4f9992420c9c4c24f9792d237644b64f9584a204ec0404f93865a21325c8c9471bb2252a5c6cb71171a15445c84f918f760c9c3d24f8f865a21727c6c32d10c53e2e153864c9f13184434085770686249a7c3c34112553e1648d85d312393d3e26c84c712b93cf619988849a63261470389828e07022c381419b82e234c2043c08703353c7e34e8f1e8dbb083c36e4ecf871a3b3a73ec0291cf93a3e2768e8e99d7083467546e385121b8a78cc4471e9d02f605680bc9e170f047854f179e2e3c62775c3351dd5365e0448d969cef0a7c73b42d1814e0b426e1c1751b85092e148824a8e7f00ac39f4381883a0e0279cc1171e7939860c38f389b8b0aac7304da58302369207bc02701ed14360c3850c99ff061c6e246178c2e33fa7c1c2a304b13dce00d8f729f0317e41d34f7f84b63df603f83ee9ef719fc2854f798272145a7bbc1391eeb145434883529ee7005c71283f29ee3110c7b7c2a701013db621f8d949ed704e47a24f6985d20c4a7b3c69f0d6d3d961838f589ec71a3c2e44f6181f2172a082c30701fe083c055810501ba01b4031870983d61c240184105841e1bd467186cb0da607ac03281049ebf1a4418b4f5d85ce0d3a7adc2291abd3d660da820303c93d5e221818d0a8d3bbe0dc8eee8f4f0cd419687a69eab0e4473447818f0213743c44f53814e028c2b84f518bca176c2f78a7c9e9f0eec63c4f0d8d5215fc2e1473d9e1a1cf278ac233013e0b5239ccf0d160a1ce45844f0d9e2a3c327a6c33311493d2e2f885ef118d3d2637980e09e8f06d414a81e49e8b11dc28a4f43830e04f27a0c6950d6d0f7e26c86b087030e041fc83de9e7f16d46bb4f3d813a00da79dc107011600c279cc43b0a1e151a6d5c0a31b5606c2325c18906e11926324807f0c953cde117829d03f13c0e04f8f029e6b) (ReplayFast.packedGroup 6 0x184c308860f140e215c2b986270bea166c2e381cf03ed281e309860f0c4e215c2fa8f0c90af184433f897f12d61364719903e8c9715fc2fa8e148aa7091c1ec8b911f8628b423c8b9104a2091c824906d20ce0f645378dd920fe131425c84c11d921a2c325834f024a1afc50383910802154c43184d910ad154e05d814d0aa63f2a503ca1109b2281a537ca2d08f22e44123904920da419c1ec8f8f098a12e435386bf21022a0426c8a6ea103184c1968a7c9f1f40bc308867f090a02ec7c74a2d9722091c1ec8a2d1f873f0c6ec8fc0945b2e44123904920ce0f645168dd920fe13744318a1114a202ec1c8846d090d41fe6ec8f8d01760cb45088391091128b65c8904920ce0f6435f902f048e3e3c1968a73145a292a83ec449080120a6412882920f70e4467a5075a0ea25b44188959032a131c83850759bb225a44aa84c720e92e4635f8b90a0f341ec837c5cf1d592e461ec9049048e41a45c8906d20de41e42e7907b0bd225d283dc60f0c22376431385730af225cc35385c2a0f341e44b684d91d5941e66ec8ead09b225a2837d04920de41de21883eea0df0f64824824720ce2e44837843d07dd41be834906f0b9e19dc16390771487290c83a507792ea17ac44250759bb220b44b4895520e70654838c5250aad41be8348a431d5941b621c83eea0d71a441a74a4389b2132c5218dd9148141a64bc8dd91305419e09c83ef0d7e01e403e805902c2057c06081b0a0cb0c7419689aaa0c70c744d550618652230282fc31d1081417618e89bca0b71a3c7d7501791120c8c4914da1827e368242dd049202e216a82cc1250a11415e4a18913128a253c82ac52106ba3452829c32d14b540b617483670699216e13b9049205a0d441a982e910b60dc2828c6950d3a29f2816d0492059413e194881ca09b148435d504b869a061409f504984ee0f947ba813b208f35f4822c05d04fd410e2048431091a11dc1fa504189a23ab2461c5f30bbe230a3ffc19503261ffa81cc6710e7122c64589038a07f18442b986790b32173c358503d8a56141281dc69f0a561aea81cc39500ba40de1fa8431083140d61958808a0670e5402e83f508ae1062818c07d06e128ee2928a3aa05f0cb4540502d827e405e03e83f4a01f17942cb48b188ee22c47cfc3951bed22c623b851511623e7a7f6c32d1fd922c61f288b09f2b138c75648b188ee3e5402b83950832124c05388b0a00318442b990009fbb0a94490c18506dd21e619488d08f0b0ccc43c42778f0a248413b87851fba3f9c196900e93970c9c4e5500fa02e403c12383d91c0e3764541500fa01e0cb47ee500f94d2403c51b502b86ae1aea814c32b1019403e237805f07b2403a813c4d7071e3ffe244848305e611fa7f3c78504ee3f7412390171fce3ffc19683d9204e3764517502787b237641ec88490d7e29ca7ffd017048e0cb41ec8dd914c53f9e3c282771fba3f9c7e086bf07b221247e544db898a136c263880d1ffe29427f3cfe71fb940962cc859f039e1802807cdd7024a05840588487070e403a811c6a106ba1ae2810c3271225407e1938916a03b0674040501b8d7e251280cc1f30b8d3f767ee9017872e403e550900588620fd27eec24707b22e44802900f1bb23f7480ac84920271afc4b45011866a1eca807c3d9048e4014237825100be375c424812512da05840af80b1034e121c21883871541403619a87b6a00b25946ec89608b5f080c2d74fa7854e09827bdcf7b0c2109de3c282771243098442dc07f07e909de13b824707b2248442d8fa7065a381c51b492789de12e242dc92104ee1e1442d832d124d3ffe07484c09a631764772492784a23ffc677824707b2249c7038a6910c611bc05d8485098a34c4542857f09be13244068a510d4e13042e185cd01d217dc0fb4d318d3a18b418e89d51bae049477f83570d71249e67783d91512184c5438329063a234480689d6924309dc12383d9124e0f6412382770f0a216c69882511ffe33bc8028e0709ba0c9c4908ead0b9e3c3468c897ca017173c1c38598a00b0f641238d3104a23ffc677898112ca4014345900b06ae401c199832712f6221448f900d8bee3c32805c34f201304946eb500584a233bc802835706662214803897b0afe17dc2e150078c5a3482802c327123e0ba477f8315030604fa801c6830909400634082f5090e06f41c3859e9ff30c9c48e4fdb864e246242dc2770f0a33bc12383d910b6381c7ed8ff890b7216c7e0832d150229a4431846f01763f861c7848690b72e444c1869510b63f8426284e1064e13043db80e9123d3ffe21e864c9ffb21245344f8f9bb23e3a7fdc1251f513fe66ec89769fef04941a74ff5832a054a7f4c5750ba2163a7f1c46f090d3f6616c834e992b14ac64a4fcf8d3a3f3631686b69f930d9c18a4f97871e165a64ac39f19292066194881884ef1e1413b8fd89e1f0ca4463484988de3b1239ec48309420ebc2aa4277887a115c03e80790d7e3f340d782768e731cf439c427784ee10641c382c704a233bc12383d9027e0e5c00f80151e1e19c47c48fcf068a0dc47cb8dd9145e288c4248a1f115e065429085f317f53e5e1ab8dd91f2e1aac7f44f979bb20d5c7e485c70b860c3c3468f969f9337642c2869308d63f2426b84829f9f094412383d91dfe3f8a787c2511e1e19c47e783711fee))) (q (q (ReplayFast.packedGroup 6 0x14543488cf0a14325c46ac895ca13b20cc84f88209f4b217409c8e6b0a2a292c5398eb58d221a7c292902b069d1d4619687b31d6a20c409c8e6b0a2a2564348834f0d7e0d5c3a8896c9d6b1ecc22783d91d6a3ecc2bb8611048e3ddc7d24eb59dc20ba441681391eee33c6678834e8f67071c22787b31d6a0cb435f80bb14ee065471f814d17222942801d00305e941d635580e909793ad622781c70f660f6483a909d1bb2091c05d8eb5213f07147dd509d81761afc5398e3f1f522e445255075889e071c19687b38f663efe4ba898311a7137470047b38f66234a48cc63312fd234e35f88d291f70b2c161808091a70f647df8dd91d8e091c7ba812511a6248c471897106ba23ea469c8d320ea0d7448c507589b2065435a855691a7234c47d8fdaa09333ec7b44ee18bd23b823d9c6bf05d20f941ec87b31bb2091c7ba834d024a0d5c824897111f6238a824c2e9048e0d341b2902d0102117402884191eff0e1c512c5e91dbd23ee0ca8ddb04ce0df23d9c97912d213640ca8557066a0ccc29290910f6622044aa897301d207cc3558316838f3dfc7bb81c7104e071c47d8fc1129523ee0e38f7f20da113c1ec904907de10c421e8ded11f642444fa80470d7e3dd483a8a2491f7424447d509ba1222522824c1c7089e41244a783d9120228bc0e28ec71d46189c2e789f9008e100c1398447212d41261969048a1330c844c85097855e19da824c931128e207e2bb8ed8838f3dfc7bb844f038e207c7c6844f1efe3ddc0e3881f20da0f6482483ef086210f46f6832d212b424442f5049889e3dfc7bb81c7103e0cb441083d9108a24f442e481fa0da0f6440f88312092424e1f78431087a37b4848882ea09320c41ec8825105a24f61c88dd9080a09a47aa41c7889e0f640e3893d065a2844824890c927b0f6449e88df2093011c1c584049ff742444854f0da122283a6f6c5f5145a171c33b8f0d1eb5071e0e38f7f089e37b2774c46b024a14526f6c32d1dd202ec35f8f75024a37b40238fa914113ba605d8eb58d7e3dd47fd890689b7132c26c8a408903071475182f50d061abc24241c79efe113c0e384810d7e24fc4718f7512e2011c83a4481a0da41241ec8f75024a144435f84db008e10142018151070e111c2408ead0b9e16642d08ee9037a3ad433b44db926e136419384db12214126836904891a70c9c46950918af218cc30550499eea049428886bf11b213640ca85571f520c9c29280b711a6235c70e8796838f071c22783d912f224fc83388e2838f3dfc22783d920da412419c909121260e442bb8ec7052610147aa858f008e06dc72b85eb038d424e84886bf126e136470050919272236c02386bf1eea25a483ac1251bb541268249074a0f31aa47b44f7f889e3dfa83acdd9202541260a1832d2092237c4ba893d20cf0e44831c0470809412619684d920f2152c1969074a0433df41b8501b8aa63e4e831894e8aa70cb4810444fa092419c2278553104f3e4c4134553889e154c80d832d21221afc5145091a1160ba4831501b929e406c84582e9204120a641482f4a1070cb482f503f863a2712408c1f30b91113e35f88110aa6113c8448ff19fe2206619690609023412483385530a96113c8448811207e2064418503fa07e260c18e89d505d2422a408c5532092419c2a5844f21064224408908fa09e20ca408d089065a2042841c553089e41248415089858e073c13e5083a0da0654844908321160ba4537892312fe18cc8115089865a13640ca9089211b11242ad508b832a0d4c1a6812506ae376c1be8041055e09fa844c4d9064e24441748353024a144426dc1951f52155c05b85250f523874499444f8aa641241ec844f09b6421653b832d12d920a6341848689b7136c53988291411136e1968969105224da227d04920da419c1ec844f210a2a044c18a1110c602ec1c884010912136c2a68e3d13a9421626c832d200338044ba444f8aa6412483383d9089e400442e8829108940060ca9001210702ec7d48153024a01041a8827f20ff0d5c2c2500192f224fc414c391080a40047344585855e0df2227c5532092419c7ba8511065a136483686530b0a113c41688291f4940060de8f8580820a02414c7551051113e329844f0b091d462928d14889f1364131865307b206547c28327123624443a987511bb23b1c2ab855b0526108c19985290d6a113c38d837c9f0b065426c906d05d21aa434983ef1dd210c43aa8ead0aae0ccc2e7852510f60b1c33b47558d5212e484284c28b0b13641ec85850eaa20b44178a438ba63ab23aac75509b20c9c7c28eac8eab098c174834d0d260d5c35584d9032a290c01e90010aae156c19985290a4a149c227837d0eaa0a1c38d5001927224ec3198ec694630c744cd4857864e24422a9c55310ae1afc1238a6f200228dc5138a3109c63462800c3d920020cb43098a32a003184c4a448578aa641248338857200241fc50888630176420a843ce1b1d92421607484faa1071afc53b84d721030e2c244507f8aa6215c81fc32d2003260c1998885039e17ec7e1c2c71c670914007828290af154c8248e3310ad3e3e19488a89c67091c83383d914de38cc196861310bd38ce05d86110cfe40025c8c1251c6d29be2bf85f503b6166a516c57f0bea166a503c33310ed215e2a9904920da094412383d90d7e) (ReplayFast.packedGroup 6 0x11dc28a81251f39408618e88f09057071c7b5861308ee145413b814f0d7e3dac42e84770a2a049453981951f5202c405a848f10561314838414f824a0f6447186bf106625e44b89069032a05340a780b104d2124c809c3871cd13dfe0238dda84ef0cb413b48d9891a007c7144277838e11dc7b582771efe20b213bc613038e11dc28a827711b2404c23b8f7fa0423dfc2465021898a380246cc4770a2a04947d480b1104b0e542494277824a0f6435f8151032a376c7d48825016209dc763415191b224dc023840502a222c61c380b10925209649c804711b5184e30981c708ee145409d88b110493df61748365069920961f290468c27071c35f84770a2a04947b588251efa11dc309903f20be3e760ca8fa9016202d42478493098a0e1c2ab852510560bcc734482b901213b4525461388ee0f64174882b1bb2184c3088a7d0ae639527bec32d10493dce0588e28904b41b40e386bf1ed60f64412906912f225c441982471d8e3df4845862712321a2c34782e91f3920960e384770a2a209409d8fb320da0f647638dd90c4e18cc1238f7d20420d34345868f1f3a3fe2412c1c70d7e0f6441289691bb220ae1238f7320c20a02412c2e9038e11dc28a81251ed60f64412882aa0c311dc82cc021202b007424948258aee0ba47b58dd9048e422c76c8824905720b40ca908b1f52091c058860f04ef123c262882a838f09dc0e38a3704ee071c65ac32d12951d561288ec0838f1afc13b9015038e33bc1ec832d144228a42909091146632d47628e3d143a11ac3aa89aaa0af0ba41aa5019858e0a0a80ac6bf038e09dc67783d9202a415c1fa84572031415e67783d907e210c480cc43d1bda426a80ac277128a071c4a18521129e1a541ec89470d76376482b8357048e0ba482c8354a01329dc5288cb514d13ff62378fe788da28fa7cec5c30b9a17e40fb42778d7e09da710c5730b3116262c4868497fb3e247104277838e09dc1ec8bfd12ca21244b64da18722120a6c8c32d12e909de35f827697d72084857885c84ef071c13b8cef07ea10f41f984571bda0f6485983d9065a368248bd09114e9216e319869d0d6d1ace19088ea8a2307cc83c427784ee071c67783d90a221acc42d489f85e21a12359c46f065a42c42bb8ec71bb2091c2828dd70d663e7242dccef07b20cb448290b1038a3b1c7518fbf0c4e18cc2e78a65063a171c0f989bc8a2314446c8846f0d2a21244b485770c221a1412382d9201114464b0895f12ce13647568ec70b9e174c2f583270c4e258c43e9019122d09de5f581c7113e1444196827710b23f9c76082c720c109de0e383d910b609dc76082c710923efe19488be8a23098c19c83d9065a3efc539851114113efe1318fbf109214445024fbf94c63a64506489f838e0f641f9889f202936464248970913f071c1ec885b04ee3b041638d911092227a6c8c33310f92fae0e38d911f7e0fcc1fa8457087a33bc6f6807d00f2050c1ec86bf035e2fac5fec32d14d2212453b4beb92ca260c4b6897b09b20654290906f17d62fec2d28bfc9f7f36440e38fbf07b20cb47fe86bf14ed42b60928350a15713644df4d91a156071c67783d9215a36441fa8457087a37b435f90b3a12229d44248a649b2342b40a190ab10b636440e386bf07b202ec8588dd9048e42cc0e282f505b20d4c0928dd7029a065452d50b3920a212448350b194e6212453150af838a3a8a856c32d1b2142ae0e383f29b23071c6c883d90d7e40564b8884912cd402680483529f3b1a1409282d906a536467708d90904f04fc4134d91838e33bc1ec83f31b220fd422b843d1bda1afc6d0d09112c621244b54d91a02a258248ec939212237b449d48279b420d4231bc2471bb114461c88ec71bb218dc7aa84050802395c0448d90889f0cb442041c7889e14440e38cf1104d071e35f81c6902315e4319884e838f071c48e851107b220441968a3721223e7451950a7872e1682408c91d0a2225144a7819509c641bc2ab83271d5a0ccc29289130bbe204248ec6bf12394296223855a923b0f64227851112393f0619089a0923b3f0448e50978c4e425a7e0cfc1214a429c1968a2f038a42a675183c91cd1429e48088f989c623e2852cfc1214a0cb45178a29038a06547518e69078a156a852c32d120124764a58947128a253c0ca8ec709c620ae313855b1d5a155c22385cf0d6a161433b47518332156a39ec69f0e791446288844f038e1d44678891d065a0f6443190911f3a217a39ec46d0a4a1cf2288c751123a1afc2278cf1105620cc26c8510a1471a44679509d872e167a288cead0bbe0c9c417851110453e963478cf2923b1afc48e4ee985d21aa418b491d9f4a113c48e87511dd20f6453b831d212227142888a749dd302ec26b8195029a3ba42424fa5838e24743a8898307b242444bf8f9d8afe17d475ac3970b3124761968751089e24747ce851112da136468c897a923b1d441ec9091089e24744b58fdb0a2315fc35482e90a21247626c8195064e3ab42ab85cf066614944088873123a3a6e0ea8a2c90230ba475a881108f23b243558e9b19bd204666e895710f615fc35488108a2333cc28886929d6b13ec27984791dba1aac74d47518d7e1d423d9c07b03551d463a887b31f4a218c09c8e6b0a2a294475a8a769f4b1d443d9844f1f4a4274678c1391eee)) (q (ReplayFast.packedGroup 6 0xc9c1998872a21b1a6c34b89a49fa3016c7e8510b8d421ae2884c05b072e40da883c4d7138944165348e8b14c9440e19084d921f124ae3608397125544064bf85e1111143fe52d846f145143f62438a28a1f743ec4b884d7129d43ee27184dd128943e626e89a0a1ef0cb4866c31d219941e640184d70fd93e9619487949f2343547c8492ba0f23e9402d892aa0f3245c09c813520f2151c7308435081d43d621a83e5081d43b621d8548a1d743b426b84e321d543c664f8bf70aa23292876d0f109ba43b2879c15d1c9e0472878ca1509a228a2877c3a50b8d43b62648a44a1d7133450e5079838e41e248bc399122d43a62908964a1cf138c266895ca1cb1a6c34c8914a1671eec19289229bef12348598492922f245c23b8df6a1c717bc2ed897ea1c30b9c86fc0d105f542c61ee90c892a314942908950922f42c448b50dd87ba237286dc3350f6132562f78980922f245c36049198c563d0248bc91709f2033c24a49178a8209dc48b80c5092a124c262868d0b320ea42e786651a0a3ab44c1896712ba246464a897ea1b313a426887f0a1af24146b38902a1ab0cb418e832b0fa1434e2288cb8a1a305740b080970361433e7918494a19b0ca444e5037a06e105a865c29b04b5185e1a686170d25245e48b8477027214647b5843b1bee0e4c1f750b188ea37da48bc399122d40ce3fe8d09147d3fee29284cd0aad1d4627287509c93149426685549c8b0ddc35d4c8d8af218cc7248e78922f3fec19689171c8a32348198a6a9ecf14947b3503394d218ac4828a05089a3b22646cc8d20f1391613b8a6514d215e43198e8b06ae39148584ffb865a245c6468ffb0a4240cc86588dd07ba284c31586b70d7a19e433d83570c1a141c856c2472159432e2908a89142211342ac8555098a042c24a80c5101940ce67c8417088e1554262848d206612527fdc52104ee3fec86588dd10b60f7450750cb8a422a1434e8e3d0d7627541ab82e9069e04946b38a511a1240a2864c4491931431e35481f30afe17dc2e250bd87ba42427fdccf9082e19bc2cc868d0d1e3fec6794d5d8d523572829c52b1ecd3e967d28598a0130f74703824720120d3248bc6c1122e414a722c60d05d2391248bcc8d217a3f2c48b83dd065a2822862c32d207d245e196891721870e6413b50c18b92171485fc441074942f61c9907980b6105a646cc8d087639842a3904980f640f60c68d00991b0bb4646503382b2428a46ec5211bf63b14092867f0cf6184435d824711b940261ab860aa00b0ba4824460b8c56182c33c86b8a0030e3c2ca4f9d85ea09c4754c0411d513dce1238caa880711242014ec9856e1982646c14f0d8131fe1cf8f1e960711247654a7f88e240f2413c5ef0bd229fa1f9c5cf0b31053e35f814f104e0fca46ccc7f191a0ed45814827809a209c46c898312da41e44ba48d9809a071c0a7900519de0f641968a6910c629dc29081950aae0c7426289d5201211d47644827829e071c8198f9d104d053e35f814e90631314714414f838e11dc28a81251ed6013446c8983106225b40a79001098a3dcc7d4414f809a071c7b5883108ee1454092814e91b301340e38f6b11b211dc28a8125065a28444318a771f5202c471484c5210b11247d1504386920c4a7c6c671050523660e38395038e11dc46c81c7009a3dac82184c5088e42147c68fa310613e367d18f8ca1770b0c11d50b9838a20aa51dc521147542de19587fca16b1a0417a50b3818a13e2858c35d13794126824834ca137148471e5095802e1062849c3711a01395e2958521148901360268e5707e51e9619a87a48f6b0cd43da50798bd23e5272bc1c7009a40cc72b487b866621ea72bc1c7009a401472b491b92c225a482a891aa0df0d7435d5005a00a41a602d905f872a10627fdc15909253e761c9900500b61062786c3271961395e02688269bdb11242aa4beb8d063b1248ec683105523761ab835091b3106400b849291631a3c1a6482787ea01fc03e825b104d20ae17a88b10b291b6e1c3849282a311dc46c404d838e11dc28a81251ed601340a886db0d7e0f644158a6f212a29bc1ec814f122d20ae83683d907de10c421e8ded1e1a245c7fd8f7f21291b6e0e38151009a0e4c13b8f6b07b242541c9847709261afc0588515024a0f647d48277122d184e2fd85a082a301340a8832d038e0e4c13b8477092602c424684c51ed6145409286bf0c263ea468c882e8c2734644b542778afe17d42cc4151809a054419681c71ed641b41ec909282a30cb40e384770a2a1afc026812520da161c1ec827702a20fbc6ed8431087a24746f680472122237213bc3d9029e4244537896a829f3ea4058839909250226195877c809b071c7b5861308ee145413b814f07b220ac7ce86bf009a216441081c517d63b1c2e785d50bda189c42f881d063a39a4420838707920f140f9848d0ab6171c0cc8cdd09da1e22026c3d908ee145435f83f7024a0ce40268907038a0224809848c81130f6476390af0c4e173c2ea85ed063a29d446089c503e6171c66e84b11dd101367638dd90526376c7d480b1091e124c26283871f4639a404481c51cae1b6c0264f9d9056071c7b5861308ee145413b814f1f3a211441081c5071a39a27cec1c708ee3dac28a86bf1056184c13b814f07b23e744838a09008e411e1c684049f3b) (q (ReplayFast.packedGroup 6 0x1eba7f2d0e922611e5e19a87968f5f1ebc48e8e2f8a4244c23f0c6af215d1ebe48e832d1c5e24743f091410f5e2592717c91d0fc23f9448e87e1206638ba7f2d01f02723f947354e2f923a1f8480f81391c5e412428b81c70d8140ce8ae901e923b2474819909f0d5633cc8ac8cfb2085427e16b891d1a121f847ced0d52165247681984fd05ae1f84281852122b2091c7ce812521ae141c0e2846b0cfe24727cec34f06ae40ec35d89030cfa3e72849c3870929140e4c1895d0aee147c23885030a0940ce16b87e12126125c679813912ce0cac8195093a126427c09c8a3f0a4a1a7c53486bb10b60d5c46e8a64a13f0b5c1a7915d06ae356451f50938fc2424c16b8e2f20923dac8bb5093827245da7f2c53f1c5d3eee85b89668fc3437c16b88d30fc10c6e67d831a99e334245284893864e224a3f0d14105ae45cc27186950d62344c2e987e08fcf0cd43cd47e1866a1f843f38cf322b21aa41a4900485af003416b8a7319e2346617489cd0a7a38f42908a6299e3003416b8a73145e450468c8a6285af0b5c483912f12e2071453b8fbb19e1237635490048dfb0b6c37dc6a10d090b5e6788e5f05ae24142908e3d222a440c47842d79cbe33c489786fb05b20ba48bc9177222a049423785770d0a237416b86a10c123e7449146fb99e244bc72f9093130629a437e831d222a20344ea8125069e1bec1ab8fe4a12733c48978e5f19e6049488a909f12cd14f609c869105d245343a385190a7a14fc849807722c6457a8aac6ab1a3544be8978a7722aa33c28c4c62b230f179c8ba512f99e244bc89c82e71a32344c3fe8331230b454c45f512f99e244e48c289bd222a0494897518585ce44d48aacce1037a3eea678ca370aee28a48aa894f230a288446e831d19e2140c4d58a1d06560ba435587ed22b203a467d8349063546165149155129e04e4678c31d19e226aa8aad1391442148471e89ab1a2645543f65183865a25a28c0c32d128d1d8e3b18ea2a2ff40fc4b8517d8bc645d280fc32d203d45ee81088e2a2f33fac4c14a31946224fa8bbd05d12cd45d6751865f04ca451289ac325226935860dc82871ac145ce19383351c761f028b8c1c51205235619688d4a2df0cd43e0516d88ea3e7a8b5c3d9088e1052208c4111d8d3cd634f84711e6945a61739167a2b60be28b2c05b02c5458e1f791618272452a8afc1b11da5457623b914c9fb3147435d45038d3e35646b3850306ae04947ec493d87ba24f28adc01d05f54566290834d06a60d5c09286bb215b19ec28342d78a420b5c8565157870e105a8aac19909ca155a8a9c1d105f14546067875ca15b148435e91150c1a0d5c856441187b20adc1398041195639a4304838708223b228a7c3870b2928f629085251479452631586b6a1a318ac8a24f9d838a3e723f7c5210a4a1fba851c15d21a201ec0bf8d009cbf04e472f90a31cd611e429e83ef0a31428e09c90a32299397e09c91491cd614fc67982e900b6424c8a58e5f02bd452609c90a32291453609c87470a324124876514b8182016c0b05149827214643a383e5209215228a3c38f1e6110462238410a28b15dc30651438a3a1d1a8a0c13919e544fe2628556a27b1754720513b824a359a2a3c4bd097e10fc2a3492b80f21522006c92b001a44e609c912ea26f01f423151359c7620321b6c3d906d944ce0929114a25311bc17384d922410036894800ca2631a547228556a2434484242512f85ce33ca896c4c909be1fc2895c4cd09ca1f7a894c2e7224f03340ee82fca24b17c4626512181620bea88fc01b02c144663159022a20b18ac7645103824a33c2717c3531c5e0d3a87fc2b70cbd43f609c8cf0a13306f41c385a09f830ac432f4e9f8896198a678c2e919e5258e31589438d421ada495c92b001a04e46788cf30d2224de28c893588760fba48bc38b19ed215e23c90c08f5f0ba46468333066a258c43e87af0d5207cc1898d1b06ae254468a476f888e14742aa46fd81723a7a37dc2e90d560d4c67d8d1a8afb15fc2ce457b87f61982006c92b001a245c87d857b127e253c89289668af7003449589170df643ec2bd901f224a215a2bdc00d1256245c2bd8917128624c486e894a8af743ec49b91271289003637d892b001904be1c58482801b245c49a800d065a04bc50284d707161124244855b080e02c40c8804102c504be88a812f02e7135c892412f9422266c46e86a10a420b6c28186070d6d003648b893502860ce47e089c514121dbc3b690ff14b629dc88282db07161a84662868521fa05cc2be857b016604bc37e800c9f83440c1908993224a26e249ac9351f82267c1908a209f83447c84c832121ba269a49acfc114511bee48b86fb21f624ac890912905d2346449a89669a33448c88a4935926a0e2c68c84832232258a894c937224f257c892c38b1e61448648b8931128625142908dec8df724ac19686faa20b282487f8a5b197e29da37dc91722420ba4892910519f633cc174812506924454502844907161d4467b87fd147e03a437d510585d20d4c1a6812506ae445450291050716135c72a846b0905449648b8a0921fe296c53b8cbf224704946795121944228a488fca3721ba27e288ec46f197d446e00a823ea23311ac72a51178cf6120a72ac57f1ca944562378e96a22717ec888c1d50b41443e26f907890e7) (ReplayFast.packedGroup 6 0x1e623cdc4dd09d21e6a3ccc8f717620c6c81784e10f3140be47383250f3523de1738bb1063638ec47b87e989ba13a43f448f789ba13a435687ea8fbf134426e84e90fbd1e7647b84cb09c21e7247bc8f709aa1e6a50cca1909aa1fa2809c4dd09a228625d8cbb122f645e4717831d0d5a275a807d0af0a7a17945294feb8d221d1a7e3c46f0a0d3f164ac853d12c92ec6870850317621e3c4864bb185ce2ec4173831b21c2140c71d86ad09be203a7c8c6a70b892ed67c884df17693e4650e84d30fd92ed626487f6976344d44ea4aa9976a2aa41dd8bb0897312fc6d984b89cd7342406281a51f8e393c0ae4e5f8ba6178c4be431b9c020c6a52fc3351f2128ae1238e6a8637003435f831a8abf04e428c431b863600342af87fd819e3a9a1fac2d707e9157e52f82e922823e2418d8a5f05d23fac8a08a2b0abe3f1472f901314563fac52f82e9063645047e280c50ff940260628fca9fd70c6c2af8fe5819e3f2e1ca84949f8b26144b39009127d297e18d8a2b0abe297c6848f9c94bf3f1452f8e4f1f3a3f1e062811c94bf297c0ae4fc5801a06947ce455f801a1afc2af4fb38d3a29327c9ceeb0f753dae00d84929cd70f643084d1980ee01d41b8455f9456157c18d800d05d234622afc31b001a28ac27585690abe3dac7c4800d20d23dac7354f8994d214f45284e6b89e238bc3fec32b0ffa1f74804880e9cbf0714481853d120938be4c286ad11c536467c489829a3313c47ce4cf1838a070c4384a5f818a3e72520c243002608f2515d0e10635287e2ea8a8692c30f744ff493d853e0dc248dc327065a247a18dce010635238619688e091bf0cb446f4913865a253237dcd13066a1fa2208cd1320660cd43f5431b801a1afc18d82e905ce0b64208891b122624f482e846f1e620e44508899b0aee1bea49ec93f1306238c49e89669237003434881390e8e146429a83ee922728dc4d58a39144215dc37d862b1d8e13fc4b14411801a244c3fd82e905ce3e4c208914720b910464c1898511c6259c237841092270ba417382d91226246c4b085771fd5258682e831f06421a1248dc2e922c24352489c983130a446449148dd8c52213a3fdc5331cd50c6e8a085030636451c534431b801a1afc281878f2282140c18d91470f49104631584108f4b140c8a0896714d607141c7900e87eb15c429c83f508290c6e18d878f9f5a243a18dc31b14d618ac8c391848a0728dc480800d0d5a140a359c32b129d1ab62f2862b22e9140e35f8a3889b728fc535869f0c561ae41ab834d048e4512208c411090616348ba43218d3e1a844db431f88de11c450e42d788b61154040400d863e003416b8a7309b60c84262831f001a0b5c281914114aa14f48a88a408a7b14ac897450386420c7c00682d714e613745114321863e003416b8a7309b60c7c00682d714e6460c86f831f001a0b5c539832109b70b9c1748fc712d10c8618f82d7001a29cc8c1831f05ae00345118e5f14aa0c6e237912085af003418f82d7063640bc4ba431ba1c2003418f82d7150228ac18d89c921fa136a18dc00d063e0b5c5408a2b0642003418f82d7150244e418d44db94be44a46c8432194be44a418dc32112e90b5e16b831f001a140c16b831f001a450418d84e30d650c6e86f84db05ae0c7c00691410a7a1ab435586b309b2139c50f87e50d2a148407486bb22b20d5c18d46b3865a38bc4b046ad865a246a29ec53d1a261ab426c84e70fc91ab689883350a421fea26dc2d7063e003426d832d0d5a133c4aa44dba1be0b5c18f800d09b6450451d91308d5b255429291308a7b0c9c29e44db89b6133c50b453d934644a44dd450385d20b9c240c32d1f650b5e18f800d1a320c7c00682d72282298c29090dd225e28348b68a4a863f1e3c17382e9063e12047e2896c8903120418f878f05d24312240c503063e1e3c17389710d22120448382d90aee42e2240c2d7063e1e3c17482d90a7a1acc2bb81c5064242bc4d086ad0d0a11fc240453d85ae140e18f878f05d20b9c7ed431f8f1e1a44281853d063e131424780c509c61394406431f91ba0cb446e853d0a061e3c17482d90d22275448686a10f4a29a429086bb21720c1418f867f101a128c67848dd8a061e3c17389831fca1e963c7853d0d223f2c8a6453d8a7a0cb416b453d8f1e0ba416b850305ce3e6a281c8dd0a061e3c174853d1a12435468482e905ce0c9c3d2453da13e1e3c29e82e70a060ba480f8e2f09b2415448948dda13e1e3c173850311ba25448739130a13f0cb4281c2d70a0634243c782e921aa1e3c16b85031a120ba417390b29f97342409c80cf2145140e281878f05d2408428182d70aee1e3c16c8691217123763c786912299140e3c782e70d22140c8a689668f5f179453c478f8f1e1ebc7e5909f11b9435e34690c091bb1e3c3d790d711ba342481fc32b1005404e809849491bb1ebc8a08a5b0f1e291481f8e570d3e1aec42d835711ba29d2897c47120760d5c7fb8506a1af0b5c84fc32d0f1f1ebc897878f213e435c85b8d0921b544be86f878ea20704e41a7478f8f1e1ebc4a288d3213d43a62e790c08f1f435c84f87af05f238ec19981d1115a13843c750d79c02427a85bc4d112a5427e3d7897121be0b5a3ccc3270f3141260589092a0870d5c3a450338c5645f248ec9591a121eda3d7c91d09c6))))) (q (q (q (ReplayFast.packedGroup 6 0xf64612891309e62d046198329056224fc1c58c3a986722ec4548b4d88da04ba5a0c387004230cc5a0835b19fa2d32489cedd1cc203040b0431f82ae3fc48a887e10f16140c87082e922b2049486f8e9522aa244c18f8329117e359445d515d8492377a8acc13921c145464868eaca29b092413651478a6638da89bd137221d21fe271887ea1c300342c081611c1b007c7064ebf818a3afa859c393083127ae4f585e1114141f6068839909261a340ee859e9de718ec30f4c33a0fa2762612d00921be43841f64c09848e42ca602c01f0b3d3006779867696a3007c17f4b4d981230cc1358b50968b06341a74b41968230945a6826918092d065a0826504d62d125a0cb4104ce30021a0c247068123961ae835b11c945061ad833ea2731c746ce8516a26f3814333841490af1a2442b51358b8e3e4466e50ef9f2243ba883c07f220d44be14d82a10c3d44ae2c086711c2944a614d8258a24701d489b5121830603ba887c5811c2935ae03d8d6aa20f01e416651058d1e384a87cc18301d9258651f896114a1439e2c08e6aa1c301fc12c50df8b02187c311863d07d9220e77588e2849b182412641578036055c44190dd81a2124c819c69105f5220e00d90331105436618b8313031203ba86ac68d0b3d220e0ab801b04ee00642cf868d0b02124c0628882a19b138c87c415782ae006c819c05920651fc635d8d0d0fe140ce35f90330019055e35f8156a167189c30f50a390e20ca44714fb38d3e3eca0abc01b02ae428c40c41578036055c851c0190e99055e00d81572067160400c859e82af140c00d82770032167c2d0868d0d1e173c4418c6d02ae016c8194c6d81d245546918e1882af003c27981571107220c3c5415782ae1454636909fa1da14627e2c9df12063f144ae4651855a1942848c49f151d40262c09008a0f30ccc19384dd111d33b66768310987f2b6c61c83b5187d41761d98af89fcf332c6bb8676863f0c7c7f35033a0663fc282ac8831b22405e80b832920a9405e84888ca91070cb480b8333110a18cc4415055a12225fa819cead205f1f846c8902f065224fc74c8966a05f22fc74c88a8a05b04d41b3819d01ca063a80ec8b309ae230280bccb506b63482807c9e30a4a277a445c35d111540267358e04a00b0d6c7e2c2dd1d113e9627190d89f270ca445d4785865a1e127c4ce8b14ed3dd61ad89dc9e3701dc03a836e9dd724bc12489829d573aac2cd4e6b8c4618fc12c4e2f920e135c4804c6d833a062c0904c35994e31b435a8ca4983310d42314ae7986a2b9c1058c1882b30aac0fc415782ae05640914e1b80523c6a43dc32d10f5368e2928a3e9a23443c83c84e5145132d6196833310e931c64f6863313d5286e335827c943311c42958d1092b73144638837917f5247619690fa922724fc4b8894f02e6259a486c333065a177c44148fd82c605840ce8140903343ec19690fb0fc2135c40c48e180be10523e1c4d10f85237e074831091af030c17f48d58d220c4a3d6c32d066a13443d6487389f6387427947fda1f60cb418e87f9a20e26aa3fac1a50ae11fc634e89d08f43408c3d086b88fdf1fbc3fc852b0fe11fce26b912a8f2b1e34192478b9f263bac7d243319dd60ccc3c5432586620c8c192879486631f44198889c8f1b0cd419383330f191f9e45d832912b91f864598329129d1e961ae87a186b6263a3cfc0eb1c351e7617f850286431a54190479980f201f40d8478f834640723b1c8b3099222ea37dc35b1fa9140e1fa85028d5b160412a861f0d5a04e47ba8351055a06346d146ad8822160429ec2550c3e188c21e83ec8a07433480b44db930a0ae444444118b023eba1fac32d10e5055600686bf06361e641fa815509b61044196891c89b70c6c262879902aa0fd429e82e921be294454485e51306134c40680c5092a0e1c552890c82ab0c6c3cc83f50a7a0554208850309a21fca0aac79907ea14f487e82e902aa136a29ec7fd0019140e819832d09ab13444ad4155801a0c6c26283f50f3243f417484d51d4e1aac0aa44d5863613141fa86ad14a6134c804880e88230ba486f43f586361e6420883f511fa2434270879f1a26237a1fac31b0f3210441fa84dd0df632d21fac4111512003418d84c50f3243f426a8411205e0ba415b8983038a32ac1398247008240b41a6835706ca0df40c883f488231e6426a831b05d2140c208853d09c21d8c47086ab0d2a40141ab8e348ec7344c3d085e30ec514f646a8d130fcd104626e84110f39140e281878f1201140e281831b0f3240bc2bb84d5098a0ba43d2853d130a0714800453d8d560ba400682b70a7a40141ab837d032215c428e8e6a8a7b111c88244d586361e6487e82e909aa14f47c4832d1f8914f618d879909aa14f43f088d509961fce19688d68fc31e7426587e12066256a3ced033122514f63cc90fd05d21e7426dc4db0a7a240a3cec7990fea0c6a26acd13205e1e7426a8a19099613843f947f58fea0ba487e84db201e38ba3facd13205e135626a84cb09c240cc3fa44d5a066286c26a87eaa05f131487e800d1a260ba45da86ab05f605568028cf306ce0d940aa815907e939ae8918fc69763336c20a4799801a1afc18d8bb10f324384735491d89a213a448e4e6b801a13147358a5e8f331e645d8831b0aa713742a948f789d21eaa3ccc2e71c76) (ReplayFast.packedGroup 6 0x3d8e1dd83af15e5388670a839a98f3074c8c24b67808e02ec0a94b3588da3882563c3dd1bb1090e0f98242952b173c1e08c7895272cd45b34a9195262b1c548826515292b1e1338269158d2b4e3458f628b1b2c542c68b1e958b07cc2e4868f06252a4e5498ac504d62b4a902c4790a35453e235867f229e124a792c3931e4a1da2901c3e50a6a144a900c3991f0d47fe0e5827ca3fb179475c45d98bb2197a8fdc01d1a1547e62e68cdd0c3947de1c88edea3eb0ab430f51f1a3e2253a72fce5f12e617644bb51f38bd225527c9c32d1f2547c61c8893ea3df07f411d51ed865a254a8f5c16323d3003c09151e7829e144a8f2ca2f09ae29ca511c4dd09c6288a05cc84d017220ca8f1c2c303de090a8f0c09902c5477e35083630d7147762c1861ea19b0abc86651db89563372771c313062e062477180eea3b311dc7a1c5191e86144a8ebc1d91e1147560e7859a98770f1c61d51d3872612327d9c4431f6547461f48f78a39f110c21d8dca968b061c5a251cd88f20fb246ec5db11b9472e23a91c98d5603a425f51c789e212526fec4751bf9471675384eb2387007c24651c188e233128dfc0e9023d46f6315860c9de7160c77951bb8c76372a8dcc789064e1dfa8dbc29503d5235634488d4a36b10cc1d551b38bf6379a8d8c1f3047942b629090ad0d6d2db61c6858e96cf2c845b6814716cd46be58f83b1164146b64638889038a21c28d5c1bf038225e28d4d1a9118e179446851a98be217b4541464d855a1932557c0fb020e042c55751a7877e0f045c951a58b6e07e28d1c2170061468603a807d08c9467e171833ea33b0a8c0fb519b813e466614e82d4a32f10e41d6515b85ca456a005c0050016339a8c2c57f230916c62e985b0a32b003c11d4911864e0cb4488519381d204828c8c0cb05fd463e0f880809c1311b4704518d8cf216422a2c1d30a8a007c17e518b8d221a2c25e51878b0617128c2c5f70b3545f60e98db6a2f732dc11e50cd8aee43342c8517993a20c744bf517584ae0944006517382f6029469f516b8b760e9a8b1c0a122c3063441a4dcd8546020207bcf291b9a03da8afc0a10aba30628acc5810c3d455e0e7859ea2a3160c6f4506b827241aa89bc3d90c3944ae0958d66a2030b7419f50e1876a320286fc68f0d0e0c5a866d145037a091c13e50c19bd2095445841598b7e0562371c3070dc5368e2fc8da2a10f017c20b4d37804e34da393c0270e4d41f61818f469a9316ac7418d4903d52a3e01d8a8e88b3116431d83eea0bb0b1c0e58244a0ab072c17c50398196404a817c0a51aa11f3619a87cca02f17ec2cd501389e2123a7edc2b706f93ef60e58ce09f670a847394f9d832a155a513d0130a66289a710c48509060bc41c38e210d09289e26e84e3144d3a6e2908d0c82b7006c00f815a9d33187c7c185cc9c333c5c577905d1611385e07490750d2238626d1c2c30c8619da6c8c39722250c7e161863f0ced055e0ab85fb063e073c16385a1184b006c141431f82ae221418f49e18d5207cc860431f82ae3a6c18f4913a18a3f6a3ccca5f1f390c7e35f81570bf607548898015048a090414e81fd0596166c2c0868f003e006c006831f0f3219d41d4868f001a1ce427d879909e522161cc911290fb0c44114859b0d1e1a1c18a487781ca0dba425c6951f6520661ad87bc8ff306341b7479981d238646dd8118863f0c7c3cc8162863f02044258160838f1aa42e4419da19a1fe20abc157063e06740ec8ce103b220620cec1c72186071c0ab88770662031443e816102c6124c0ce8477028121f61cc81c690ef071c0ab850306620ba406281630732125424981110d121a3418a83170b32167c1b28e84838f0c7c53786bf02ae0c7c7de8877038e055c18f888505820984140801310fa3eda442c1db13c20a0a0e3c8770662140c18f81570d7e1ab40e38397082d071e17481c7087639840af8353033a3a543c5854890ef055c18f8fbd063e055c43b81db103121f6198850319be30946c884f30cea40e243bc31f0d7e1ab47f886711c2e368c2af891306660cb43c2887d110a3a6443b50098c76190c1304fb78cea10527c6c17b02813da600e81629b4724d40e34d91a10e1a446364c25887639843c7815e93d7395c6d18a5a93c316047db48199f1a166c2c083d68f170ba48aa43d785020a0c1608260863f0c7c861831f20fa0c7c0ab83d70726206424980c506630cc43c5481987261a344f043d78d7e055c18f88190f16342406285031fe230cc7b489eb07ae0e1c2498477168230946c883dd20a927ae88089eb06520d6c6ac88ba87af402419488cb07ae22ea804c97f07ae25727b4c0c5001a43848ac816321be3a547258f6906221a24088848e9f8b11246b2c5250aa9206640c86bf1fe10cc619683309033138c8a8431f8c963f1418f88191aca0c9240cc819063d3f1618f88191aca1e327c7c1dd19c1359617291269033077446b431f863e1afc40c431f8d7e0c7a619cf8f127d0c7e28181571fe245443c587e1063e35940068d911f8a2d04619901722d615527e2cd910fc2405c1ec91571e61359689b83d907d221245a0cfbf12cd0c7e7f891510f16140c18f800d1b22244c5a08c338a3a149476e89df06b63f125a0c85b0aaa11245074913a05e3fc218fd1510fc21e2c7f8850302ae44ac851831f2012)) (q (ReplayFast.packedGroup 6 0x2c8c66f8cdd0a1a005466e8cef08f213f424b8cdf0b462cb40f0830d157a2c3c0578b1119ce2ca425d8177022e13ec2a585308393027476b8b19051e004c58a81b5006e3ce400a810f164e2c7c5878e77060e080c58d827b03ca099438591af0d920e940e4849103db0e3c4344095812a2c5c11885bb1ca1025621c8433164a10fc20d8f3f165a025458d80150472494a04ac29700262c540da81e100522c8c01f8b29164a082404a8659002a2c7c733816f03ca1c2c389870d0e5a1cbc6a583810a4633520b7c301162e0c1c6c58b0e81c70de458940df965a196421180950b460a1403f849724422c3c013817500062c5c15185bd16323a1c39886390c121ad45918b291cb612ac06f400382ea009c18480031a96353c386800703d9000e000800301c504c601e81b915fe48dc78040df848e143459684970b4600f41428077096e14cc2878b0f1622009c0b786cd1636037c60c8935164a181432c80951d49037e2d1850f16221b3458d816f1cb238a427e8b27007a0a141fb865b164a344407a8d3b01be2c4c37786f90262050c6d246cd850a0a7414f8b17163a06e418480ae8cb705bc0138659012a1b342728a8e815f07b437980ae8a1b2cb4216842f08522c845948b2309562c9c8ee84ab19de1d742998635144e29dc26b8a3684332c3c1878b1c840b00f42df8b21005616dc595808300f201d403b82051516028404e8fb3164a2c4c58d841f0cb60a1c13282190e3605b45948d6d076e2c9a102c5bf0a1906de0db828f040a079a92ac083013e2a2c0518b1324aa2c5c07c816900f201dc92c8b2103f207f40ff830100621b3c37680e1092e0eb292cc09f1516029c92bc3bb164949560b4828f0db9491e07a80f901da2c3a65dc497093e491a362c6ed0d8a0c041878b0f01fe0382362ccbb196e143659085b707822caa07ec3490a1a063421f8e5d010603f458d809f15161b146cac6dd162d1b167c182c5233a3a54354830b0b7a1a4a07ec349031a03f4591850f028103f621f80fd1b2a2c9a07ec02701fa1b140a18e7aa4a73ce458f925187862c9a7b2c497052e48c40098f65162948c63878ce3060e0382912c0132449489e2dd91979ca20e9a7d9c09f010135be1dd83bf164a15745934291807a0a446a545438a862a2c9138b271ade0efc5904d6f81d2106c1d580e90a86489c091841d164a2c9c5458fb3165a10a46b78b229f6716d41ea8b2a883b107c20e842108462c845918b29165a465c7d992311635489e20d80e9244e2c9420f924f874a2c8291fc3c7163d489e20d80e901ca0e94590842b244e2ca26b7c0e9249e2ca491f802d083603a40728d6f244e048a6b7cd6f077e2c9a927c42b247d3606144828f1636360458c454381d2043c9278b25249a2c746638b21085a150c1568b2ca49f03a420f841d16423374591524d86ee2c4a6b7c1111add35b60b28169161e044c6b651a5850a0a241468b17165a08c48d2524b961e044c5935249a482398a923c0f3161d491658c8b15163609ec132821910d933f69148b128a8710ac67e8b288403150c58d8201022e3c0e5938729802a0ec458f4543802a08e458f8f3907622c9a100c09d002a2c7c2a18013162a080458b8231006d0806100921b0b561ca43658efa8ac33c0c58d4543892e150c2b08b0e8a87127c2a18b29086a490e9208b248ac305f408780ee8a87125c24e849f164e2ca408b80150ac2150c71284f4a47b005491e5241a45a0eec545523d87662c7a804c22d1abd114e8ce829b061e114c91e8b0e88a71bdc399872f0dea1cc48ce830f161e3a542d182a300ea01f40b2836702fe063416a8fa116262ca432990090c0a2cb4217863900ca114c33a8b250aa214c424b849f247f337459044538ca613f429083ed07ee114c33a8b24a47b0c0416682551bf206140bf8b11162603ec69a4f13807a3c4a91dc03d007e2c6459184311cb948e6100923784162c540098a8aa46b102483b425d812205b412e523381421c0267ec41f22c62c92675c409163d0d161a28b191a8e1c4c39186390c0a18245918ce78a1e33ba1a2c43f031a0a9472e8349013a2c4c0b48b0f1b8e014c12c425d8cae169c1068289068a00f401d800316322c4467581e706920a94131871304ba1c8c3028638868b0a240148ce70dca1c6c0dc873104c62c6431c8e4b19fa18141a28cf2a463060421f85b5165648c46e78081164a02741e98a8a8dc71b8c5875231855a48be1ba8b1c9af32c3c7328d78a45b0ebc915c015163d48a61bd8b1aa44f15742a4522584062c52911c37b1625488690c83a4a43f1ad458e521d8caa195c5928b1b053e361a186c09d021e00dc6c584b1164e12dc59484b5243e1ad458e830d2439487e58f843307862c9290ece770b72290290dc5ab06fe10b41d05219896e485e35a8b2880a7014c0b151ffa3fe2bbc1dd8c7ca3ff0ebc1da8b009a23344426e84e909c61f8a3d4c7a906560cd449f4b9d85c63a2255fc2c723fd26361ae835b131512be1ae835b1319043625784a90d25040e0818abf01fe2e72081c10d020516c62ba85b081d703ac35584bca42b16fc7374b9b820e03fc5cd47a98fba0cb43d4521381f20382908c011023902ae0558d36a41f03a4279520d865a2202905c13b1eb9461e31d9186a4130d4c0c2834c834306842b85105a20a077a903c4710941) (q (ReplayFast.packedGroup 6 0x2c5c37a86cb041e001458b830900ca2cac0b2807b0b963d1c693808d162a116658c8b1b05a309d41684065800a2c5c109806501162c4c0be817f161e2c741848f3919de1bd467186cb0da634dc2d191b6843f19b423340659cce3ce4032410182fe062458980f9161d019610f8b23000a2c5c109806516520404018803f000a2c5c36786d10dda39f458e8189030a2c3c6cd8b10843f173c6cf8cdd19be1024891906d1d4e160c7104101800a2c5c109807d00ea019c0808b2d00ca2ca4215842716422c8c1e68cdf163e1024891845908c901960028b1702ca062c0c68181161e019458e410180ce01c40028b1702ca10bc0578b29031606346bc8b1c80cb3d845894005800a0194589809502fa3c8c54540658202087c0838005800a1bb40328b1d0cb64932513c07d00ea119a32dc17d0cb633ba229c091011a05be58980951515019600286ed08a604040c4816f161e2c840328dc5165905be0b28189030a06345878e591e562ca2002c1010d9e00140b78a8a800b04040028b2b045e08ac58d8b15011a468a002c101000a34dc79d8b13078205f45908b0f0b7e0194596445388a62a2c08081f30602001466a8b1b045e2cac69b86cf0dda289c6944d378062023c1e08b251a6b332c5904d29963a0c04376924d19df05f40bd8b0f1a6a2c4266ac45315160c04002808d00621b3c376922f144f05fc0c48185162634a45874869812a33f2229c10102df02545138b12820304040be8b1302b30624672410182b23c0c080415980ea05bc66a815882df458c78041599e0205645968b0f02de21a4590416f80f604262dd81f882032c3c002816515163ce40b7808b08a62c9c084810119c61b4c0184159961e00140ac8cef01fe2a2a677cb0f012a03ec589416f962605fc58e8181165200140ac816e88a72a2c00280f908a605645964453951602bc07c80051e06022c0b284530062000474944539e720094002816501163c0c38b8d2516220a640c28b1c82132a2c0028b270212126c594818703022c44589808b1e061c5a004c07d0749001603d81ff03ee07fc2298005001233bc587445381ea114c5458013162a087410a85618ac22caa229cd8b001307fc2298009151603fc002445383fe3c02004c00903fe01d422985b70b762cb4590886919ab03d401b4869885a005458f8301075e2c9443487051639114e06b8b2b1a7600be1118b1a801307fc03d81f8800b01ec5458d4f165600147428cd4800b353c59585b7165a0014587818903163942002cd4f165616dc59685bb164210b45458f01000a2ca40c681811b4a2c4a002cb21093e2cb42d1816500fa01d418080e10dee1cac1dd873f07422c94591802f076a00140048d37163e0a64146829308122c7458d8b1908a60fba6a7c2251515056603d81f90b6e2cac0ac8b21235e353c5958015002615f42c68790a35f2cac6a7807b03ee03948b1c0951a7633f2084cb271cca04240be8b129e73041c589817d1e4703fc5874d8b961e05f460cc107162502be216842f08522c8459491db16450196057817f1626019407c821f944e2a2a057cb1d015e087a370c6cf0dda370a10fca8b01fe2c7410f8b130302485a10fcb1d043e2cac1178d8a80cb289c0c68b29085e06145888e5902ca01ec545808b0dc20a340328c189e070c04780c07b03ed3b5e1828b1c9b4b2a2c6d28cd49d4b1c9c69e803d000a2c641d085a31d29369610f8b2b151601ec77b8b21076a369210fca8b044a2c74182821f165a2a2c04581650e2e00c458886cf030e1bb45949213092e127c90a8b209ccf0f045904d299a522c42729c3791639087e545808b043e2c440c38e51a42e2c7210fcb1d1516394458a821f060a1c5a728ca8b079a36960108b1e9b170de458d406580fa01d4545806505260a641468b19163a2c6c76b8189030a06345898b0f1cb22ca407c8d8b162a087c01886cf0dda1cec7968497249d367e1e68b1e9b173d6c1b38e6c8dc300ec370420585262cb41438b1b040a49526a7c3c1151534ee116829d03f22cac00980150afa005458f80130b1a2c545878095162608b407d821d0f2204741e283b3164a2c842df8cc70b7a2cb4255810d16520c2c90f4cef812a2c4c1878ce586ee2c7266ac21b16293066595822f16352af604a9222944f08b49144869855202545898169002a458c58f8b2906fe07e424f85a319ca0382398c305036a080c14a81e50e5f1c3c3868ce31a961c6e00080dc8e0b025492646cd84620a746b8465b860a2c3a100c5650a9105be35a8b2c815f08b40b74095802a02545958b1f015e0f2459340af963e02545958117078a2c942b58f22812b025459080af04022c7204ac095162e07261189226812b025458e81c9012a2c7404e8f39002a00dc5938b1f01ea043c5878f3f02ea2cb41e18b251eca331a100cf0303923ce2057c201165a196c58b80af086e490a364cf591629196e00a86c90462196c59546c9855207e43648b2b0b7616dc590820116591b2600a865b963e196c1d98b208cb702740bf82a90102148e2198b25002a0f1458f43819b3e038204ac095015d0c3691e8b2a8547337c59141c9847205be1ba8b1a815f02740bf80af1642080459682ad010102be04e8ed71632004c58a81c904722c6c14781b503fe07840b781e50e16353472986050e1e1c1479f8b2d0c12) (ReplayFast.packedGroup 6 0xc3c90f4213800a125c24c80ef02222c9a039ca8b1cce2a2c2298b1b05422cb414f8b1d01162c4c03982130222172a109c005243203ba039cb0f08a62c6c14e8b1704260a8459685a7053e2c740478b2500c603fc0398497198d1bde37b83b516411bde14e81f7061e00140848b2b1a762a2c36ecd8708b11b4e0a08b1088bf05b473f40fd814e03f2033c00500ce0a846c1406796262c6c7298b1315161b7458b841b000a0aac06b845f0a923d5c0338e611646109459084ab164e046c7148d1080cf001420d8549092e03e40338e590e76338c36982210061117e54580050aba117c6c985bf0b6e469c59046dd80ce01bc03886dc85570aac1568b171e422c7237ac5ab2472002a379c1770db9002e6ea800b07411b462198b248d9b083c58b46cb963a397458c46c9860e2c5a349cb29095606d2336d16b1655196e21f84391652140459145cb87aa2c9a2c6c20f15150836002820d04262c6c7d98a8a8ac3398c0538cfc8a6316f42e0869288b30f4c5924381964a0b469208b2085230a5c5968005086e3602103cb1302d2370c06e8b1d060234620f4c1750da2009c047829116321b3c06b80010e6a0a541458b17163607a454582071d2a08bc126c3d3165508461bb80a31625081e2df820387762c820f4c22d1d2a46742db8d3a836b0f44593418b888200141508fb282b32c5c0da8b211df21c4c395815903162ca424c849f2495062e58b8b21036a3be43878ce30e1a10b414b80f500520254589808d164a023c0b28b27022635b45878d4b060e1c6a0b2c3b71641056690d922a806f029c11c803701ea0234594800501fa2cb400a8b1f00262c543668b17036a05645908d87053e487a0acc0f5011a2ca491283b11df22c9c38981130e562c3c24f921a81fb0a846a8409185260932046c43501420234593855d08ce0244339886881230254589809101fa2c6a048cb2b00ca2c840ac8b2d0b4a10b421a80a1000a0204142808d164e15748af8095162635b404883b3163e15242048497095a2c8c58783850e4e0e820acc43501420014040808d164e157404a8b131ada019459082ab054e2c5c58c854900d616a46a38497095a48c458740fd99b23392046c0650e522c82032c43f000a3a341d284ab164e019458b85bb16560f3c59280a1231e0232070c005050a0a3407e408d965600140508015002637346bd857d0b1a4912032ce8d012a2c4c0328b25011a056459585b5165a0a5c91280e082b302340328b25087e0254589800500d60384142828901fb3ecc58d40e19d1a168c21f83a5092e12dc587816900e62c740478f13151e2c6407e8b10811b01945928095162610fc1d284b7161e05a424b8e8d0b4601c42118b2d1e7e2cac0358307070101ce1848f49236d01ae103808c80cb0254589843f074a12dc5878169092e3a342d18005014200245969233163a0c2404080e1054e1bd458c86cb1ddd002604a8b13161e05a47b2400583162a2c04a8b13000a2ca40c68ce4800b062c5458065164a023c0398b21000a2c5c0b2807d0842002407a8013162a00541d38b1f0b460f140358aff0ac100260c58a8b012a2c4c0048159161d00260328b250842062c54580951626023c0398b21000a2c5c03e81e9030a2c7414a83090012168c1d58cdf092e2c8c01f8d3c83d3001458b818b1516004c58a81b51622019459280951626154421080731642059403e83071b36080c37a86f70d961ccc0f485a30756337c24b8b230a0214c20c5c065164a023c0398b21000a2c5c03e83d107a62c9c59583a7074a3db42d185b5092e12c45948b2d161e116479c829700062a3c58e8185162105be79f8b2a8013001458b8065164a023c14a80731642000c24b800880d70194592808f00e62c840028b1700fa00ec0358b11030606145878b1d0006125c1d2408f811e024c0b74101a45a2c92039d24300cb001458b807316560844032408d80262c52032c10100e62cac0328a8b000a2c5c0098b1520fa06d458e8189161e0c1c04681e88203019454580951626001458b870f19c6040458780fb1b362c440c28ce48203062458e80650e0a2a2a046c5a30b5234d2039c065151602545898005162e023458d8289012201ca046c07b047235c2039c0651516004c58a80951626001458b807301f62c3c0c4818303160b4458e8b1116521c3401d84591cf901ce0028b170b962ca422c8073007600045888183030a2c3c58e808d061204022e5c5cb03162c3a2e5c1871622063458e8005162e0c246b481018de6040222cc42b0b962c82080c005162e019454580130d9101ce0328a8b00262c540028b170052059403986e519c61b2c1688101161d0b460028b1703122c741818f58820301945458013162a001458b802902ca023472c81850e622c72046c005162e05946d84065800a2c5c0468b1d031206140808b0f162201946718d9a80cb0194595808d163a06345948101030a05fc589808b05a22c842e58b110076001458b802902ca1b4c6978b1508b201ca2e5c42f1e7e2cb222cc005162e01ec147828908b10b460468b1d030a2c4401d817f1626022c0c68b2903122c3c72c810100ca2cac0028b1702ca01ec2158f2d1c3642446718b1b051e1b4c58c8d2f05a22c52046c08d161e05f4926408d9e72001458b8309052a05940468cef1626022c36e408d800a)))) (q (q (ReplayFast.packedGroup 6 0x146c2407380522c940028073106a2ca2039c029164a009c0048a8b000a0f041df8b2b0cce2c9c5968073043205b40bb8b13161e04440764073851a0e14212803f08a600245458025000a352c39280730e7e0e8458785cb197501ce146845300122a2c0128dd30d9e00142d18e85162a468c07a8715183100a60048a8b00520932032c30f245d00a6168802708a600245458025000a16ec77b8a8f162a2ca410b842100522cb414681fd07a208645938cdf164600fc6a180731a4900a60028d74804f00245458b1b00ca00a45928027162e0a7457f402780122a2c1078027162a00a4017cb2500122a2c010923e804f00a45928b1b00ca00bc0048a8b000a009c3678d33036e3bec58c8b2d088235fa013c0091516023c0028d2f07a203d407f8027164d00a658d8065005e00a4595800915160014333867308662cb46bf846716320a4c0458b17037202440ff81e71a661b3c79d856f16250246002802916560194219808b162e35fc58c81b90ce6199c596802f05aa0b3c14f8263163a04043858d4d0122092c5918b1119be2cb48ee8ce7242d040600481011515022e117829d021101960148b2b070219cc0328b17045e4662032c02916560e04339806516420024545808b1646042c1da8b1e82171024232408b964200a41c08b2b0ce601940048a8b0216022c589800915160efc233856b164d042e01f80290702199c5968297164210b4595867300ca00bc0048a8b000a02541df8467164e35bc2b58b29162605b43a1800b060232ea080c20f1a8d03f614d8f0681c346747ad8280812b00242c64065964200bc014809500fe0194595409580fe2cac0048a8b000a07fc11a822f162a2c5c04a8b2d1df61c4c699872b0d9e3cec58983bb164a360c2188b2916461cfc7418213161d025600480e1151500be0148009151600bc58b8095164216ac59680e18cce495a04ac5a3012a332c592409580122a2c0178b170b46023c046843f08822ca4596829707520f4459384b10de62c3a046c5a3074d01ce07a8027804e2c3a032c67105a900de9238b12805f168c0148f37165500a60048a8b000a00a42d1802f162e1cec01b8b210b4a2cb407e8458806f0a740048a8b15fe1b42017c029000a169c2d48b2d16420a846ba402980122a2c1128029165a173c0048005006e019458b85c7005e35fc0408b1900e60a7c01e8d47163a1c340048a8b07aa2c9c7b680af1cfa2ca2032c00915160194733406b81ea03b2032c00915160a7400286dc806f0024545802f074e399a017c0091516001403f83c10dba2c82014c0091516001407e82a1164a02042208202801300a45908009061900a60148b2d031621a2014c009165600a401785a30b4a2c842d39197162d00be0048b2b005e48f4590402f80122cac2918009165600dc017803700122cac002809f1af601ac58b4037800a00dc58b8abd1636027c6bd4037806e2ca490f842f00122cac04a8b13000a097458d829f1f6500de0048b2b01c202545898005006e01bc0b58167163a2c4490e8344806f21a40708005013e35fc7d98b19053e2c746a3870b1a9a06e404a8b1306b6093c31a8f13032e0192014c0951626001455e8b1b013e00a40478b2501fa2cb401b84331b0e0a7c1618467163a1ad4594808d0aba042a01bcabd1636001404a8b13006e3ecc14f8ce4806f2c840ff8abd163608cc58a822d162e00140048b2b0052023c59280fd165a169c77d87130e5610c421a8b2316523a0c39f8497161e05640774029957a2c6c1168b1700122cac0148291052e2c94596818b006d00a60048b2b000a2af458d8029165a03f40c58b25006f0ee4590402980122cac0028abd163600dc7d9841b045a2c5c0148233162a07fc04a8b130b4e3bec38681011a9605b459484351ada10fc5928165164d04065958b170b4e189c01f8039164610e42e34037957a2c6c1168b1703fe0024595809516260a14150829f05362cb458e8b190b4e05ac7898423085e02bc5928cfd1651009e25880ee801302545898009047248a2004c869012a2c4c0048b25011e33645878169004e00dc5968423002603ec58a81011642489c58b8307052e1cbc7ac41018012040201bc009164a062c6774009806e173c3338b2d19b22c3c04a8b13014203ec0468b29085e004c58a8169004e001422991a503f600241188b17060e3d64398870d163a48ec6a540098b9e199c5968cd9161e025458980fb198e489c00441fba34a114c2e78667165a33645878095162603ec0468b29085e05a4590849f002a1c9c58f921b06fe2c5c1d082310b463a9418081fa99b302545898cd919c533f6046810b82162c9a66cc015163e336467784b124a133be00a8b1f075e2c8266cc00501de044c593809516263364671cb2506f600de01b8b1a99b300541e18b1e99ab05b4589421982ee05e410c4aff849a08bc0844a8f9c9a06d239dc0050e6a35ea2dbc22504362cac58a85b71d211cd603b8735165608bc0fc4735814e1162399cb0f02ea35e2394c3bf1a6900260048b168e0b16042cf46678e0a2cac33384470e1f398c67e46679636199c387471b8b6e193a387cb2706f62c4c04a8a8b077e3cfc59046678cce10dc2338b1b0ad6488a371c6e315151c165958667086e029c38280370b6a2a2c5908467077e15a45934705886e2cac3338cce8b97) (ReplayFast.packedGroup 6 0x2c6c58a800580421bdc58f4001800e2c3c0048a8b01fe00dc0058029000e2c3c001808300ee00245458005007a00ec034800116322c4401883490d9e1bb41b480dc804f00245458007161e03fc04a800b004e00bc01bc003000e2c3c0b48b131cc605dc5948009151649041e88b211eda2c9a017c0950053000c0418009151600946924027800e2c3c001808300122a2c01e803b00d22c645888f2f0da9002e0038b0f0006020c0048a8b163a009c58d80a3162603e40058b17061236e40148b148017001c58780091516000c0138b1b01462c4c07c800b163a020c017874100620004370402f83fe357a013c00b006e001c5878b1d02ea002454580250006020c6a0800b163a001c5878009151600040138b1500422c7c01b802f0d9e1bb407f8dc2806f000c03b8009151607fc10581f7162d00be001808300122a2c00283c70062398c01b4027963a00245458007161e03fc0048a8b0002001c58781750006020c182806a8017001c5878b1d02ea000c041800915160c040138b170016000401f8b1f00422c540178b251cc6029c5898b1b01f201aa017c00300422c54004844700ca02a40048a8b000601e4924802e80d7037469691a280cb001c587800300122a2c0518735162607cc07c811904361d1201fc00300122a2c01f8b1b014e0f1c592403f8006024473180e28017001c587817500122a2c0058d43163500be59083d30cd900a600180a7005d009e00381e10621001e0018027014e2c94003800915160f4459384b10405009e0038027164212c4593800915160f445928b1b00060294911402780122a2c00183bb0e1d001e00280f3004e2c6c0038065162d001e0038b2100122a2c014810124ad00a60138b1b05120024545820b000a03cc07780f50602000c0418708804f001c59092590005002e1088002800f000c03c83a480070024545800500162c840018b25000e00a421f8b2902da05dc5898b0f004e05640da4029804e002c9274027800e000c592800b164200245458027161e05dc349402780062c940058b2100122a2c25881b4800f01ac58c8003164a023c0058b21004e00a458b828900122a2c2298025000a001c6a5803f164610e472e8081163a0a9c03980df19b901ce0058b21007e0a8a003c06b1632000c592800b1642009c0028007074e397404083a5163a0a9c06f40078e1a00245458025004e114c0478029162e0a240058b2108722c8c01f86df0df2082c03f806b163200140458b1d06e237e418083390692079458880070cb604ca035c08f00162c840138029162e0a240048a8b0416114c012800503723c4c74385a30e32337c6bb83a716462cb403f8609049e0d6c6a28b1c8007023c0058b21004e00a458b828900122a2c1058453000a10cc0018081054e2c640358f130b46332a035c00300162c84219800501020ab4039400380162c84219808d00062c8c596800b164210cc002806b00e6397458c860900522c5c0dc808f004e0a240048a8b0416351c38587131a9a1cb4391824f0c720ce4329846507ee0f8c27e812d0da501ae0018b23007e002c5908433011e009c0148b1705120024545820b08a600140578f1300d61b2a057c02700522c5c144845300062c8c01f800915160094047800b1642082c00285a3236a1ca459384b11a4a2c3c07a80f90e2a2c4a035c08f004e00a458b828900122a2c1058453004a00143a18301061234940358b0e80e72c74219800502ea05e40b58b0f16522c4c25b82008007002c5908cdf0b462cb40398b1d00162c8466e808f004e114c0148b170512125c0019219161d01ce0058b210866023c0048a8b004e00a458b8453000a397458c8cc719be168c0398131163e0f2c59384b123b62c3c0bb8b28811f002c59080d9011e2cb421482a2811f00140058b2101b22cb42148b230836009c0148b170512114c0048a8b0416023c0578733163a39742868cdc81b30364594802700522c5c144845300122a2c105808f015e1ccc3808b1c81b3009c0148b170512114c0048a8b0416023c0578733163a0014210842f084e2c945968b23055a34fa057c08f161e106c0058b21004e00245458005015e2cb406c8b290842109c5928b231a7e337c15586431b122c4a06cc00b1eda2c82048c009078e2a2a047c00b1642002454580050122023c077409180162c840048a8b000a150c079808f896212dc5938b29084210bc5928b2d07aa199a005c005011e01bc048800b092e03bc2a180f2811f00245458005077e2c9c084808f0602036458780f301da12b40888cd51651036604780290d91023e0849241164a0024545802700522c5c144820b02020f043338b2d076a2c7c0f587130e4605940478d49164610c491a810b0c0a36ba047c0f5000a125c06c808e82cb00a458b9241164a04040048a8b004e082c14481eb1a661b3c229803082b30444077410980522c5c9208b250202009c14480091516082c22980050122002c24b80f301de0c0407a8708820316ac084400b801610942158b2302022ca2005d241164a009c0148b1705120024545820b08a6002c37a81098b52199c5964101a4822c9421a800915160ed46b78ceb08c502460138029162e0024371408f81de2c3a014c02905522c74045c375004d01ce0858ef3246900a60028029164a34fc591808b00e62c82045c029164a)) (q (ReplayFast.packedGroup 6 0x107e2f488c2883b2e045d58105182d106e30e862308823dba205d01f22ed02f677886eb0179102621c8cdf19ba12a429885b921dd0fee2878cda87630a9c30c825a87431a247af408b811647fc1df83b707622bb2045c08b07420f2c1e18af6874331cc1e88ae88117022c63a4379819601aa168c6b10cf23b62151c2a312da260c1bc82d10a4a25642908965064e247c23c840907f62604289814f0bd225d40ab83a08813260c151896d081625642678408881710244c18379054625b426c84e712961edc6fe8f9a88133ab44c143dfa22e0f7a1b6c55506da14121fdc65305461b021f1c57f1f5d0f062ed8218875b0d2c82243a18d5638dc6e3864b1db50e0629283630d750de628e82d0811f11ac496808e85a30a8c4b6898309c60a8c898896c8547260c806869505461afc4c082d10a3a0de44ac8bfd064e247c0da897b0c5a3d021bcc3791296132c35f8c951d590de635f838106f225621c0c327123e2ff427882d10a7206d41d391ca86f33254820436989e2341a1a2c12b0a0d0c3666e840e861315fc3b443058036058a168cbfd13060cd419382d10f6e247c4bd8307060a2562183c4ef03690c164c186950d7e0c144c042d18d7e26044c1869505a22564182c4d11a390b464c18327123e0cd43db86bf130213bc70b8357200d0aae0ea918485471afc4c084c51a390a5e2ba8b6c852b13bc2604277872609da149c4d10d61022e0458c8a849b093465b834c829b02ec0a642919f320c7419689d6851f0a3c543863315110a3e315862d1509087e21b821e851b10cc14e822d198e465c80486a71cee373c04784bc8517011c1394289803e005c76842878c461874153864e850b1fcc89687e309a62852138c4772389099623a91c484bb0b7417a424f862a348c18b424d855207f20c9c1931a2d092e1ab851d1c2d08ce1748748846303a40714225842a3a8a10dc4791bfd0866316865c842f031c68742138ae619e4757861e841b08344068a5109da28da108c0370d1a380a106ca510eba28da103cb7717a62d0c5d18c0b181a0fec07b4205871e0e344fb4203899a147c2aa420188ee07ee1f48f4283ef2bb41fd8aea83cf2cbc5d94097812e079c45241eb80ee1eca0b4c1690e0507a61ff83fd1889079e1c588a2812f0e3c4514061812e01820f2c01d003205820dcc5390ae210cc26041b78196123c34881d105f906d635381f31a36237c074878b0d2212f425f8f1b087e0634040829f0066038c11d4197922645fa0c5c4510892280a0bccf5102f217a42ef8a7a82f33d4454185871ea2287a0bbc4cd0e7905d612a828081bf033406f416f839a40620b6c0cd1c45059623a89e0826703941748fc8826318ec8a8412d8c7e1b62085c59d0d1e0bf2084c3910b1d040e8ad8db682030b9406382fc81f319ec24240e3803a004c08f40df83ae388a06cc0b7090900260048b4f168609945a440af947a296204ac2e9028102460488b9f01fe2b02048c10701f62ac2047c6890d220c52046cb0716161ad4572408ba3fe0f1c57c40838b0616042fe407387ba1422038caaf020501be2fd854480db11d48e9406b89da1d72034c04704e1014e174805280cf477413e86271d7901961418387037a39a2029c7470abe2d14876403f831a152201dc2550c4500de1f486228063075c06982fc805f27ac35b40298d1e1a1c1894027839e4612005c35d103100260048c2704d2301a004c26b04ce300a003c40b20ed0016324864f087a188a001c3e71b9500060038b0f000a3b5c0028301005e2c5c0148007161e0024545800b162603e400080030106009c7ad8b15040a00c458c86cf0dda00dc72c8206804f00a40048a8b001600040138002800b00a40048a8b001600040018005004f2c6c054828d004e2cb459083c10ccd00160178b170002001c587800300122a2c01d8b1d007e2c641028b150452001201fc03b163a00a40038b0f00122a2c0058b1301f2000c04180370e2e2c4201dc003014e2c940148007161e0024545800b162603e4000807100da020c14c8b2d00621b3c0f48e80806f39ec0298e4a805f002c0008295051e2c7458c802f1622058c73d402f800e2c3c183800300520024545800b162603e404187168053002454586cd000200245458029163a0a2c14c8b1b0b6e2cb2014c00900522a2a005c0010006002454580a316360a241458b17163a00bc10b800b162900be0018e6300122a2c0518b1b0406009e000828b163a0a1c58c828d165a0a2458b806d000e2c3c001808300f2002454585bf075a03fc24b80310d8a1b3a000c007161e000c0418009151600040378027005e398a013cb13006e2c6c013800306f2346458e4037800201bc0038b0f0006020c0048a8b014e2c94017c02f1b29009e0008027164201bc0038b0f0006020c03c807700122a2c1808037162e00ec2118b2d007e028c58980f90daa08340b7403f80020c0401b8b17007610845948447004e2c840378007161e000c041800915162c6c054820b083a1b542558e648077001c587800300122a2c5928e63014e2c4c3888b1a806f000c0178561164900be0138b2100122a2c210842316522cb42df8a8e804f001c58780030012107c216842b164a398c59680671651002e0ff8009151600841108b1f0dee2c6a000c0091516002c0138b17000200a60ff82210436) (q (ReplayFast.packedGroup 6 0x423a218c855071e211a204cc7d17c63fc2103c097102a2f8c63e41ed8cee058c166810f05020f5c1a48e30813b00cc04e41e98bca27ba07bc82715021794544409d88620272057c9510dba257a04ec73103ea003c2de85bf002600540e4857d015e0c3c18580f7013a004408b817f05fa1cbc0408433087210fc1d1841303d20694141820703da313a103c207187a0f0c62642078c3a0a0c67d8bfd00121b541038215078630320f4c57d0e5e07a45be8ba5180e313c6268c5105e6153424d895283d3104c2be872f092a07a2103c87109a221aa0f6cc9f194e303c5b18659042a1b8a0f4d0eb181e321410a809681ef02bc398830b0026004417e8731015e0c3c00780150392004c08e80f70142331c21984ef08cd03de187811d0b7e0c2c18085bd03da081c2a7865717aa2df45d28c3d081207a407b42078812081a32bc37b042a2dcc5ff865705e6221a2a7cb4f06f62cf20f6c57d0e5d02be00987310e460e940808011087e331c00a800f19ba1c540e485bf0b8216f4180857d0e5e1ccc2a78113062a081c17480af1f0600243128bfd0daa07b410a8c2718a61824623454f8ae2256c2a78ff08e67003c00982828e471c5439880e900221c8c08e47158e6207d404e81170e2a0e8c7388e168e2b004c00a81c90afa045c3978731021e170418a82e90e2a16fc2de8cdd074a331c21f87331b9602f2399c62517fa1b5461a83c3189a0dd46344731802600443ce472fa35217a47a585f311891cae5c38b5517ce01245dc472997822fec5b28049172d1c9e21c91cd19b91c965a98bb717ca01245c2472389de1b0204ac095069a050232bc6570cb22fca24fc2b10572243a24ec49d093e126c62f449d98c2127463547198e320c9c19188ba8e33224419989b68e2f0ccc44747158d520b9418a47138e26273419988968e270c9c19188c68e231c44191833310811c4640983271039079e59781e716620ffc5de470f8996136445b470d91a20adc438470b8b02172c143470983b61c0e0ba801b0e091be602786ec8def073c8c28581204902a601a81a901511bd637984ad865a12b2379c80f06562612378c32d12d51bb612a827e8dd7072c17f46e390de229c023881a8dc327d41c78a0a83db07b443646dd8a56254a36dc4690ede37fa36cc14f1be5174e36c881d0ba6205a36cc5d70bd6217a36acc891852182463d46398c72335a2a7c54f17e61534878454f8a9e43c2369c4790979029e05384668da3225444e84d9111d126624c849b17511b3e345868f0b891b3620a801b081d1b2e1f48dca8d93474c34687688d8b1a748264693819201aa168c5e905a119ce1d3879e8ce311447d1466d870e1c12333c5211a2916e649785b9108503ae29d80ea8cb7094c31045b18f4e16c231cce8d178518d6315865c8b97191c6e545b981762772227c44f104516de1ad86f08173179443240b58b6e02e405b80b5129d16de3f6878901761eea2d8c92f06561f522d5d03f12e116a61ad86bb0cfa45022d3c38b0892135c244855b0296101a2d2c87913091676196893881131df4044833510651636463856b865225e22b0c32d140d157653a885b14ed150e6868d530a4714745c8427b845e3e8413d451f922228c2286c2bf0a130b1404044e7900206543c344bf839e184a256c3350f711166466897681c303841b9c32d2021062e1ad910081c320241958978817b1a3c3458fa11f4e1712057c4ed19ba42fc347861d015e13b406484f10d22209466e83a5087e37cc1d48cc7098a0e7405e80e106e6062c262869508b2347c4fe90c31c0227ea22cc52121610dce1d4839d03161a5468f8ead149e17a48618a4883171a64238851f09410386070896113fe27ac86440e18a3e11c434f84a0817b33741d2843f1be602f453b8a4513d6470450440bd817a0cb44a982e5064e26b205ec4c5073a1a64238852b094102be05784ed074a032466e843f1be601fc1d490bf198e13c405e8a5b1b9637cc3488a5706e6038448c8a5881c3295c0c585f501c23d021b9ca550db62892070c68f0d16171433b8c9d0c1230c4130825b1dda0ba40b780e083171a3c34585cf0bd217cc2e284e70ced02f62768cdd074a10fc06480af098a11647a084ed19ba0e9421f84c5198e032405783a90316116403e807f0d2220942768df323760324262868f0d161a4423d80f5095a098425f81410a120dcc7b5850d017a148c756830b21d10dce6f991bb097e12b40a085090d2211ec07a83730a4602f47b5850c8a4705c40b38dd102222f7225fcb8f16f212fc5c5450d96b62d7c25f8b468a132f1c5e68bcf097f18242248a00895b0b9c174901e88b337cc34888251bda28120c5ccdd074a10fc6f990bf198e11640c58a6914d611443158ca0831733741d2843f1be601fc85f8cc70d221a540c58cf909260e1c68e8a67144a29820c5cdf30d1e062c64c8ca1095a18243158c2f04b6480475685e914c112b668f8a66815f13b41d28cdd087e37cc1d490bf198e13c4347868b13d612b42e785e90be617bc2e280af0cee139c2928a3b097e22d2273ca55117a12fe1148a2c895b27ac254c695098a1ac222cc68f0c390ee61dc8f6288a71a5c2d844358d1a215a10fc0a7043d05660be8158886308b48cd442f89da472a215c29f1b7510a60c18140884f34543f844218fbe2ed2026c6050099) (ReplayFast.packedGroup 6 0x1260648048862b129c18a865189da01b218ac4a7100a03a42e783150c723ad218ac4a7072e03a43558805094e173c2d085991b5a1a34347881322aa0c540f782291fce21cc0c6809d0cee110c3284813894e173c2cc868f18da201632584a68ccf0d6c81d44a7894e1afc33347df8176121239ec55b078a120a333c5df0bd21cf433389e50fbe0cb439589728ccf17a439e8a6d066a20141ad86950cce1aec6ac8a5d0a3a3b7452347b5865a1ed23f9c32d12ad1fc689083108fc73d1421d91d88fbf1cf420f47b984b218823dbc07512551ece08883168f4f22ac26788ac8f3f0d941b380808f3b03247e545498a92061c28c47898192123a2f0c2e90bc20d3a3c3c27d0edf006413f473d8f0e1cf410b876e8f0f1cf4199832d0bd222023b7c333066a17a43c84747819a058a3a1d1c3091d1cf6253873d0ede1d0c3a3477d8042446a3b7c1f30b9e03a4321d15511be3ba436780330c8609046dd801d02311d0e0f986a90b9e1d0a39ec4a70d7e07cc35485cf0e7a1d0c3a3473d865a129c39e810106ae47cc6ac85e912d11d1e2f483728e8b0f646f9474385ca1cac18983170312358c520473d83e61aa42e78313158a0c44367844101ca190c04088fb006a090a043c08704e5129e2f4873c81af0e7406b84a68e830cb44b7420d88da083239fc32d12a91cf62f7872f065a0cd44bb8101100d1cee196897682030744080473583a236da399c32d12e51cc63b3802115411cae17391528e530d8c74d41b789e206da392c4eb1b791b4e29986d28e470b1c13e471580be057a380c62b04924512371c12b1aa51b768ce91348dab091c10945518c561542352c6450c8e020232cc1a502c6057400784290235195e1ec85188cab032c70743ff8196343a1fcc1d7232107de03b8cd2835701e403e81aa83cf079c07f81f7153a0fe41ff8a9a87730ee40b0410d9c5212540c7801b07710346068810d00421252314c05f11f9059634681648bd708f47d982408bc3448418a45c1837a3a8a2dfc1250a2d16f609e85168b73030c0ae45898cf21ac2270c5831d31036627080d88acb3cc41c3836c8abf017c1404551a19a197a2a7c35711bd153632a84008a63321c63d8501179512de2c08ab5072e19946d644b59c0604ec1f4846908ba027409682570c4112ce7018dff07d20d24310870108ba1276028841489370954458803a88cf41ac2af409981320b4a215c42b0692380a218c4431ae510ae1f480370c42160c6c944139bfe474434683e9006e39ec28b4409865a0a8a1ebc4ed1c510ee67c681628593017c3b382c10592390c0b08fd308ae23841f3843b07ae388c0a743a581460a6c16a41f783ee2a5a1c0c3b518390c3e2bc88dc86172acc0838ba085d703fc07d8ac2859b11b424242a783b23aaa086c0d1021a37c214ec0d109250a3631490fe845b13f41f64227893a2eba106c589090507d607d8ab883db18a432e41c9956a1a346ff41a1893a2eb20c7c01f223d052e12a876106a21a3c174818d0e0e37a208ec6a50701043e08785e10bda29f2087c8c70baa232a050c0a1160a4384647410d8d22123a073c61d0c460a9c12c40a19e320ee457e409d88ae1174040404987263c9a016c39f192d0026008809d009200241d18117029600b4050810d0066039a086c1f51cea385a073c09d0092052c050800f002a002408b810f0b7e0e8c01685c10da616f48ce8e5b021900b608b814b021e0a3405083a3002612cc0c085651b9a3bcc29882ff04fa06bc040800d03ea0baa004c033013a01240a580a107460054009800f001212dc25a80e701d2373477982ff021a00b4298410d8d7e105c2314009813a01240a580a1001e0e8c2de80150026047427784ab08c600248ce8ef3021a105c17f802d829e0baa004c09d00920e8c0a580a1023a13bc23184ab09da131400781c9092e03d42de85c1002600542be81e1005a07d47078081026619d40b18283021a105c7c182d906160f64779818f024a0834151822703da002444082b111b500260d085e900110836196820d150224248ae89e8841b0a740e2822d05ea218c05d820c853b24048138906845b07148ae85b905e9089e4718eeb1bb225e20f6c1ed110217cc75641ed8342376412488750bd6070411341a198b6219a0a5c3a30b7e072433b829d201203a4008814b095639cc08e414b8b8216fc0e486772012027c1d1829d045a0204099801101d20c0400780131b6e16f400a857d1bfa052c0d0811703da063c09282cd04c60a04123816308323fc41878e39065a377c421430f861e0cb478783a51bbe27721d2c0bb071e2dac5c1855117090c3e187893f0b4e253a187c7851e7a17a41c7872a83db0c2c08641a181d2385c215811c829713bc0d04049813a1afc1d28079013a331c21f807d00fe052c373809d198e0e9403f807900fa10fc0e4814b0b7e19dc1168011002a003c8048013009105160a28149028e2dba0a2c001028a2cea024c5bf19ba0c046db8677074a10fc03e807900fe46ec28b81af220e098c1408eff061e01240f68725078a1ca2103c561186501260f68b5f177e2fc40248b8e83db27ac19680ae829716fc0e48677045a0044804800f002636dc66e91bb0b8200542be81ed027e37cc87584f3082606bc20482071fe243c45c683c516ba052c5f742078812081c21890f10be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c80b47bf83ba209a3dec1a500b2058a3cdc1a5018a1dfe27890f284e311dc49b8f4481a31e6c4368327066a034426e87c081a30c9c19a886d098a03443e1806d0f7e297c3ca81010f96138c3e38271217a1f12068c327066a21b426280bd0f921f0c0688a5f0efe1c941c38ede8eff1dfc3e381951dbe3a8c1c381bd1c5a124467087c50162345c3de47c3864e0cd43e1886c81a3034452f47ff83b20e643ff486d90da1e32464cb390b41231627d84b8874b1d9c1d2855e9187336c0a748b582fa03b2453c0cf1e49226e6ee802121b921b652f8101064e02f435883350d2e1f2a41bc2c7106d21564da89b1051a23a241bc27d050632dc8ca482f817a1ac2413c0d31e491ffe2cf868f006118e62ba8c7e883f15fc31c410f883e043a3f5c29f19a10f7e26c83de8fd317cc8bc457d8afa38ba187c6a3061d1f960ee88668fc7157c51590868f071ffc3c1819910a915f626e88f885cb17dc2be410185ca040406386ea857f07c415f823a8faf13444ce42e58202072c67082e481b70e3c1c689910fae036c4f8427b802e004413d823a85cb04041728707839601741418281057e0982172c101004e0b9405e87071d591cd68ec83ef00fa04f43f14317871e0e343eb42e58202042e06986ea820331e4085810105ca1aa40f98313062e062439585f906de358c413410b82021afc08580bd10da3ab2085c0bd02160de434a8f0d0d611c1e05e87e90fca1374274857716da1f5a380c38f1321042e08586bf0201162602d8022821722f419384e909c61f1a080c5890202042a2c4c7010216162439a81b70e0e02f435883270fa713744d447358e0e02f435883271135162638080bd0e56162434a86b109ba1f4a2c4c701021602f427680cb092222c417f8387037a165c2c484e314e1042e39a810a8fa7229c4d4410b8e02042a3e6c4dd09d21faa2c4c0bd0b1202f42c889ca8e031c0439582e50d5207cc18983170312358c0e88e0f002208ea380c7010f9a1a5405e86b109a2137441b8f0c8f9b1c0445e84c5084222d43a1479b864e1f32380c0bd0d821e6c75688b10e561374193882f130e239c38089a68f371b04132872b117a1374274879b0fca1fa438087d2917b02f475648b7819640cc8094837864e06dc4ce469b81a603660e882fe816f1ac433c867b0d3603648b78109090a1efc05b883681b31a6c33d89a30f92036441e48b58d22454a458c0cb1d4d229e51a88ff1d62276a1a2c4710a560d12452c1d11905228e26c84cb12a5226e4e184cf13691c1e34c869b136906160c28706912b01640b748918276224428b86911689224609d8518910f075c0638e229103031c68548758cf61a6c34b910d132e36844e346418d2e1902439c4791c6e144c6e3906d098121be0e8886690d71a4425c4867819a0bfa42bc0cd05f9201634885128b37166c34791268c831a6434d89b08bbf0c9c4cb40bd817a19042e781dd1d5502f62ef85e9017a029419389c6894f0e4c25347cf897e073c6124745858e073c8bd90888c83177c05e80a50be70cb47fc45c78a3a1d12085c3270f9d02f632085c7017a17bc2f9880510ae0e6408548578bde02f40528290900b029443746418bd202f42f780a5139502f632080a50b9e219c05e86408e7b147436c46af952a3c2c57483c515ed190632090c30b8d190635f86410bd2029435785c70bd23424193800d014a26344df8d59135d190635f86410e7a02942e385e901960c9c41e89bf09c60654838806b135d171e43588570b8e02942f985ef100a074c437c327113521b6193819c90d7215c05285ef052121a61c3857c900b20142e34867804e475c1fa48578c96171a423c32d122920d626884dd142d171e2f480a50bde272c2e380bd8c8217a405285cf0e26072c7de8abf017a0be2417c4dd1345171e2e3873d8bd21cf2413c1f114811cf605286af864e0cd43e445c78d5e171c320872b014a17bc2f4898d13960c9c05285e911da268c4e4898b0e7a1afc4df473d8bd20294744868305b21cf471d819510791f9627484dd0fc919062f480a50901171e05285e90e250e8e32083a30b8d208e00c8f6890371e3c0b148178d1e093a14ac0e90529042e0e9810a8f27173c88844a78b9e1e4c2d043f386d237da052c5ef094e02941f9832d102d20662bf89e0902f0aac2ef917d12f91e9e2bf85cf102d0fce05283f30f4d042e2e780d302151e9e2f985ef0bbe2322387c70f0f4d205e1cc859887e7205c01084a70afe0fca40bc4a7100b15fc7504739865a1ce2052c6bf01491eae06490128f27173c2cc868d20291ce619a87aa8a8b2d845e8814717e90c5612d829b1f69038e6dd8310814b129c0528885094e029440280e302ae129c18a85cf05ca151218ac5df065a252449d882f0b4e25aa052c8050f2602941ff88051219039649a814e814b20143c984a7100a055c40b831501d203941d485cf014a168400e8738814b007c00a80a48e73004c052c0a502450c5625388050b9e0c52052c1af014a1ce240bc5cf09e603a418ace150d1e0c5240ac015023d1e4e19a8792902700542d047938be6177c3c943158d0e093a071c0e3094e3644253831503ba0cc218ac5cf214d038e2538397094e444c4028315094e173c6d685a1102613cc0ab81db002600742e780e3024603940fb81af1a06027460048138b9e) (ReplayFast.packedGroup 6 0x3374038800b18b22b941da8c5e897b004446284bd0fa644a477940db81a62d4438282ff002233841b581ad108e03c427a828500e2002c62c8bdb175a1e0c3f7828901b51fbe2a087ef18d5211e06982ff0022338417c868f0d161a4442a807501da211c1448ce106d606b443a485586d606b442a828910ce21d643a800b08c213ec68887d918cd21d627d807090e70b4c8f74867a1f236cc71b48558e3603b4423c4fb0a8d1c6e03d807d04b20b4c30f82450e3608ea41fc3210d7520ee84f85149063075c4334801871a0e3c4f941f58f7a07d23e9c2450b7608ea25ec4fb1d1a0e9c40084bc8eff39cc8c5430b861608243e9430b86161dfc1e583d118711dfe56d83c315ad0c2e1858adc853b11d414e43d598ce0f1c62c43d390620f4c1ea83c9079e2bb21dece191e2e0ef43bf43af90760ebc1da83c718b920ee62b8adf077631523c0c78109be13a44264839878e0eec61b483187a620c41e583c3160920c657983d11901200603e80ec87a70f4c40083c5078e2c22400cb01079a327a36ec63b23761b7477943af95c20ebc57147db84b2188a3ecc7db1002112c3ec482f99ba39bc70247e5901e179440441f5957607d407d8aad15551f6e22484510fb5134e7d284d2843f289c10f8d3f1b951f4e3e98acf079630723e9c3d107862b2a002c0050c3d1efe5788f3315f51c06380899487a7321463e83d315dd0c2e61d8c4a84430884104820f15b90886568822118250bae175830a87030e043df474d83a61d34708427584ea432a3a6c01f0e991efe5678acb075e2b321c0c381078e0eec60d43818702307a357cad7075e2b62050c6af01411ef607f87bd155107d60fa8aa88f7b0f1c1da8bba8eff3c5c788471794a614ac53540d381a60bfa269c4d309ca13343fb44d39006134c52246d38022004c17f465184922402320c4491425136678281d916a10f7e1c781b79f62163a080c6ab09de03a436940f99e4a0e4c00c903681a3069c769406f818a1ef2003c64107be0c9c00380f901a20ccc44c81b700de04044d389d3139e137469843df81f20c9c32089c9000e03441998899036e1942003c32701f2034405e89c10e2e001c320833308522264477806f21a6274a003c32701f2001c41f89c1032a03444e4864107be269c26c83331132040452189ce87bf27041bc83df20e226ca38bc32701f2001c41f89c11332133e0ca84e32119001e07c8327099e034405e86410efe269c003882f1365194646989a6899f0c9c07c89c1099e03e419380d11a12269c26c88bc8c8303e448d44cf81f20c9c4d98699017a133c4e0429386ea197a07cc0d10f7e02f43f280f908520a4a07cc7e5017a03e4149cead0ca20a4c19380bd0c82040426e87168c831f4c26e88e7051a269207cc32710721f9407c80d10c8213bc14987bf03b23c144398ce105fe0be41c380b105b220c426e848890731f9407c80d1000e19023f2c293017a1f5e80d87c189ba3ab2328c6bf01f119063e08293064e02f432088390ca21ac43f287d68ca31efc3e08641017a01bc32848398f821efc06881d9190520be34c84cb0d611f06149901b064e211c2658699105d0a4e3df80f901a202f414988b10196404c3488e1f0d2a194635884d10e310a4e06887bf017a0a4c32885030a3e1f04442829085270c9c05e82928f3734243cd477f91621dfa3dfc7bf064e20e43898101138e15e4319860d1d16091c1ab8de1131920e606887bf017a3a8c0de8c82906320e44c3899f025645023f2c4cb0e32040442a47bf907603e406888b709020c9c07c80bd1dbe0e1c39282928b83032479243df86f232c207cc0f9064e0f7c2e087bf033a22f22e0c3df0b8220c477083df017a170419383330fca067435845c187be0c9c06880bd06f2190465886b087bf02f42e08875032e228c80d85030d620f7c34b83870be622362bf85f70b3121d62e0883ba0363b8424045c181f20c9c06880bd0b8219440cb88470bbf1a64267c4cf0d6117060cb84e309020c9c06880bd1dbe1ac41c386990236211a07cc32701f2067407c8327017a1704358867b0bbe26844c988750905177e05e832701f217043588697066620ec43a888d0202177a43ac0bd0d620ccc1c587e5864e1f9241dc327017a1ac41ef87e5911e040488645c1832e244480d838b07bd03e607c832701a202f42e080cb0ffe1f9468288bd098a38a4271883b132623ac4dc898907ba04ac1248f7a8c831a6438c81010c8120f61c384068b833e540cb40f991b6170407c8831864e02f438988dd02023b944e340f991b602f419385c106663a8c0de82ff0162067419380bd0d6221d407c8101111d170619380bd01a2236c44b80cb1a0a1704474883d137e265438988ed131604047bf89c702563b9441889ba91d33a8c0de91908b83032c37591910b821c4a44bc8db064e034405e80c3066638ec46b8d0b05b206f4751898b112e1bac4768e8906ea453246ed0ab13450a4e196891521ca0a4a46dc911103e1202466c58f0cfe121a214c0c705fb076482d82fc823713b46de400789de0694061816302ba003c08d800708520064711400789de370429980070fe921ce2998ce110e5228e0cb84d9203521b60ab86c08f971a3c84e477f819606943bf47c789ba13444a047c5802e40da3e1c8a31282133c4a247c18c563ae2037c06f03a6)) (q (ReplayFast.packedGroup 6 0xcb415184d50d360dd471a46eb89ea1b4c13286ea8ebb13d436984b91d1e1afc2d986eb817a1baa2d9c32d0b650f4e1e986d28e9b4354246472b9c5a1c6e71280c909f11c3e26e87388e1b445c358470798da0cc2375c6970d611b4e36984f50e7213742844699865a1ec234bc6990d2e1fca369c4f5097202f436986af0dd61c0648e8eac8dd716ec2cf46d389ea12e405e801f0d5e12a42de44cb8f0a132c43d46af8a8a3ab234dc62b0cbd194606783b88c9f048c90781188a8f17dc8d8411588ea13b435580e90a8d03ee08a80fa8c33204c12245bd81d220522ddc0e909de107a1e8c4d111550f2e1e583d11d9516de26889248b67138c85b455387d22ad401d8287088601f42de4545865a1f1a29dc01b02e903ce09180f3023d12e627a85090972154a21bc3e9156a0a1c21b86cc8a1302f475642938c5a0a4c73c44e787b2139a27ac2f90d1e301417f44e78c4e381225dcd8f02c502f62e78de7017912e61e9800689630ccc3c844af80320ee224fc49f0e19124627684908957160c8fc447387ce020222fc45f1949119619189d088c307042c843d58d1a187207cc76b01f10f4e1cc8704879b240c02389fe876b1c3c46088bb098e22ca1c1c5e507bd0e0661f88390d5d0c5e7fe848686073d4c52841ab83562a0217bc5d514e90b9600b8174857f04b430f42a192421fe428a428999a208ea142c0211c49002e081800a84b7110c143421f8c5a43fa102c0a51d5907f61c1847283eb01ec12d920883d70d34904837083cf0f441df8ca31996325a0e9c48f0eba1a2486b417d898a36f426940f382fa03ca0e8d12f05a5072e2c185cb0fb5034e0698596835727a41248908835336743664193806608ea0b4c07f2061002e437800a822f3b7c542410b946e19444ee4107891211fc24140ff80ee01e432740fb801e045c0b140f185420b4a005c8a5001503b651191e4806b00d40d4812081b31324517408d856e0a2a03ac075011a28ba069ce6901ed02de1ad835d130d024689e8e69150902361c5838f141901d61c6838f13f101c653a85251499002e369872b06d6024434d80b701a641540e586eb106e1364348868b16a2005c03a800b00e20234210918b0a7612e421f8e8d057e14243e9408d85d6316457283b50f06317c18b810b198d01c603880ff035607ac210877f0505002e00587a500e213a40f3856f083101d626c801701622d441b590f9116a03c40768db3228e01d403e85710506119422382af0502105c81b8619011a03643e480fb0fca17bc3e640fb81f6198c40740fb8cc61f3206cc7ef09d21e0426f89dd03262882046c36b001616dc3d284e90a8a023435a810717f1034e06c80b70d360dac06981d305f22d4430986910d160b9438283d5079a001c32484b90f4a0a3c2108c6e81a7007c04880d30ade024435f836b016e1a6c1ea80710016034c048854b01f6116c00b81d122a61a440fa81ff18b22f6c5d68ae502d20ed45e48c5f051204f20fac4210217158c25d841681f702dc34d83d501a602c404891530ac6462c21081f481a702dc1e9808b01a606ac45a8f81002e07ac66881fc81a702dc04583d301221afc1ea85fd00e216cc2da801703a2454c06982d92252187c14240b78d360244085856d0dd6072c5a884d9106e024400b84c506d615a420c820503ce03ec10f80b71011087e10f85e90fc9087e05b83df0fd9081627b836b096208141d7410b812215b406c874d003e042c04885692129042e34d810b098a024435f80b103e907f60e880d283eb0dac0f380fb016e1fb484087dc816f02dc2f785e9100d079e4c687a50bd202da085c4f706d6024487c9167096203b48a3868f05ee01f41f6810b000e1e941d7821f2341042e03a84bd0e3503fe5d680ff15c9034e1b58245047617f47c185bb075e002c47287bd152102460698007070241540e582e70da620dc085870716a21184048836b1a22203400582ea81230e0437581cb0216005c82a82e70da620dc069870708c213645a8836b035a131427a87010c9207f40fa839d0956337c04885cf04f60abc0f3800b0fb22f6433184e683cf0dac07d81e7131a12bc1ef85751e3e27da0fec4f5096203b403d81fd08c206b41814701a0aa0b9c0e582bf0e01042e08583808e03098414043818e561a6c06983810da6001c6888701101b0dac0d687a50fdf2b940838bda8e03002c3d187d50fa22e7440643d5a2ce03c4076868b05ee21ac03a828887031a6c27d428980f6036c3e98872850b001c00587a30faa3a24406421f8cde19d412240d381a641540e586eb05ce1b4c41b884716a2005c140828304a60b1427d8381035a01c4005836b0d161a4410f83cd097207d414287ef051211821e6c3a91d1a462a10fc21f1a220baa1c0c36b01da289c68882eb040b081400542eb87aa2b92102c3350f490246230836b0122002c3ec8c5718d20f34571409186d60244175820501f70e0408380fb154d0e065cc80ff156d08164c685e5040a2e6c35a8af486070dac1d78381131a0c0c1bb8abb17be0e343804837839620dc2fc905c908f042c06941f586d60ebc0fa800a8f730e9c6bb8cdf00fe1ee23e4cbc92371034e0e880d28f07202419387c8897b39ac30e40db80f601d416940d3835a0bfc17c8ce10d221a2c347836b01a62d4400880db01ce13ec68884bd01e2) (ReplayFast.packedGroup 6 0x45ba826b16f50266684800b0226026438089eb0f8225c44ae855706ee35623e0caa5038a390407d87b3871a283a380c00b018a38941c386b19d9a2a9407d897e8133342400586b10a8227ac04c898512e23adc49f40999a12161c55281c5070e304404c85fc8d6303147128387154a26142eccca91971085e0e28217154912a61f480e6887f07143684217a0921b42089c103022602943e0821704ca044c3d643d18d7e12b210bc7cd0227085c1e881130d2610fa1e8c1130d2602941e883070d7e3ab419684dd0bb10f4608982d18d260294380411385a2002c0898205066613741e843ff8c4e18ac25582a285a31ac4089c113014a12a43ce41d38bf205947cf4113814a044c0e98d13001603ac0de87da847717e48c341d38d62044e089869901d613c401080c90929044e1ff80a505a103ee06285f903e6090407d81d2813307cc35480c507e612543468691198223543d98113055a058c04c823a85a71aa40f9803304760b4c3f2830502221fac18847e5818a341c09187eb11a90b4e06283f3092a1a4446a87b323c236fa0f7c241048a07bc1698cd123c11f6e2c383330fb3025c2cb47d7a422464a204c38f1d990b1600f8814847b102443d40a9839a08f202bc45b00ae0b1405447d380660902339c36f0ff201f433941819bfa13b408a81810026464a3c6c1cd00661e3208dc0e909da046c06488148f831f0439c47cd8a121f260528f948f5b1eb410247c7912a1b023dec1a50c6d1ac605286ae8c8f12ac323864505ae0204286805701511a5e34b80a50d611ec6278879c855b01fc1568dea8f5707cc46a87aa8f2307340c9478d80ba03241ca80228bb325344a4862d0bb11e0e90180808bb317641ba8d208f033bcc8dd863722ea0f9c3c7477f803e4592385c05b1fdd067e55088e107ce1c9c0cf870a8e4f007c721470b834e14341298ec080ab105430e862300aa3dc209bc1370a6e1a9212dc25b0c390a1e705868d050d1b4685a85908cb7033c8b2463781824592218c61f0c3a45d4239428787d22ad48e88139112210c209bc3e9156a04dc3528286826f0fa409b851682833b440a045e99fd6440a1bcc5e9064e196c005878d0d2a1b4431b8379195e1ac231bc6371d591b4632d800b0f1a22dc83c8eac8cb73ab432d84d10e19196e3eb869314bd07860f08b328cab04ac88a463786661b422f1c1cd0ac116de0e2826c8b3b11dc412456180ba05d21d6c255218237941a8866b0759153e1f484791b921c746ff81870a9e105402b8081025a196a2a7c6690cb6027229dc3950969133e235848e897f0f6431b44b180ba0a0a217c6271b950cd61f4803b09361a342094295870e1242075c0bd01d60a5419a800b1e990cd605e80eb0b3a0a5625f842f00160a5407580bd066a0ccc70784b1117202c432a8e09115d12fe217800b01d602f4389442f817a03ac217829508a70cb44aa8409814a410214ac40901d6002c05e829488130cb407580bd081220b42678968885f02f407584808813099419680bd01d6251c24080a50a8d0a566db871281d70a5421780eb081110be07585e3085e1ea42768561036a3a3a217c0eb065a234c49844098bc60294196904112650786177859081d7178c6db80eb0bc602940f082d18b663ab20f0c2d101d6178c199832d014a1c042178dfd073a1474756887f1a2a0d5c1ad874911be0ba40f081f308a624a2168c5e31b6e03ac385850881d703ac14acdb70bc504861c8848681d703ac40f840881d703ac3bf829481d7178c14a80eb02420b4435481f30a2209941ab8782852b178c075832d097e029475684c505d214ec074874906ae348468a86270a3a41d414a8cd70e4e1872075c0eb0bc616dc1988cb5153e14746fe854e8b6f178c0528ead065a03ac3c086a903e609942db835b0f07166c690478181d604842f182d1865a3a3c76782d112ad1dfe132854f85a221ea090c5e3014a3ab426281210d52160c0f98ee30d221d0a090cecf0f6903ae2f1843f065a12fc090869101d512fe05284be887f234c3c240eb814a3ab426286af01d203ac8e49075006a10fc28e80811a2a07bc2a74121814a3ab426286af01d245543a482a91b7600cc090476b8c4e47723aec35b0da91c9627e8ccc8bc7178c1fa8c830f1917ce12388608bc7002c2f181970e16147a2f1c6bf0bc50b4626882d08bc7002c148851f1d9e17cc00385830bc60e34274470d865a0c9c48a470b89c60b422d7c5750b5e390237bc07b054a0afa369c57309d1166e31384aa8a7b1a9430f453b8f8e3ab225fcead09ba23da1f9cd0907e512ce0ec859a892f12fc37b442b892e0c8213dc01d04f5104e259842b0825132e03f870a8973131484943d384aa14ec1728e250a7a1a3c8258760817b0f4c05e857f24021b4a05ec4f509720f4c265809f017a3ab427184d11fe221ec375c3990e491a6e1cc8e2c8d3303140d284f1060a1252265c3d3097213d4265809f0661151e26e838b0e19132e1e9857f0b3e0f4c27a84b9017a0e1c04f87850a8e132c386454781d21e141c3801f0e1a131440a409f945a17dc2a381f3218e090404f80f08a130cb486d415b8f1e056a182c0c1060913a675c8d2b09ab189c89b43d387a6135428484f509d2138c34c44d589ea0f4c36982650f5a14221e9c75d0d821d741e984f50da6099405e86eb0d2e))) (q (q (ReplayFast.packedGroup 6 0x42c18380010226074413882af057e0b5c1c782851ffe0bcc05d84c50b2a02e433c8fd90fe90afe2c380751ffe131414280b1017602e40d291ea850b121c414846d22e109c6005898504e2238a0e8ca391202287434f85e521fe38d40e8420d930a17444bf41e982161afc0f4820d0226161c0bc800b071e3b34144897e848318e44bf420d8002044c12041e982161afc08583070002002c0898285057e07a42f2898514a60b74264869f04190afe089800102160a14183800b057e26144ae84c907050afe089800102160a14157c38f0513165c17988cc850b07cc18386a914723dd450e869f050a38d451b4285943a1a7c75784aa84e3002c2f286a9060e07cc1ff90fe84870e3c05f4241946628e437d89dc847711446b241d18b3628da085c10b03a208ce2ea840883a3042c1c781130d820744101800b14ea25fc26b8ffe840703a40f985f90c85074e2fc82428217000408986c11452074410181d30016253c07489010216071489e8a3283a702a4519869d03a61aea101c35704663dd20e9c51d0a423b74510410b83e617e40f08ee921be3e4451b810b0c4e45120e8c1d3071e07420f7c2e91bc9074e00081d10016044c0e941e18d5207cc11d41d3a1d63ffc4b8817712b9074600081131452287487580f0836b030431441a38aea07820cdc46d113e0b320b7c38f1471056e26680f0822f1dfc55040ff837a1f4a078c69f0a4a391483840ad815a0d5c1ad874905d227ba056ca870d3a1b1435d8a6b0a3a3b7204cc9711e9e253a048c0ff01e1000600086bf0226000404880990b0e09940bc85fd019213c40058495070e0ea40568b8900662e4c1df8aa2813307cc3c880c9055e13c40f99013092a235400a8357024606441be40918226000406484f1092a0e1c0058587008a05e405f4045a0261a3434484f1092a3a9c0f987ab00420ab401982890245008e654864114f1000606480010f1a008a000c0230d8202a40ad8001022605bc0488e25008a02641748c8d1d9e2842048c2c7070e02440de8e330b9e3b3408b416f80461b04054815b0002044c0b78e25039a0f4c04cc0451d9e02620b7c01b02dd02a616381f30bf202a2056c5971d9a0bcc4bf40718066048a011c0c902261b0403880ad1d1e066c4f585410016008c2ae81a3029e0e5424a840f098a37d20d1c9eb050a06d40d18e69070e125481b84c50082155c1bd827280471b040388023072a2094344868d02660744028c45d00a210620e8c2bf025a095c239861c80471b040118070836b068c0e280ae804700cc1ca88250d1a008c00c84190cde19a48f182590c3d008e34684bd07ce008c02881b51f06187c3358665048906d646a83a1217636d20cdc0c908ee20940384165838a39a2086cdff156a00dc70187b7030e3dc2056c6c10bf2059406480ad033502664ff8a0913b221148958a0480e30324360811300160264038810d02b713b42de8490821b01142ea80bf1c8204341c688f4808b011453a407187ae38a471284c5070e02fc03882f6813303ec2fc815b13d6066c0de80210131066e0f987d282b707cc2fc90610fa5026624981650b9e463404c40bf817e3b34485410d838a162c5b6893e81f713b40da40af92e202564ae8f53125d014e4ae903b12cd00063e38000808b29945078a4d0892080a000c0010226011404a80fb1a1241844f580af00a503ee3d781d305ed02be0de80c5229e008424a84c506d902561f9804480a717942ea8a6b03a62992022c001022603146848053008a06f405789eb229e03ec3488095148a296c81d850706ae0d6c092834f13c502560058113015e34244f58541021a40b40f281250a0e259c51f8d5906ae0dd404a82470b6d043607d80c51a121944010815a81f70314056c0210925014e68481d0808b0004089800b018a34240a180530a8203ec4f5810d08d628244b8876d148a296c81d81c51966141c1ba8b7504da09cc1ed80ad008a066a086c0fb0d1a11ac2e780c51a12002c4f5810d001a00cc12281ef055e19ac30e861f07b2091c28285b712cd043607d85cf006609040f98d09018a04340adc495098a01c62ea8070821b0314245810c81f703146848d07092627ac0ad8a090f5e3b3c07d415b898a155c0c8830480a700040628d090226389423b82d300a6056c13842d38f5e175407dc0fb14e9014e09280c51a1211dc0298e25070e002c08982d30b121a04177859482b7146441d83eb00f6056a169c0c51c52342423b8053001613140928589217215d403880fb05a501c650780711bd916264ae892f0a4a16a2181c9e3220225c20d1c903120a199c4794001818a000468483030a8216740aa902d0b121a341ca86c100b6058c20c81a30cd210c22cec001060616741f946518d221a3434481f31982357415688768b3b00643284589818a20921f9c0c500660e542c44303818a16740004285860627b205fcaa51d9a25fa000cd09022602fc00081d183a22414483890320760d5c1ad88f31ace09ae1748ff683a303146848e29098a241c4818fc511e902fe68481bd015e27ac2c885970cf215d41c383f301321eca057c0c505090266348902b1ab90006062800b022602642628495070e1ac468480c51c52150424a848f0d1a050c23d80f5001607fc0898301223e0c1400d81a31f1a00340e88217066e02bc38f86e9017e) (ReplayFast.packedGroup 6 0xd404a811b027900d601780011fe21b0409e8113006a023c5fe806905d205f47c986ab0f161d2409982a906ae06d47df85210d7619ec76283d907ba081c04e88e0836b04e41a984bf0e3905f61748001022635641ab834f17c204946b38fbe80d300045fe8577022601a47c98d090fc20a2407f8ea3070e081c0de87e280d3044c00080691fe1023e01a8001005e1b0409e8113011e0ba409887611bca04e41ab8fbf207631b47c9408f806a000401786c1027a044c0478d090202081c07f87e08203153c0da408f80023fc40898f9300d30ca40e3403580021b040178ff10226413c01a82e900d22ff475181bd05e63ea47fa8195024a01041a7907f050501a61748001027a04c46368de506ae35647c9403580023fc4089904f005e01a45fe80351d4501a60898001005e01a40be86d080d33fc4827803583860bcc450819506b6161401a402f80021b04089802f1112238c0e082b100d2023c006859104da15d41238ef312fd023e0e082b1125e0d6c75182a30b221b54136402f827a1b040008ff1005e044c0808cf10372003404782e90002044c2c38aa50b2215cc33f81d11f261e2c3a4835704263a543c0807483a33d9c6ac862706ae187430f8be103a106e60008113020206e48578bfc838f3d4c45041b9822600040808cf1087e05f62c882f10371023e000813d1fe200bc08981011a1203147c985250d3e2a9410b86bb070e13141ab808f092500be0898001020233c409e8ff11d462ff421f8aa50b2205f405883870ae619e433f81c71c4a00bc313861d0c3e07461ec82471d8a16dc15888be82030ca4438406991c625c44198ea30b220a8c2b9867f0aea25fc8dd8ef30c760f641238ec500d204020e3c6d10b2e02c414a41b9865222843ae8860834702ec166417d8da21f8419480bb103904fe48080bb104104f60008330820324fc55a896681ff0e4414440ef899a08ea073c5e70d3a18b42d740d7839a034e02c8174806b09740de82830082054a016c58301ce333427040018226002c0008035005a015c06986bf01ae044c005800101fe3eb437940d78226002c00086f3071e179406b8fbb1e620a2426f87ba81af370471383d91a561ea2069c0350d7e044c00580010de6044c0058001005a015c2108382805b00b41328034805b00d435f80d30002002c06b8113021600b4089800b00021bcc09f80f681af00040f985111dd20d9c07740d38226000401a80d70016042c069800b0201034e005810b01ee1a8c0698fbb0a561afc7e686f281a7002c35f80f70de6034c09e821908961ea206bc0010226002c085803501ae040607f86bf0d3e1bcc3158ec70d6e0f6428e852b1be63eea06bc11300160004085869f03e61aa401a858302023eec295847120761adc1ab86270622035c2e6402d8226002c00080ff01ee042c379864902fa044c005800101a61bcc07b8633021600d42c3847703461ea490185fd075600b20d1c63323f904fe000800b022604fc0becfbb0a563f3a09fc001001618b409e91fd0f5104f623b8dff0a3a3f3a080c1f30d52160c7718691020201ec29b82a10fe21452080c58303e61aa40778311055a0dba01ac113000200d4080800b01ee002c11980568203040436081130016000401a80f70b561a7409e81b90f52068c07f863302fa04fc35b41a3801611d407b85ab0a76068a0dcc1130016000401a8ecf01ed04fe39e8fba827b00040058113006a04fa080c1130016000401a80f70d3a16ac08080ff0c6605f435b8ec70b8e3eea080c0010016044c01a80f71d9e1ea408085ab027a068e7dd817d8a42175434e8ecd0d760e1c0be816f86ee38aa09ec4751bfe380c8b6853f027904fe07b813f1d9e1ea209fc10b01ee0e7c27c84d30b563f940d68089075206545f441018226002c0008035109603dc27c85d50201042e4ae832b0fed04067668387015e123423581a281ef202c195897e81a71bcc10685d10656202a01ac03503e61b042fc83a301a614441b283670bd623ec00981d281a71b040008113001617e40f080a901fe15dc2d580d3065616c4471835b03321d44775837d088e425c30640d38faa1eec80287a2806b00040058113006a14441ab80d2806b00d4089800b000203da07fd029054503de057832b1006409c3f640d381a60cac85040d3900635643fb40b98f460cac47140578d661fb201ac00109f21aa40f987430d224362000c10b0d7e07a4069805705d2042c08985870bfa05e400086ab01d213bc0808749026600d43cf81b90a720694260813f08821d841478033194e079c586400180ae161c0bc80010016044c05c82af130a09044ae40d382161afc02b81e905d2042c000800b0226161c0bc80d301d213bc3a4803506ae1e7c05f81b902de0e3c0c88fdb1201034e2c381790226090c05cc58702f228cc51c86391439015e08586bf03d20744288836506ae1aa40f9813302160c1c000800b02260a1406980570c8e0b5c3de80b91ab6257205cc587055e03dc05c80bb01fe0e1c0b7840f07b2182a07fc487062e11ac3c140d3822600042888357050a002c069895d04e224fa069c1130b0e000403a81f30a220d5c14282890b9e071c07f80d2838f160c01d8cdd038d0a1651c8a1d0d3e1ae4313862b22a228da0e8c10b0d7e0742138c4c920f507460f4851106ca0d5c354813303e6)) (q (ReplayFast.packedGroup 6 0x20bc5ac8b5707962a6411b8239167e2d2c179837b02a5060637980b901ee18b42ed90fe808b00bc000804512f21afc0009035060e29f4541817d82f20a4a01ac0010069011601786bf008904fe35f802e808b0004180804512f21dd43b9890914962a0c517832b00c50116000802f12f240d409f80c9008904fe017800112f240d42788a8312120adc0bc879d1d3e283206ac85f10ca211405ac5db0c5a3ae2059c4f7016a108406a828f0c922e52030c39f016500260078061001104ce0de824704d900d61ab85111fbd00be01a8ff1006a00bc09982d10a1104ce08d802f006a1d0400091830bf602942d9864b075247b409984f319220e7c3784133805e000401a9183023622143a04115865a3f5a002c581000903ee31982a2815b0ccc90640358f9200be017811b14f200d47f880fb015a000453985ab0d2604ca07dc0010c9629ca056cff114ea000453981570bf616ac05682e90e9238541ab85811f1102b642c8a5b13c60d6c0958302806b00bc08d8a791fe2291434f8971000229cc2fd8885145243ac59a402f806a00bc0ff811b000202b44bc8985027e11e408a8035005e02b408d8985027e1aac471800112f2055c41981ff066203a43498195049e43ec84682d905d224fc49780fb06b63a245fe413f800225e40ab883312ba04f62669072822b17d451691051ca9025604e8414806b00bc0ff8035012a055c05689671066148408a90fb1f39045609e8115066104f64b3895d099a2864861897e815b0ca40174095800215ac0174035823600bc0ff85a4805f046c000802f12f222244c28157106622144a785a71b2224fa017c0950236000401a88d1118e055c40e80ad1166135c01784790b4e22a409e82e91caa1c1a09ec871114203ec46782490fbe377c33f81250cae184207dc581095100be40e88b3017600ba056c001118e0254056869b09da0cc2056c4770002231c45d805711520e4c38d91d280af13347e24035812a04f407d8035015a055c02b82030267055c2fd86ab027e04cc0ea80332226186400f82cb035e193a02bcd1109f6015a09fc47901d217ec0ea80330c32478c339887c815b04f401a811b0de6027c0564035827a046c0be8157006a43ac6c880f1143a21444ff819516cd00d609f803482fb294c0bb8a3881f7025409e80fb0d3613b4442811b0de503ee04a813d023603ec266888514a503ee04a813d0302046c0be81570e560e1c07d8525120627fc581885081f7055c6f680fa82fb05f4529418187261caa0bec0231ac904f6000813d098a13940768e290192202209ec00102362a0c09e8a2f206a05dc525820314fa0604540817d1d160ba482141818002080c828847903020ba43a48357082628342d386bb228621720c0c001040641447ef87b91fb238720bec1ab150215e4319860c827b000481a8693000203c4525409582360254444898512ce00044bc813d110a43ea09ec00112f2055c09e883280af015c0d6808901aa2dc20b7c46f0ac9025608d8001012a234446388bf02ae2074198813d09ae133445988bb022b06045168e8e812b046c0b78095022a131426b84cd02fa221487580e9083e075480b417d9472294c04f8e8e822b1b040ab811510a642146c88a04822b055c2908ded1b2203ee7ce8844812b00045318095099a03b452581150d5603ec09990511fbe413204ac00102362a0c00080f114960254101905082df046c00086f31f76148481a8157011205bc26284e51a22044c3ee8195089215620b7c001206a055c0448fbb027b14847ce413180020dcc3499180823f17dc40c409f83aa027a08dc6530d81044e0ea86c88203160455a40dd858a167a059c249185502be2ed8292812b05bc826408f8872106a031c4c908da1f7c34f82b7025e120c0cd82cd071202cc1798cab04e606ec36386c30dde1b5c0258f291b2e018c1be8ec90cc6037435a83b3094901a61bb86b880a711441e04035920e240c71f89008003040c000402f918222cc71f88ba8013005c0914001806a044c000813d005e014c44485ed0b0e180c4c284db01ce25fc3548e9f127e1ec44a7838f036e163c26284c90ae619fc32f895d090e189c07480b10b861714004811e80a70004017858700a61afc3974053805e1afc089800110f2014c15787e080a700bc09e80010f62081c1c68edf0b1e1b4c5fe40358d7e00be0008113005e00d42f68888806b04f400081131fe200d419490270d2622ca01ac0011fe2056c7c9402f806a00bc0008ff10d8204f40898069011e0ba402986ab1a121e2c3a48133129e0aa408d8bfd012a47dc1034095813a2384550814f08761e3c3bf405392ba014c5fe809502ee253a04ac0c50aee03c425c858e80a71d846f2813906ae014a047c069000200d4017813d0226023c684809517fa15dc7518edf037a0e1c3f191f0812b044c01a8069027a023c684894f005e1b0408091f121f606da047c113006a02ba034c001022600d444486c1005e3fc409e8833032a01a417480950e920d5c047811b85d204c463640959fe2257434f8525012a2ff476f80f10d760e1c262809906ae38b41a7913b12cd025612a908a80d300047f88113006a20cc0ca8889125e0d6c034808f97fa3a8c10a837c80d3044c0008ff1006a02544978833005e1b04034894f0caa259c2a785a7040d01a608980011fe2) (q (ReplayFast.packedGroup 6 0x401a802f0066002435f8068814b19148ac4035806a21b400480350d8229bc0178035066202bc07486ab102e00247c3802f015e0cc434980e918da0ba4162801f014a005432740af805e036405780b302ee3fc206cc87b0fcd02be01a802f001202bc7f880d903b6081c05e8fc50fcd036619881db0b8103562bf8faf001102ce3c287e0815f3fc42d984cd0fcd02b608a85a4815305145e28145166e2da2052c1f7022207e40714045808a236204fc02f066102460ed85a080d3076c1cc88c8808b1efc1dd83c718ed00e63469200806b00bc0008033815a1632017c0330d7e00bc0048039000200cc01780a5001202a4399918309c63b92017c02f00662254004402f801200cc16387cf000221740008033001200bc07080a914e6065474780ed1c56298c76e851d1f3900ce0048033006a00e60e780bc806b00cc01786c100020dcc39d84ef060e1ccc316900704963d02019c009006a009c01786c100661bd40578044806b00bc360800108b20384183817d14f900be01786bf001200bc16387cf006a000403480a50bbe00e201ac02f0d7e002401782c70f9e0004525800102b629ca017c009006a073c05e802f00121b0401a8027039e027c04880b3150e2a242bc8a5314720a3c1cf86a3016a16842e785ac816b0e1c67b40b3892e0e1c5298cf71471027e059809f001200d401381cf01aa0a3c42580d90b3e16842b985cf01b6213c05a40db909e28cc0cd897e81b30e1c06c80af016903660578cf5146502ce0048035004e02cc06ac0af149902ce0048035039e379c2e7809f004e02cc14980b5899228ca059c009006a073c6f385cf092e0e1c04f802719ea0a4c519409f805e002436080350123073c27883990e9902362c09200806b00d4048800100d202d4236809f040a04bc5064035816600bc048800108b213c403480d509a2283401a844b02f2086404640d5800201a406a8205006b000401a903b02a2298a06ac06908b217f40bc808d073e18b46488e6f194d02d68c08a2e8167000422c806901de00e2048c091005e1ef43604091800201a4048809f040a25e442e81a3145d027e41a80d8812300bc3d886c0811b1ccc53e40698e7e292a01cd18314e500be004802f0072009c02286f50f52112c2ed86f50012009c10c804480731b040178009004e073c02286f50bb600e41d4862d114e108427b80690c92324c1cf8ead021501a60cf84970ade1c9a01cc02f001200e42108027008a1bd42ed80691d5a02ca034c027008a1bd431685810aa63ab408590531f7500e637a8009004e01140e783931e4a1da424b85a10d1e1a1c01c83571fa900e62f08038808b1ed407b4039862608bc13d402f80020382004c001005e002401c804509de03a403480ad011308c42dd80dc80d300bc0228039060e00cc0228009014a0004098873309ba3b92022c009047a00240178039008a01a434c8545023e1a5a034c045001201a40ea80ea80d3011401c8009014a00bc35784f1022501160008453001100e6004800106e600e40ab8009095a00240008373008a1a540178d1d09ba1bac39c40458f5a002201cc009005e0f440048039008a1ea404480eb037a0232022c045040a0022022c00900020dcc19884c502261c3a01cc32d0f2d00260228009005e00e419884ef01d206943eb4039808a002401780910fce00e434c8207122e1f8201cc009005e024401c804502ae0694034857f013e384c784409f801200bc0488039008a055c0d28069016a115422d849f0b4a027c3f0857f0fce132422380d51682036c5fe85cf0c69036e2bf813702010356798900b0cc502d601c8fd10089027e0628393238d01a63f3869f093e0b3c300910f0c920a3c0348bd68123002419840458072002401783312146423c022809109de08c4516849f0b4a027c51683971191024602280390c9601140048039211e428c24f85a50122027e103844b05163a7c76581bd0b9e21a2048c0090072169424f82cf0fce01142bf80911192166400985cf013e111c331409f861a0e02048c387072633dc3f04045805e002401c8331008a1aac27780e90462205c06e4045801200bc01c8331211e428c42586bf093e169402284470122081c3318ecb0516173c84c4045a146169424f82cf0fce423c300804500921f8423684c90fbe25fc871821e8123169424f87e70c0201243f084c9166a438c3314045840e1694300804508964492031c019214d011646588d1016a22a201cc00900021632004c045013e04fc017804500120604019c5bb09de00cc70691be806f13ac0364009827e011404f8009130a25fc871829280130244004802f008a00e403181a514a628e4264846d150e0e7c34f80d5006e04bc5094037875200dc324828f17da0dec1bb8c4318ca036c87e8d6281ab294c51c846d0e2e1282031ca531472132423687df10c900e607a8301015e242c5268a3300721de403140b986ee2d9a01bc58107d200dc12d84cb1ef20962048c009021602e437980f70c5a13dc210839f0752324c04882b71881002601786bf008a047c004897f130a438c10f88e28013011408f802f008a060427881130d3203540d58009015e294a0d5c90b150e283c15b844b1d3e3b2c1c3879280130354004839f015e243c509804703561e4c1c383a91d960f3c5ab41ab808e0e7c42588111512) (ReplayFast.packedGroup 6 0x83c56f4045812e222c5bf8c1515be04145d3402d805a03b418587d8805b0bac110888a8053006401086bf009602440ab8025005217fc0ef801d22d20bec345802c8053024435f804b004a002c2fc822b003a011466f861d0d1a00a42498084808b009400e822b046e024435f85cf0142058c0f284af02f60d2c0228ced06221d240ac8066808b002c0538495219e13b42a0804513d6065c2ef870c814f002c04240a18cde0092048c6bf0096008400c870b1da2105c00c801d104607941dc917522e5019e00080f280c300043cc40258d7e012c012806104b201dc03d807f063e118c010801902820792030c04b003200743bb8013004245d4030882303ca05ec03380910c7635dc05040919c96004c02580250016008433b82290122187466680a081231a340149059010b147c80d840b02e6065a033c021199234e48178dcf0c3a10cc346868720b20ef42798ef509850186385809d026a0792025c00d04bd0096012870b08ba055c0ef8019004200743a384171da20584334861b077205ec218402580960c54012863f053619da012c04b062a055c411801d003200840ef814304b2340c3bb86770c7a0ec43c78025092a0a7427c404b82ae208c0ef8d3900fe0182012c01309f634446d680192376043c74a8b63190a2c2464d8c23012e0094042820b07fa313c02586e101fa35ac6d586d703c633a422f8bf680c345a412c403787d200dc4eb91bb13a201844788067096e27342ba80b3012216544d5838708ee12d2033c061006e275c1f48067135602444e690e70201024603088f1006e275c1f491bb13a215d4059900080cf019c1004061806e275c03089c5066a153c3d28d59136d019e0308287131e050c1f4803713ae46ec4e88157139a15d404888f101b202cc49182dd00ce26ac23b882a80cf01844e28287131e0b741f4803713ae46ec4e88157139a15d434e80b316661654235838708fa1b6a030c0dd006f194c01b806700c100de3bd803700c32104030809b80a60a1a01bc393006e27140ce867080cf275c4e68037138a0fa40a180a700ce380c6ff809b0a3a0e1c0548fe91aaa27442c18dcb021a1a9c0fd82550696185a054c6230b0602a204dce031bfe061c28e83e921ea11a4768809b0102172c054cfcf13a1019e23c8f67136d00de1f480672376275c01b80210ee1019e35f84370d1a37fc35f89d7014e389c190851d0d6d00de01b85610f4a263c033892303163664092812b048e08444de4067806e02bc4e68561131e002c44e80a90bce26f4033812b068100de47882b70b0600dc4e680b304da091c30f86270bca43fa01bc0af019a3e3c01b40d59f823024136403791e2263c0ee8036819b0aac28140af804e02bc4cd80d50a0502be01380cd015e275a066c5830bea1b7205ac7610d1e00ea057c581089602bc10c89d1004e227415c8e9e815b1a042f982128123210402f80b5015a3edc35f83d907d227144de80910a4232cc4db40ad913a017c4e687670dda3b04398919d0cde0dac3d28013015902d6420805f00160b1c49186ed1d82263c12387a51b31024602f854f137a024400582c712461bb44c787a5016902464e6889d01221cc4066870b0abd033612a8e6d0592033419489228123227402f86750cde115c04886ed1d82004c3d2836b233a02b62f68ae6813f18ac30586bd0a02062a030c65300c202b43604061931e036449187a51336027c28e8061138a113475b883f0b5215642628479024a066435e8d990a321f44313862b048e0f6468389d50e6e26ac8ac83911399027e4cd80d91246027c4d5818b024a38dc48b89b6813f248c7a281250315018628e8533136e10ac3d286ba80ab027c192405387d2382c8e888910d1a158c02a4037806e266c1cb8704806f038402980e313aa00dc2e7858113560e2c274403784c603a401b899b01d621043cd8798806f194c19c826306120e4c01b89d10e0a0ea44db862d13aa192412f806081d703842258ecb0cda2752074c6530016209c44e849f01b6266a071c0e1221e2752029c0e113aa038c6d68387138a0ce4131873700a60f640e589d081c7173c07440e181c2038c4e240e9889603a42fb821913a103a644e82b301b5038e31582491c0e09241ec83dd137a3704190860d0d6e1a0428e85bf06850386329854b0d81037635f89d681b717c474f40d980161e5446b8e3b05b20794092914081ab10a419240b5a202366409582471d822102059c1c50382248c005889c815f173c2f891d5113902b605380ad131e1e943d086bd0642147477340ad8ff60c8435b86b90a3a0d5c2f440a9814e002c44e85e70572197a053c6270c5618b44ea86cb13a1027e005879881230a0c33a80a681131264113406983d60a7c6f0403581460b52019c0771b4d00be54680a907762a4a000c103000100263b188a911662d3445d4001811201a40008035013e00bc01980af0bea00bc04f803501120024000803300d20f8c0578207012202b2057c0e909de15fc16285988123112c04f802f000200cc2bf85cf0d2602cc32e838b0c5613a45fe4089805e03640348089016611b42648091025e081a048c001005e00cc06a80688113000401780330afe48040044069800200d404f802f006601a427780e9011101a603486bf006901a601780690166036400080330012180405a809080d3))))) (q (q (q (ReplayFast.packedGroup 6 0x68e4e284cd136d0686315862d0546067e8ee80be833b075c641403f82d200fa0cdc32303fe047c199803683330e3c057419790ca18ac4314193889a1c146f383870b9e1cdc273865c830f177432f418584de15ec3074181927e20cc02388e280230004008417d839e1c0a008c17d00220cb4199875300161d2a0bec3270021001612a800482e71afc077401182e60c743ad800b00221d3a0bcc2e7197905ce000875e816b095424d80b5030a18820b5c00b020502768ba809c80d701ac064c0c90059058e4228195141101ae035802c825f029c097897882b734240164159839e01120a8c2c70089052e2ba85d708c10516005813e81f3032407c40eb8ab215540c884c502c61254020883c800b160407580048287001c07c83930f89050629086bc8223044446840e58002113a008c3290021018e03180e4827f000438c413780021c42098c001218904be0008fec80ab000402a411f800243da001c64500050456000840a82230004656410f898a3682086cf7322b102b61ad80ac82171bb411a817481ef2db41c686d281df00040cb40dd85820372073c10305da002c00888d081b70ae406d40d5879a2142063c1a5005902ce12e8001131d020605988f080c7001c46140618c120a8a028c62b054500be0548922802b000428f4011864600da003c06122d200bc00382e919e60044287814e802300bc030800705d207d467986bf002a01448b4801101de103c20b866f08ae19a433a809d001e018c00c879f1efa33ec11f808102160c640d4408188f210d467f80f721d6043c61a402f802a1afc1f480d5096a224423c81a8800f00448b480610d7e03bc00a8007005e1b3444884170cde19d404e800f0032031c67d82a9010204441a640c7847e0112040c1f1008900be35f801500a2001c030801122d203bc1f2814f07f600bc0638045029e0fec040800719e61a3c28e80e7017e1a7416186bb06ae0d4467d81930059039e0738da3010340f404040e78bf219a40739134818f33cc28e86bf0032077c20c866f08ba19a406386cf01cf07c48b08d00805f36440224011802a389401780151c4a005c0089061083219bc33a8245008900be065802c802b0e5400a801b01cd0056086800b00c21afc077802f1122005400d84151f6e19bc04e877d1efa07c4003824d02231a44063851d02150056017810d00c233ec01080150036432c20a866f047d00be086800b00c21afc077801f1b220e1c1f29235081a053c00a83fb19e60ba400381111a020d440fb8da3062a0e9c05f85cf1d9a00bc42e41118a3a0d5c0c683711b46109a073c3e901ce224420a825701390436010801f1c46011206ac3e90392224406a410b9bfe479a073c3e90422188409d80d58c7e04b404e849c816702cc4e640c7817e157442d8863146e135c7ce4061818e0f9403080d5058e35f40c6920b0089035625881cd03ae0112030c061018f017444884151f6e037404e4061866a053c0eb805d05fe0a0c00f89e6806f000407a87d1124600dc4e68f8f018e00044c787a500c207743e5406180021364478868f0d160b643488e8913aa2184123861f0c4e1ae473c86bd064202fc28e910f0bea16d449385cf0bb2275a01bc0011246227407a87d101aa23c401b8881131d00de000803713ae179c15c80e713360fe44d580610cc60e1c2238ff281cf0ae42f38e9e806f000401b899b01ce0fe44d540e780020ce43d2839100c208742ca8f55015a275201bc33900021e94418884107f226ac01b86bf138900de00081950caa26f401b89d506fa088c11240d58002227408589d701ce46242f380bf13aa160c06a410b800222742f68001016622743e8810b108204344d580cb1a0a1e94158837d0b2e06541c391c71389043600080b31f2d042e00080b304c6235c751859113aa15d401280be81ab0acc05980d481eb03d40164105806e26f2055c6a522a1024e34f852508da131c83882cd1aca1adc35d816b0126108c14c80ab094501862cb858f037a3aca016c02d00c1040e0008290812f397c04b410180b209fa07ec00113420c741918945001622b2063c0c705f503de2b484f281e715242a040998f860262074c13904aa03a2077c287001903b62e285c908823e2a04fc35b013d030e06181db0abd030e0ed841122121d9c14d80c30e2a104409c8260818703b406180ef1fa1030e06182fc81df000407681a5088e06440ed88a7032e1ff42ad40ed82ae018400581d9074903ae897878681d3052c7bb40e387ba182a070c67b209902fe00087e9017e002c46540dd84a209fa06cc6a10a424522066c5211092135435b40bf80021192012c0251de502de0008712805b002c016406985ce01a2057c001203502a642080bb1355022604481a0814f000424040a180021c347dc895c812f08344bc403d807a36a2048c4fd0a8102168d68085235633c44714085918e46ac484407f88e21a12033c00107e9012e0ec80458002140a019c35b114100b60008794805300041bc4025804a392c0f24025804a19940ab802901221afc01285cf0042004c00e801920c21ddc12c8e6d1f0601dc03d807f0066058c0d8802d001617e47c08001075e263405b851f071e151c05f402d8b9e06f42ff81df0b46344c01684c502220114025898d07be02da025c04b00ce2b541048ac880cf0f1c20e404b982a) (ReplayFast.packedGroup 6 0x136142804d0e520842026c04d00a6000406c820e809b148412a8001033e250c107400780a6012c05b8577051201341238007022a3a74032821c800f012c05b8053000e1afc13a80a7041a3d548fb825b837a173c7e18044809b076400c8351069a0494174820f0d420d7471e851d009a0a3c08a8df3000e1afc12d80ef037a3e146ed428fa09a05ca144c01900c6119c08a86bf01de0a2484d820e851300640318467022a1afc053820d01de44cc77e42878422477c142c001041d0a0e1ab835b204608440f7820e8503129c2f280b684ff0bb4057427da37a391c71a427b8002088a13ac27503d707ac10e427585da0052138c7b100590986005813683d7002c13841cd83b2039618e80e4837700646f14199833607c20c6c4c71ac9054618e822281d3026c0ef40b585ba0b6c0fc40698336075a01fc21d038a088200dc12524090066000801900361afc053818d00d1006600d806b00021afc0c6801b02a205a401f8199003203a41f680b4803300641e94199803605a40c6815101ba07ac34783470c463d141f641519de602fc2b081bd035a44f405b401b831a06ec00d815104f9006e0cc818d0d7e0d5c13081cd0036443a0e6c0b71de602fc34e8575037a16542c886b91002189c3628de9022a1a3c074908b039a174a130c199037606f4029804b04b702dc00a8f55015d06ee0c681ba80d301a43c34199831a06ec0c68199016e42240224199831a096c0298ef3017e17542ba81990ac206f42c9425b8c0a01920c6c255031a09d46708151031b09540298349048e1afc130818d009602dc2bb825b022a00541c691451bb2163c31383d90b9e19dc448913884b7091c12a805304c2063402580b7158e00520c6c2610d7e09541a482a5001600041b88169031a448c13f811504f6096a13fc3ef0a2d09ee02984fd0a420fc48588271833607a2130c25500ca097e443802c84b7066c1034259803612cc025425780020dc2122c19b0391029e077825300ca01ac12280a7099a095a122c51d0db2091212bc5571bda058a032c04b00a602dc02e8063082e3edc0324253912a0112105c31d03f106a627881a880a70004029820a83a3009c05f405383360c740e8800b054500a60148052813700a404d419f8052067a0dac029036904160148104849f00a480e41a1805206820c0c02903010936014900e80ab00a402a402f805200ba0cbc029032d068e01481a282c700a40b1408180520202059c0290165035601480d481cf00a40734037805200da054c029015102fe01480be806700a4019400980520022125c0291105092601491f0804700a40114075805201d2122c02913d5090e0148c70848300a424f423f80520a3a11ec0290f4908ee01484da847300a472b423780521d6211ac029066d08ce0148a1c846300a4529422f805226da115c02913bd08a60148a44844f00a44ae4225805227e2111c0291335088601488f4843b00a449f4217805227fa10ac0291425084e0148a08842300a4497420f8052248a106c029129d082e01489d4841300a44d5420780522302102c02914f1080e01489c4840300a44ec41fb805227ba0fcc029131d07de01488f083eb00a44eb41f38052210a0f8c029114107a601488a883cf00a448141e3805222ea0efc02911c50776014887083b300a441941d7805222220e9c0291139074601488ce839f00a442841cb805221020e4c0291165071e014884c835700a451c41a580521d920b5c57d071e0714414405180a2040a0a2c3491fb904be23b811480f7160c03b807b04ae14f208bc62b07ba3b5465f411180ba105207fc3e70c7a115c22240c18a26045205ecf45022901be0b5811080a7014c176802d017a01bc05740bd85da014c05b802d034a02f426284ef0142030483d8014818315a408b40bd80a6030408f802d034a03fc38a80bd00be04d409c812f08aa0b5c2868754825f2ec43fa40ff85da1afc08180b7002a179407f40c589e2051204dc0012041014e06082ed005a02dc04d84c509e213bc18d80af01420e3c48b8f31002a014c08a409b85da047c038c09b034a01c204dc0c5015e04bc08a87fb0142132448b831b01360052097c0c5015e02c40e040c185da00b405b86bf020604bc06081aa83830e3c7f141ab834a47a425d41459d7e0702097c0010f4a0bb426284f109de02bc0508321122e0e3c00a8e351e620c7408240b7816e002c097403985d200e472a40bd80be07340ba40a7828a0282033c38b1a5500a603380bd0051019e03381ab005300a405341c38d3200b2053c0a7001602da08cc72d023107060628658833f189c316819e822b04540e1800b0381070e000800b0336224a0e0c19b117d06ee0dd800100d21dba0ddce23002e0a020dcc3910b2906de2ed85ef017d06d64f7862b13d9021603380848363094c897827e80c30d6c2908505209a05041ec867d0c4e0cf46e58060835f031440d409d869e0d348348135013906b600d82a7009502f60ea80bc820b04144ea41ab83ba13d20bfc17f1279012e000801b008a009c3a2401b8bf6012c05e801b0bf6066c022811f006e3aec670824706b2228200dc01b0bf63c140224093801602ba008c0110125064e00886fe8233004436f411380221b9202ac11900a9012608986bf0bf6012427c410d889a3b240c98627037a04320d4c0390f11)) (q (ReplayFast.packedGroup 6 0x4d435f808f016e091c12a80530aee0374128805f05ae417a01dc03b1bca0d341238251011e02dc00f86bf0186019c0af8053026a049465f85770c2245141ec806d05ae23820afc05308de43440d5403b803e023c01d415b80da408c111411b86421a142388231223208ba061c01f018e030a06ec60d1d3a01b2061c15f003e023c061803b85ce00ea061c08f003e0d4c13c82f9007700a4002401f803e019c36080191eba094a00fc01f023600ec12a876106a21a3c1ab80191bd2081431381408077030c00f808f016e014c01d80191eba3bf400280dd07ba054206ec577034100ee04780b700a615dc061811b003e081410a83dd007607d4174818d06a500ee10a83dd011e02dc2bb86a117d600ea00fc01f0d8100ee342803b08de08c40ad81aa803f049400f81b3042609ec1ae9115207603720d9c0190366014c0dd90c103de001431390ad218906ce1ee8dfb14fe4474114815b01f906861a8818d848e1842061c01f0d81023e356832f04b2014c00280c304b2019c04786c102c3159c76940c38186047c0818015004e0f7476180be81bb085c0ad8224811f019c08a868d011d02562ed865e811f076c0c7859e80c7019c08b401f81be00641d6806300be037404a9087026a007c0b0407d9c0a014a03cc07d00f2023a0c0c4c90599054e0de91850101051e0fb8047044504ee0a986b6824f0e3c05b41138206112c10e406d8c560852028c12f091d013605f85d5016d00f609780c0800f00140ef8007030201b408182b704de091c000820f0206408c31381a0800f00f4026800503be0adc329813b024a076411b818d024e06cc028862f0c62067c123826f028e010c7ed811306ba03d439080068367408c142418d8ca6077c0a4811702a6063415183d90486083c305860f06ae091c82b413b80da04ec0c6828482a7040c31380510c5a054a0c6c10320463c74313805102a702fc07d8dca827700f4016813b0f62083209dc00503be00f403681030276064401682b71f8e375c29583d9044e13bc2b884471d92198c31380510bca381405b413b800a077c7ed800101330d74107406d8d7e00f60ec80ef032a00f4108809902a63ea4058819b1bb60104036806f0276148471591150a0e1314267820c827703bc0c680c1082a04ec852418d81f6053a036c1d9013200140a9806d03bd054e0ec80ef000a077c7bf821c829303ec08b4099824a00f410881d901de065400281df0132054c05e820d022e045407d846b0d2204ec0a78485020605247ed8def06ae091c1aa415382a603ba036c0ef08a232e47d185e500da02da0a9c521025338f41424099800a07640778195024a08740c08099089206ca04cc0ef017a0264030810907b2100a04cc0ef044e0264838403d83b203bc0ca800503be08dc19c819b06b63d4c7ed837d0002089c15a820f0d420d641718d0d2046354c75882470496099c15e85270a52189c01e81250252086c056815322b2087434280b708fe1484030810907b207f4831413b80c204bc04c413989fa0fc208ac5150229045e28b81148223146408a41098a36045207dc3e9022903de1f5811481c304ec08a407f8a6a045203bc5330229019e09c811480c311e408a403b8d3e01fa00dc0770ded001e0cd8234800b00ec081801b0c4e001400380192181001603080050076040c108806701de045c1ad80b70d76086c29280ad043a089c035820d0492042412d859480c300ec08182110036014c07d80bf0d7e018408a8005016e15dc07081170d0a0b8c14240e186b603bc6ac82270cf61a0c35d8523067d01861ad806701de0384030401b8076040c0b9801b022a05041ab835d06b642b4107826b0421019e01d804d8d7e040a00dc01b00a6045c026401b8076040c00280b70c0a001c108835b1d8e1ae41ec801a8077194c0338051000a02dc0298ec707b215dc01d8001041e1a844b191df0a3a0844402827c80371af433e869f0a3a0cfc00d822680cf001401d80b70bca03dc10e806707d21974223811080770634029803b033e091c12a821106b20a1201dc18d0076014a0c6c005016e17942a8404d85061ae201dc04d01de045401d8265030f414c113403b822a0834237803b050d01360268114822f1a8414240678ca6189c31680510d9602fa002c1ad020600140138068800b02fc03382890ca6001408b81d70c5a194c11d8186822f02fc0298117061e089a08bc053017e087408b818d01de37041ec8ec2831b113410c85cf191a1a3c8ea4117a17a0452033c21100ce1afc081835b1faa02fc013804480cf0a2410e8117041a03bc03385a703b1019e08b8067051208740c681570205063610680ef042211340c682270002083c1b18542822f09d40338477022e0a4e1b4802c851f1e9c05f411780ce0a24046873480cf084408a80670096040c02680ef04ca0d6c81d822680cf0454108820d08de019c35f80ef06b64134030869d017d019e081820d0512087408a8211022e0a1c3138e0507b2019a08bc10300a6014407181170676330a144c41100a6012c0819119050909d602586c080db03bc26290fb099a01b4113424d82ae02da10dc51d0a42149408a821b044d090e02982111d620a1206cc6bf0c960934121884b0d6d00ee12a819f00760f6428581250ec20d4417483572216083a01dc03b0936160c1ab8fd5017d) (q (ReplayFast.packedGroup 6 0x2dc00b81250026014c00c801d1bc2091c2bb8611009e141c11c806b001600ec74b8207071e17b476f404f8cf611c423784ff00b601ac104803ba13603f200ec017024a003c002801d0d7e43142908fc7015d0076009800f0d7e029a00bc01300a6003c00c8039016e3d7477e8351000a091c00b806b00ca00ea00bc00f003e00e405b80191eba3bf4002809d038202ba009c00f003209548608351002e0074027817b0306004c02a404fa18218f40968d7d0df1007612a8a1a802f0074172400f8002017c12a878700ba013c0bf893d0312005c007805480bb013c02f81750dda05fc49e829f03123c5400e8054809f017c12a849b21820d341a88615087a013c0ba86ed0362007478a8ccf00ba028c02a8e4f21f21b04277812280bb05d43768f5b0362025a027c2552182126c21e8351009e02ac070805d045902ae12a90c1093610f40558ccf0f0d025e16a85e30d1e06c437682550c4602ac16a80e102161c94569405f8002014c073862b00be01ac01c80b70aee0c8476386b707b2147413e80970d22046c060405f8002039c01c80b700a615dc00f862b237a091c02f80052106419405d80c706ae0d4409283770299031e35c867b1fc1017e00582e704fa1a84038403980720cbc002403980720004176804b018e419201cc2ed00960bb402f8053019a0ba401c8c8d017d0336063800520ca1b040d4802c818f007c0029083018e02ec3478045020605f4013915723aa014c05f83870b9e15e478f81ed076e1222063c70900a6011464681d08187018408a409d863a00ba031c01b00c501e6000815a80c701e435f8062812b1a042ca40638002023c176806b012a018c035808f05da000403c8095005e01146c88209016e02040b59002813346cc51680531d1602fa04ac31d011d01e603c806f011d01e6000808f013601ac04782ed063a00bc03c8095016e179421f407980f201d204ac20905da00bc04a81bd200620a41e483c31971025615b9185017e18b404a40978d020b6433e827c812702fc1738c8d00a5023e8b480848117147408b4085800e147409440839cd2014a03dc0991fb2001a03cc1f7037e074a03ac2f503360b6c0e9406f85da040a033c12500ce354c10840638396080c01781471fe9017e0be8044809b002c0cc401b8002006c038801b06460c740bc81d6803700940ff806f001a006c06681d5007f379c8c285cf043e02fa00dc00d00be006c03f80250002014c066803f0c5643fc76481b70b9e15fc2cc8387079e3cc201fc1f5064601ba012c1570019006e006815703861b02006c01f016e013400d805f02f2003401280ef019e453c29080cf0a0e0494769818f032244fc24a4025819e02dc01f80ef0a421124075400d803e05e402f804d001a033405b807f004a01d40478595038a018c042407580fe05e400d80b701860922036c679016e1a8405780810371016e837822e804b0134077401b804a02fc0bc804d003601fc03680b7019a052c04981d6804b013400d807f00da1b0400f800d016e00940b6838f010a165c08385ed049d006e8b6804d0d82017c00f800d012201d41d480ff003e013400686c11fca3e7c27c868d0d22016c04e801b035d01d6026801f001a000c03d8fe509f21e3c32d40718336074a026c07500e201348fd82f880e301c403ac179016e007c0aa86bf019a070c03f809300ea01ec00181a70c6e00b2038c01f008a017c05b81c3005a005403f807108de043a026c68f01a201e4026834b0c45013602f80b7009a0b9c0e1807f08de005409080b1018e057203cc05f016e0f6403c804d05ce020c0e1807e810711bc00a839102423aa4202407987b2017c09281c31bae01fa03ac103017e025c10f404d869e0d4c1528075009a2d1412b40758ada3b4a026c0d706a607941a782a501a2017c35f8571034e01e42c1861b10ae034c1328083009a0e6c03a853080f301e404540d78ade3b4a069c34f06ae40ec050408b831e1b9c04540d180be034401481ea81a3014c05b801f063603341ee8dd9215209a482340cd803e033400580e8819b007c0cd81dc8187007c04d80938002030c18e80930445030e23d8587023e00a40364093838a161c17683911eaa014c02f8595005203bc047c5730cf2033203fc093048901ce29088490282109c1ec842e80db01b48a5802c80db002c09280ef015e445402f406380c61b0202fc06700bd018e00580ef041a018c092911500cd018e0ab80b70016083402f846f00c6087400580ef041a135c6d04063801603bc290820d09ae05ba02fc05f00c601b4348834f06a60a94068406d82c20452031c01f00fe0454031869101ee33ca02fc01f001a01b402f80f700c6044422183d480db45d41a983510d1e47d202fced30f1e00b202cc1f703ea080c0868222807715dc6ec83dd006b088c79a8216803f007c35f80c3026a00ec0a2805f00a6034c036836500b2035c3768035104501b649e810080bf030c00f803b028a0d5c0338135024a1afc302800102d20dc449e864d05523b0409c805f00da09941908e3480db098c19c815b0c560f740398dd7189230b4610852f0a5a069415d8d6080bf007c00086bf03ea0c7406f80048077007c01d805f08d60a4a02fc01f0076099404780b700be0d3434882d905d20c84036805320b2034a036c5770d09017e00f80c300ce) (ReplayFast.packedGroup 6 0xc7400080ef034603c2021ce3d034500be01e802f001201ac07781d9027a089a01ec271001100be017803b83860022017c00d001200bc44d800900d6089c1088f5301dd00be006802905da00240358001014203bc11e8d5880571a7c35d851d0a5602f2001c003001a0024000802d005600ec34c802e80770024016819b00020034035800b018a04fc0f881d3023a081a015c00900060034000823d00d60bb401480a11ab203ba001c009000200cc05b839d0076006400e80e9007e00f409781c500d60284016804d01de149401590b905ea15d42bb80b1017e014c0288003098a37b400a402b816e00cc004839d0076006400e80e900d602840168001007e071401e812f009a03bc6ac8f67053210b4072802b0d020b8416f82f10b2a3fd41bf83610086064a026c4f1202612340588387012a0bd201fc00900d60c8403d403d801201ac01980a10a5611c41ce803b003200740748001064202dc07281c50056141c35d85050d6e05c41ba835f070a10942db828b04e618241f08043023100ee004806b006602840008339047a40ec000833906d608f4004806b00660284190802d007613c401e851d017a371c044403d8012000411e806b107d00ee004806b0142355c0774033801201ac0008321005a066c0058d05027e00cc01d812f2072355c103403b801201ac81d81e28073002403580a0803f04bc035803d239e03ca001c003003d00de004806b1c920354203402f801201ac11380ef042204741074027801201ac10b8e490425007e035812f01f603cc07d803c802f0e7c903400f817e08fc73c40098012039c00b801f05da009c017800f00220c7402780b2801f00bc00b801f05da003c3028001063a039407480a9056e0a2c13682230166091c0828063033e414c050402f803e003c0de802f037a0bb4000831d008a03a401f8080805f007c176801701ca007c008800f004e0bb405d831d0002011411e81f91b323f5412380bf033e461401c402784fe007e00b808f003e002c007819b006e07c48ef8f1d004e0d6200fc0170109003e03f80170012003c017801f04c2076200fc00f00a618ac811801f06b6182c35c86bd07b219f428e9141024a04ac08b402f80a600bc315805d01760bb435c8fd50cf602fc2438387008a223401cc0c7016d00be02981f3032e0d6c0c5809f0c161af409283d90115003e00b8039001607340298009005e01e401c800b00fe00ec00b8009001e018c811804d000e089c0c3851d0d3e04ea026c009001e018c05d818100970004117403b8c56014a01cc0530c56002403f800f00c60904330865f078a17c41e78cf503c500be03f80530c5600bc01c9023003d00e60048053001e018c01c8e3500020c8201cc053001218ac007902306ae00e40058de10482091c67d865f012646f40c285cf0ae607dc35480ec8073005c0428009001e005c04d80b901c900be029862b06b6066c71a860b01c61af433e869f07b214748a0812502120184012c1e30016028200bc0010036005c1768025015d009e123876b017d0096004801705da040c00b80b5004a08f4013831d03ee0adc1948e8903a6014c07a837d0df6450405f8167005e0fdc082815300e6021c059402f804a002400b82ed016a08f4013831d03ee3a248a0812510c2091c37d80bf00a6088c0178321007201b46c680a5045900e61118061022a044403b83d9040601640938736805f1ae4313862d1b3202fc123858322b2189405b83d90722153455240278012009400b831d00de066c0e986fb017e009c01486c0804b082c00bc017003601341084017802e002c0388017067208f40048039001609048cf837d024a00b40c885b8802f0014107800902060d6412383390496067c8ef400980121afc00b80ef010a00941088f53044e000410787291c7a019c01d40178002012c004801700ca0c74017825c8097002400b804b00aa03a402f824c80cb005c19c823d009600240de8045063a0264040401780961afc004801700c602bc09881770141012e00880170012015416e8861048e01140258723016e06f42ca80ad0105017e0e281650b2a02b4029405d800208f202ac009015e01541c7824c80ab002402280550d7e0e1c02e800900be0e3c26b80b70c2606f480180bb0012039202fc1d9000e065428e84d70aad017600480ee80ab0024057404f8176039201dc51d0185002600582ed033600b401b81c90d420d7401c81dd007607a435c8627009e04dc02a81f100c6002202aceb106b2014c123862122b20f6483380b6809f002c00d88d703e207940928d528077002c0cd82ed006e00b401d801b03e2354c092914a8077002c0cd803903ba0bb401b835d0d4204dc35d851d007607c403186bf027e0ed4078820680770b8c6a98e890dc604940a480528073067401640318e0a014a00fc00103f1006610880178002082a009c00100e9004612f801d001e005c01c80b70026014c2bb8019003e001401d846b0d22018437e834f024a013c01881c7039e0cac008403180623eac119404f82e6003a01dc013001e005c35f801d01de007c00280190076071c18e832b039600b400882e90e92073a01dc00500763e740ca851d015e053c0a68125021100ee26b80ae806314947ce84c7015d007600786bf0026029c1738030802f000400e800b05da00dc00786bf0072)))) (q (q (ReplayFast.packedGroup 4 0x241c9806b0d7e09dc0248143047202fc382869d037a01a400980b1092a131400b82291f3a073a006c0e7000600241c98019001a06f41848705017e0a34029401985020022006c2b7000600241398cb90082111c859400b80060024035800b04561a7c238852b0d6e141431383d91c0a03640da400b801201ac33380a080070034017800900d6002c0018d59042d000e05b80030bda0024035800b00ae0092005c0b7000617b400c800a801b02dc00185ed0032007402e800d003e008c005c207001603ba00fc05d001a0064017800900d6085c10981631ff50076008805c800700240358019003a08e400180010642016c23880430941007600c802f0012007c00e800d004200540778023816e0e340178449006d0086004812f20b2338200fc01f0066011200fc00b005e02dc00f8021004602fc14b80148047000c004806b03c246ec2fc823d06d63374631401f803200bc05b80090046009c1c682971dbe100405f805307b2007a010c02f016e014c76f838d0029006635f8009003200740068021000200a401f403d808e03a2014c0b7005e05441c68291063a179455281f68043002400c8ce1005a008406591c6803300cc0048001038600fc004806b005a00a405080e5003213c41a2812f0e8500be0198039006600bc004806b007a) (ReplayFast.packedGroup 3 0x1e001815700761b02000c0030012000409780c90ead0006001800900d6002c00686bf02ae02440038039001201ac35f82390001003600b85cf0016004c004806b001a0adc00c81870016004c00b85cf001a0adc00c800900d60c74829804a8033000c313862b00a6379c0999158801b000c004806b0462003410a40178016004c00b801902060adc08986628033002403580030d7e055c0488006802f002c004806b014214ac000c4710a0a414c1ec8003001201ac3138e0500a6470430380010069004e001800900d6079c110800d88e214ac34f86b70a0a331431383d900f9002e0058013001a03a2009c01b0006)) (q (ReplayFast.packedGroup 2 0x4948c2802b042e08c406d81e28017000400181ad0d8100060198000800f03e4016400180161afc00380010896039a000c0010029001e0008015000e00f40064007800e0732006c0e900161afc00682b701cd003600586bf01ce000c203828b1d920e1c0de862b0061002e000800900d6028400a805701dd) (q (ReplayFast.packedGroup 1 0xc000808d00060024003800b0012000c00080110d7e00140fd8201036a112c32e85db051d0016000800b000a000c35f800900d60d6c0ac818b001e) (ReplayFast.packedGroup 0 0x12000c00087ff0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31204 : (runProg 6 (evenMask 217) (s31204,get4 s31204 0) p31204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h58 h63 h64 h66 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31204 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4886,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,Z5728,Z971,Z971⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7508,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5082,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5858 u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2151,Z7810,Z2151,Z2151⟩,(R u57 Z2946 57)⟩,⟨⟨Z555,(R Z5275 u124 124),Z555,Z555⟩,⟨Z1341,Z6874,Z1341,Z1341⟩,Z2310,Z3470⟩,⟨⟨(R u71 Z740 71),Z5412,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z7140,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2538 121),Z4741⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z4935 u124 124),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u28 Z987 28),(R Z5766 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1986 7),Z7622,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z367 71),(R Z5113 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z6733,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u171 171),Z7847,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z597 u92 92),Z5324,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1398 28),Z6894,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u63 Z2404 63),Z3586⟩,⟨⟨Z791,Z5466,Z791,Z791⟩,⟨Z1791,Z7200,Z1791,Z1791⟩,(R (R Z2612 u118 118) u122 122),Z4781⟩⟩,⟨⟨⟨Z247,(R Z4964 u124 124),Z247,Z247⟩,⟨(R Z1020 u92 92),Z5796,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2022 71),Z7714,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2857⟩,⟨⟨(R u66 Z477 66),(R Z5176 u124 124),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨Z1212,Z6790,Z1212,Z1212⟩,Z2240,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5373,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6955,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2448 u127 127),Z3866⟩,⟨⟨Z877,Z5490,Z877,Z877⟩,⟨(R u36 Z1828 36),Z7290,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2659,Z4803⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5051,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1075 u69 69) u81 81),Z5825,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z2077 u100 100),Z7779,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z518,Z5205,Z518,Z518⟩,⟨(R u57 Z1245 57),Z6849,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2258,Z3385⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5391,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7031,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2487,Z4403⟩,⟨⟨Z917,Z5568,Z917,Z917⟩,⟨Z1894,Z7463,Z1894,Z1894⟩,(R u36 Z2676 36),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4892 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z975 28),(R Z5736 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1951,Z7535,Z1951,Z1951⟩,Z2735⟩,⟨⟨(R u7 Z338 7),(R Z5086 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5869 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7817,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u121 Z2956 121)⟩,⟨⟨Z564,(R Z5301 u124 124),Z564,Z564⟩,⟨Z1358,Z6879,Z1358,Z1358⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3498⟩,⟨⟨(R u71 Z748 71),Z5424,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1714 36),Z7156,(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2563,(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z997,(R Z5772 u124 124),Z997,Z997⟩,⟨(R u7 Z1993 7),Z7665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2826⟩,⟨⟨Z386,(R Z5146 u124 124),Z386,Z386⟩,⟨(R u71 Z1172 71),Z6756,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2217,(R u121 Z3059 121)⟩,⟨⟨Z605,Z5335,Z605,Z605⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6898,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u63 Z2411 63),Z3649⟩,⟨⟨Z802,Z5470,Z802,Z802⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z7258,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,Z2623,Z4788⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5015,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1032,Z5803,Z1032,Z1032⟩,⟨(R u36 Z2041 36),Z7722,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u66 Z481 66),Z5184,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨Z1224,Z6809,Z1224,Z1224⟩,(R u36 Z2244 36),Z3323⟩,⟨⟨Z657,Z5377,Z657,Z657⟩,⟨Z1487,Z6980,Z1487,Z1487⟩,(R Z2452 u127 127),Z4103⟩,⟨⟨(R Z887 u2 2),Z5495,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u36 Z1832 36),Z7366,(R u36 Z1832 36),(R u36 Z1832 36)⟩,Z2663,Z4807⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5063,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5833 u124 124),Z1082,Z1082⟩,⟨(R Z2082 u100 100),Z7789,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u128 Z2912 128)⟩,⟨⟨Z529,Z5213,Z529,Z529⟩,⟨(R u121 Z1274 121),Z6856,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u36 Z2262 36),Z3413⟩,⟨⟨(R u7 Z710 7),Z5397,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1600 u96 96),Z7063,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u128 Z2497 128),Z4631⟩,⟨⟨Z941,(R Z5575 u124 124),Z941,Z941⟩,⟨Z1905,Z7470,Z1905,Z1905⟩,(R u36 Z2680 36),Z4864⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4905,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u28 Z979 28),(R Z5748 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1972 u110 110),Z7564,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z342 7),Z5093,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z6717,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u122 122),Z7828,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2963 121)⟩,⟨⟨Z579,Z5316,Z579,Z579⟩,⟨(R Z1388 u92 92),Z6885,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2339,Z3505⟩,⟨⟨Z758,Z5454,Z758,Z758⟩,⟨Z1729,Z7167,Z1729,Z1729⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4762⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4948,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1006,Z5779,Z1006,Z1006⟩,⟨(R u71 Z2007 71),Z7685,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2834 63)⟩,⟨⟨Z440,Z5153,Z440,Z440⟩,⟨(R u32 Z1193 32),Z6761,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2224,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z621,Z5363,Z621,Z621⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6911,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2423,Z3701⟩,⟨⟨(R Z809 u96 96),Z5476,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1820 36),Z7265,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2637 u179 179),Z4792⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z5027 u124 124),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1051,(R Z5812 u124 124),Z1051,Z1051⟩,⟨(R u36 Z2047 36),Z7730,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R Z2877 u127 127)⟩,⟨⟨Z485,(R Z5190 u124 124),Z485,Z485⟩,⟨Z1231,Z6814,Z1231,Z1231⟩,(R u36 Z2250 36),Z3353⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5382,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7005,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2463,Z4253⟩,⟨⟨(R u66 Z904 66),(R Z5501 u124 124),(R u66 Z904 66),(R u66 Z904 66)⟩,⟨(R u36 Z1836 36),Z7392,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2667,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5071 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5840,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2095 57),Z7794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z2922 128)⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z5220 u124 124),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1291 28),Z6860,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2281,Z3425⟩,⟨⟨(R u7 Z719 7),(R Z5401 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7078,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2502 u110 110),Z4675⟩,⟨⟨Z950,Z5708,Z950,Z950⟩,⟨(R Z1921 u69 69),Z7480,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u36 Z2685 36),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4917,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z983,Z5757,Z983,Z983⟩,⟨(R (R Z1976 u110 110) u118 118),Z7603,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2761⟩,⟨⟨(R u71 Z363 71),Z5098,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z6724,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z7834,Z2194,Z2194⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z593 u92 92),Z5320,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1392 u92 92),Z6889,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2346 u110 110) u125 125),Z3524⟩,⟨⟨(R u32 Z777 32),Z5460,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u66 Z1758 66),Z7193,(R u66 Z1758 66),(R u66 Z1758 66)⟩,(R (R Z2607 u118 118) u122 122),Z4769⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4956,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1015,(R Z5786 u124 124),Z1015,Z1015⟩,⟨(R u71 Z2016 71),Z7707,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2848⟩,⟨⟨Z456,Z5159,Z456,Z456⟩,⟨(R u32 Z1200 32),Z6785,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2236,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z635,Z5367,Z635,Z635⟩,⟨Z1447,Z6939,Z1447,Z1447⟩,Z2432,Z3823⟩,⟨⟨(R u1 Z823 1),Z5481,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1824 36),Z7270,(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2647,Z4796⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z5040 u124 124),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5820,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2070,Z7772,Z2070,Z2070⟩,Z2888⟩,⟨⟨Z500,Z5201,Z500,Z500⟩,⟨Z1235,Z6832,Z1235,Z1235⟩,Z2254,Z3373⟩,⟨⟨Z683,Z5386,Z683,Z683⟩,⟨(R u32 Z1554 32),Z7020,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4305 u124 124)⟩,⟨⟨Z908,(R Z5540 u124 124),Z908,Z908⟩,⟨Z1871,Z7456,Z1871,Z1871⟩,Z2671,Z4852⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5078,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5850 u124 124),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z7801,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z551,Z5270,Z551,Z551⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6865,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2293 u100 100) u124 124),Z3443⟩,⟨⟨(R u7 Z725 7),(R Z5406 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1614 32),Z7115,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u57 Z2518 57),(R Z4701 u124 124)⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R Z5715 u124 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1925,Z7485,Z1925,Z1925⟩,Z2699,Z4876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4887 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z972 28),Z5729,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7510,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨Z334,Z5083,Z334,Z334⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5860 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7812,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z556 28),(R Z5283 u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1346 28),Z6875,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2313,Z3471⟩,⟨⟨(R u71 Z742 71),(R Z5413 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),Z7147,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2544 121),Z4745⟩⟩,⟨⟨⟨(R u66 Z87 66),Z4937,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u28 Z988 28),Z5768,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1987 7),Z7628,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z368 71),Z5138,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z6746,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u171 171),Z7848,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z598 u92 92),(R Z5325 u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6895,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2405,Z3613⟩,⟨⟨Z795,Z5467,Z795,Z795⟩,⟨Z1808,Z7213,Z1808,Z1808⟩,Z2613,(R Z4782 u124 124)⟩⟩,⟨⟨⟨Z261,(R Z4977 u124 124),Z261,Z261⟩,⟨(R Z1021 u92 92),Z5798,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2023 71),Z7717,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2858⟩,⟨⟨Z478,Z5178,Z478,Z478⟩,⟨Z1215,Z6791,Z1215,Z1215⟩,Z2241,Z3317⟩,⟨⟨Z652,Z5374,Z652,Z652⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6957,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2449,Z3868⟩,⟨⟨Z879,Z5491,Z879,Z879⟩,⟨(R u36 Z1829 36),Z7300,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2660,Z4804⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5052 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z5826 u124 124),Z1076,Z1076⟩,⟨(R Z2078 u100 100),Z7780,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z519,(R Z5206 u124 124),Z519,Z519⟩,⟨(R u57 Z1248 57),Z6851,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u36 Z2259 36),Z3386⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5392,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z7032,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u128 Z2488 128),Z4571⟩,⟨⟨Z924,(R Z5570 u124 124),Z924,Z924⟩,⟨Z1895,Z7464,Z1895,Z1895⟩,Z2677,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4896 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z5738,Z976,Z976⟩,⟨Z1954,Z7555,Z1954,Z1954⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z339 7),Z5088,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z6713,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2164,Z7823,Z2164,Z2164⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z565 28),(R Z5305 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1378,Z6880,Z1378,Z1378⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3500⟩,⟨⟨(R u71 Z749 71),Z5425,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1723 36),Z7160,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2570,Z4752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z5775,Z1000,Z1000⟩,⟨(R u7 Z1995 7),Z7672,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u1 Z389 1),Z5148,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z6757,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2220,(R u121 Z3060 121)⟩,⟨⟨Z609,Z5336,Z609,Z609⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6899,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u63 Z2413 63),Z3651⟩,⟨⟨(R Z805 u96 96),(R Z5471 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7260,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,Z2632,Z4789⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5017,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1044,(R Z5805 u124 124),Z1044,Z1044⟩,⟨(R u36 Z2042 36),Z7723,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z2873 u127 127)⟩,⟨⟨Z482,(R Z5185 u124 124),Z482,Z482⟩,⟨Z1227,Z6810,Z1227,Z1227⟩,Z2245,Z3326⟩,⟨⟨Z663,Z5378,Z663,Z663⟩,⟨Z1490,Z6985,Z1490,Z1490⟩,Z2454,Z4131⟩,⟨⟨Z901,Z5496,Z901,Z901⟩,⟨(R u36 Z1833 36),Z7375,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2664,Z4808⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5064,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5835 u124 124),Z1088,Z1088⟩,⟨Z2083,Z7791,Z2083,Z2083⟩,(R u128 Z2913 128)⟩,⟨⟨Z538,Z5215,Z538,Z538⟩,⟨(R (R Z1282 u73 73) u81 81),Z6857,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2269,Z3415⟩,⟨⟨(R u7 Z713 7),Z5398,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7074,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2498,Z4655⟩,⟨⟨Z942,(R Z5579 u124 124),Z942,Z942⟩,⟨Z1911,Z7471,Z1911,Z1911⟩,Z2681,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4906,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z980,(R Z5750 u124 124),Z980,Z980⟩,⟨(R Z1973 u118 118),Z7584,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨(R u7 Z343 7),Z5094,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z6719,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7829,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z581,Z5317,Z581,Z581⟩,⟨(R Z1389 u92 92),Z6886,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2342 u110 110) u125 125),Z3506⟩,⟨⟨(R u32 Z770 32),Z5457,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1755,Z7168,Z1755,Z1755⟩,(R (R Z2584 u58 58) u178 178),Z4763⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z4950 u124 124),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1008,(R Z5781 u124 124),Z1008,Z1008⟩,⟨(R u71 Z2010 71),Z7701,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z2836 63)⟩,⟨⟨Z450,(R Z5155 u124 124),Z450,Z450⟩,⟨Z1195,Z6762,Z1195,Z1195⟩,Z2226,(R u63 Z3228 63)⟩,⟨⟨Z625,Z5364,Z625,Z625⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6912,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2428,Z3754⟩,⟨⟨(R Z810 u96 96),Z5477,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1821 36),Z7266,(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2642,Z4793⟩⟩,⟨⟨⟨Z287,(R Z5034 u124 124),Z287,Z287⟩,⟨Z1053,(R Z5814 u124 124),Z1053,Z1053⟩,⟨Z2054,Z7732,Z2054,Z2054⟩,Z2878⟩,⟨⟨(R u66 Z486 66),Z5193,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R Z1232 u96 96),Z6818,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u36 Z2251 36),Z3355⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5383,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7013,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2472,Z4255⟩,⟨⟨Z905,Z5503,Z905,Z905⟩,⟨(R u36 Z1837 36),Z7409,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2668,Z4816⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5073,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5841 u124 124),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2105,Z7798,Z2105,Z2105⟩,Z2923⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z5233 u124 124),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1302 28),Z6861,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2289 u100 100) u124 124),Z3427⟩,⟨⟨(R u7 Z720 7),Z5403,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1605 u127 127),Z7080,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2507,(R Z4685 u124 124)⟩,⟨⟨Z952,Z5710,Z952,Z952⟩,⟨(R (R Z1922 u69 69) u97 97),Z7481,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u36 Z2686 36),Z4872⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4918,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u28 Z984 28),Z5758,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1977,Z7605,Z1977,Z1977⟩,Z2764⟩,⟨⟨(R u71 Z364 71),Z5099,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z6725,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z7838,Z2196,Z2196⟩,(R u57 Z3022 57)⟩,⟨⟨Z594,Z5321,Z594,Z594⟩,⟨Z1393,Z6890,Z1393,Z1393⟩,(R Z2347 u125 125),Z3545⟩,⟨⟨Z780,(R Z5462 u124 124),Z780,Z780⟩,⟨(R (R Z1759 u97 97) u100 100),Z7194,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R (R Z2608 u118 118) u122 122),Z4774⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4959,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1017 u92 92),Z5790,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2018 71),Z7708,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2852⟩,⟨⟨Z459,(R Z5163 u124 124),Z459,Z459⟩,⟨(R u32 Z1202 32),Z6786,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2237,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z641,Z5368,Z641,Z641⟩,⟨Z1461,Z6941,Z1461,Z1461⟩,Z2434,Z3824⟩,⟨⟨(R u1 Z830 1),Z5482,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1825 36),Z7273,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2649,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5043,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z5821 u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2071,Z7774,Z2071,Z2071⟩,Z2897⟩,⟨⟨Z503,Z5202,Z503,Z503⟩,⟨(R u57 Z1239 57),Z6834,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2255,Z3378⟩,⟨⟨(R Z699 u94 94),Z5387,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7024,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z4307 u124 124)⟩,⟨⟨(R u66 Z909 66),Z5548,(R u66 Z909 66),(R u66 Z909 66)⟩,⟨Z1873,Z7457,Z1873,Z1873⟩,(R u36 Z2672 36),Z4856⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5079,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1123 u94 94),Z5854,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z7806,Z2136,Z2136⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z552 28),Z5272,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6866,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2294 u100 100) u124 124),Z3445⟩,⟨⟨(R u71 Z733 71),Z5408,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7125,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u57 Z2524 57),(R Z4703 u124 124)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z5719,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1928,Z7486,Z1928,Z1928⟩,Z2705,Z4877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4889,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R Z5730 u124 124),Z973,Z973⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7518,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2719⟩,⟨⟨(R u7 Z335 7),Z5084,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5864 u124 124),Z1129,Z1129⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7813,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u28 Z560 28),(R Z5290 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1347 28),Z6876,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3489⟩,⟨⟨(R u71 Z745 71),(R Z5415 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z7149,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2556 u81 81) u97 97),Z4747⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z990 28),Z5769,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1990 7),Z7639,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z369 71),Z5142,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z6749,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2214 u171 171),Z7849,(R Z2214 u171 171),(R Z2214 u171 171)⟩,(R u57 Z3034 57)⟩,⟨⟨Z599,Z5331,Z599,Z599⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6896,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u63 Z2407 63),Z3645⟩,⟨⟨Z797,Z5468,Z797,Z797⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z7246,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,Z2619,Z4784⟩⟩,⟨⟨⟨Z263,(R Z5010 u124 124),Z263,Z263⟩,⟨(R Z1022 u92 92),(R Z5800 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2024,Z7718,Z2024,Z2024⟩,Z2863⟩,⟨⟨Z479,Z5180,Z479,Z479⟩,⟨Z1220,Z6794,Z1220,Z1220⟩,Z2242,Z3318⟩,⟨⟨Z653,Z5375,Z653,Z653⟩,⟨Z1484,Z6978,Z1484,Z1484⟩,(R Z2450 u127 127),Z3979⟩,⟨⟨Z882,(R Z5492 u124 124),Z882,Z882⟩,⟨(R u36 Z1830 36),Z7302,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2661,Z4805⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5054 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5830 u124 124),Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z7781,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u128 Z2909 128)⟩,⟨⟨Z525,Z5208,Z525,Z525⟩,⟨(R u121 Z1265 121),Z6852,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u36 Z2260 36),Z3388⟩,⟨⟨Z705,Z5393,Z705,Z705⟩,⟨Z1590,Z7034,Z1590,Z1590⟩,Z2489,(R Z4581 u124 124)⟩,⟨⟨Z938,Z5572,Z938,Z938⟩,⟨Z1899,Z7465,Z1899,Z1899⟩,(R u36 Z2678 36),Z4862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4899 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z977,(R Z5741 u124 124),Z977,Z977⟩,⟨Z1957,Z7559,Z1957,Z1957⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z340 7),Z5091,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z6715,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7824,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z566 28),(R Z5308 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1379,Z6883,Z1379,Z1379⟩,Z2334,Z3501⟩,⟨⟨(R u71 Z751 71),Z5426,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1724 36),Z7163,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2576,Z4753⟩⟩,⟨⟨⟨Z141,Z4946,Z141,Z141⟩,⟨Z1002,Z5776,Z1002,Z1002⟩,⟨(R u7 Z1996 7),Z7677,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u1 Z392 1),Z5150,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z6759,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2222,(R u28 Z3080 28)⟩,⟨⟨Z615,Z5337,Z615,Z615⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6900,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u63 Z2415 63),Z3663⟩,⟨⟨(R Z807 u96 96),Z5474,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1817 u67 67) u97 97),Z7261,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R Z2634 u179 179),Z4790⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5019 u124 124),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1046,(R Z5809 u124 124),Z1046,Z1046⟩,⟨Z2044,Z7725,Z2044,Z2044⟩,(R Z2875 u127 127)⟩,⟨⟨(R u66 Z483 66),Z5187,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R Z1229 u96 96),Z6811,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u36 Z2247 36),Z3328⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5379,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6988,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2459,Z4171⟩,⟨⟨(R u66 Z902 66),(R Z5497 u124 124),(R u66 Z902 66),(R u66 Z902 66)⟩,⟨(R u36 Z1834 36),Z7385,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2665,Z4809⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5067,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5838,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),Z7792,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2914⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5216,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1288,Z6858,Z1288,Z1288⟩,Z2272,Z3422⟩,⟨⟨(R u7 Z714 7),Z5399,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1602 u96 96) u127 127),Z7075,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R u128 Z2499 128),(R Z4665 u124 124)⟩,⟨⟨Z943,(R Z5582 u124 124),Z943,Z943⟩,⟨(R (R Z1919 u69 69) u97 97),Z7473,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u36 Z2682 36),(R Z4866 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4914,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u28 Z981 28),Z5754,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7597,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2757⟩,⟨⟨(R u7 Z344 7),Z5095,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z6720,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7831,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z587,Z5318,Z587,Z587⟩,⟨(R Z1390 u92 92),Z6887,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2344 u110 110) u125 125),Z3519⟩,⟨⟨(R u32 Z774 32),Z5458,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u66 Z1756 66),Z7169,(R u66 Z1756 66),(R u66 Z1756 66)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4766 u124 124)⟩⟩,⟨⟨⟨Z184,Z4952,Z184,Z184⟩,⟨Z1009,Z5783,Z1009,Z1009⟩,⟨(R u71 Z2012 71),Z7703,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z2839 63)⟩,⟨⟨Z452,Z5157,Z452,Z452⟩,⟨(R u32 Z1196 32),Z6764,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2230,(R u63 Z3231 63)⟩,⟨⟨Z628,Z5365,Z628,Z628⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6925,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2429,Z3756⟩,⟨⟨(R u1 Z814 1),Z5478,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1822 36),Z7267,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2645,Z4794⟩⟩,⟨⟨⟨Z288,Z5036,Z288,Z288⟩,⟨Z1058,Z5817,Z1058,Z1058⟩,⟨Z2058,Z7769,Z2058,Z2058⟩,Z2884⟩,⟨⟨(R Z489 u73 73),Z5198,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨(R Z1233 u96 96),Z6830,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2252,Z3357⟩,⟨⟨Z679,Z5384,Z679,Z679⟩,⟨(R Z1499 u125 125),Z7014,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4277⟩,⟨⟨(R u66 Z906 66),(R Z5504 u124 124),(R u66 Z906 66),(R u66 Z906 66)⟩,⟨(R u36 Z1838 36),Z7442,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u36 Z2669 36),(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5074,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R Z5845 u124 124),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z7799,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 Z2924 128)⟩,⟨⟨Z546,(R Z5266 u124 124),Z546,Z546⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6862,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R Z2290 u100 100),Z3428⟩,⟨⟨(R u7 Z722 7),Z5404,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7092,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R u57 Z2509 57),(R Z4687 u124 124)⟩,⟨⟨Z961,Z5712,Z961,Z961⟩,⟨(R (R Z1923 u69 69) u97 97),Z7483,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2693,Z4873⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z4919 u124 124),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u28 Z985 28),(R Z5759 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1981 7),Z7607,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z365 71),(R Z5100 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z6726,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,Z7840,Z2198,Z2198⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z595 u92 92),Z5322,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6892,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2401,Z3546⟩,⟨⟨Z785,Z5464,Z785,Z785⟩,⟨Z1765,Z7198,Z1765,Z1765⟩,(R Z2610 u122 122),Z4775⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4960,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1018 u92 92),Z5793,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2019 71),Z7710,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2854⟩,⟨⟨(R Z462 u2 2),Z5165,(R Z462 u2 2),(R Z462 u2 2)⟩,⟨Z1205,Z6788,Z1205,Z1205⟩,Z2238,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5369,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6944,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2438,Z3825⟩,⟨⟨Z864,(R Z5486 u124 124),Z864,Z864⟩,⟨(R u36 Z1826 36),Z7278,(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2655,Z4799⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z5045 u124 124),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R Z1073 u69 69),Z5823,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2072,Z7777,Z2072,Z2072⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z514,Z5203,Z514,Z514⟩,⟨(R u57 Z1242 57),Z6835,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u36 Z2256 36),Z3382⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5388 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7027,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2485,Z4351⟩,⟨⟨(R u66 Z910 66),(R Z5549 u124 124),(R u66 Z910 66),(R u66 Z910 66)⟩,⟨Z1879,Z7458,Z1879,Z1879⟩,Z2673,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5080,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5855 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2138,Z7808,Z2138,Z2138⟩,(R u57 Z2941 57)⟩,⟨⟨Z553,Z5273,Z553,Z553⟩,⟨(R (R Z1339 u94 94) u122 122),Z6867,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2295,Z3446⟩,⟨⟨(R u71 Z736 71),Z5409,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z7126,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R u57 Z2525 57),Z4735⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5722,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1931,Z7487,Z1931,Z1931⟩,(R (R Z2713 u100 100) u124 124),(R Z4881 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,Z5734,Z974,Z974⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7520,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2731⟩,⟨⟨(R u7 Z336 7),Z5085,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5866 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7815,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z563 28),(R Z5296 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1349 28),Z6878,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3491⟩,⟨⟨(R u71 Z746 71),Z5421,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z7150,Z1712,Z1712⟩,Z2560,Z4748⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z993 u148 148),Z5770,(R Z993 u148 148),(R Z993 u148 148)⟩,⟨(R u7 Z1992 7),Z7641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2825⟩,⟨⟨(R u71 Z370 71),Z5145,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z6755,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2215 u171 171),Z7851,(R Z2215 u171 171),(R Z2215 u171 171)⟩,(R u121 Z3058 121)⟩,⟨⟨Z603,Z5334,Z603,Z603⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6897,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u63 Z2409 63),Z3647⟩,⟨⟨Z799,Z5469,Z799,Z799⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z7257,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,Z2620,Z4785⟩⟩,⟨⟨⟨Z267,Z5014,Z267,Z267⟩,⟨Z1023,Z5802,Z1023,Z1023⟩,⟨Z2030,Z7721,Z2030,Z2030⟩,Z2864⟩,⟨⟨(R u66 Z480 66),(R Z5181 u124 124),(R u66 Z480 66),(R u66 Z480 66)⟩,⟨Z1221,Z6795,Z1221,Z1221⟩,Z2243,Z3319⟩,⟨⟨Z654,Z5376,Z654,Z654⟩,⟨Z1485,Z6979,Z1485,Z1485⟩,(R Z2451 u127 127),Z4031⟩,⟨⟨(R Z885 u2 2),Z5494,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u36 Z1831 36),Z7340,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2662,Z4806⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5057,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5832,Z1079,Z1079⟩,⟨(R Z2081 u100 100),Z7787,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2910⟩,⟨⟨Z526,Z5212,Z526,Z526⟩,⟨(R u121 Z1268 121),Z6854,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2261,Z3390⟩,⟨⟨(R u7 Z707 7),(R Z5395 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,Z7061,Z1591,Z1591⟩,(R u128 Z2490 128),Z4603⟩,⟨⟨Z940,Z5573,Z940,Z940⟩,⟨Z1900,Z7466,Z1900,Z1900⟩,Z2679,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z4901 u124 124),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u28 Z978 28),(R Z5745 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7562,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u7 Z341 7),Z5092,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z6716,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7825,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z2962 121)⟩,⟨⟨Z577,(R Z5310 u124 124),Z577,Z577⟩,⟨Z1384,Z6884,Z1384,Z1384⟩,Z2336,Z3503⟩,⟨⟨Z754,(R Z5429 u124 124),Z754,Z754⟩,⟨(R u36 Z1726 36),Z7164,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4761⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4947,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1003,(R Z5777 u124 124),Z1003,Z1003⟩,⟨(R u7 Z1997 7),Z7679,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2833 63)⟩,⟨⟨(R u1 Z398 1),Z5151,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,Z6760,Z1182,Z1182⟩,Z2223,(R u28 Z3091 28)⟩,⟨⟨Z620,(R Z5338 u124 124),Z620,Z620⟩,⟨(R u28 Z1410 28),Z6909,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u63 Z2417 63),Z3696⟩,⟨⟨(R Z808 u96 96),Z5475,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1819 36),Z7262,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2635 u179 179),Z4791⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5025,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1049,Z5811,Z1049,Z1049⟩,⟨Z2045,Z7728,Z2045,Z2045⟩,(R Z2876 u127 127)⟩,⟨⟨(R u66 Z484 66),(R Z5188 u124 124),(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R Z1230 u96 96),Z6813,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2248,Z3351⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5380 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6990,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2461,(R Z4183 u124 124)⟩,⟨⟨Z903,Z5499,Z903,Z903⟩,⟨(R u36 Z1835 36),Z7389,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2666,Z4810⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5070,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5839,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z7793,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z2921 128)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5218,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R u28 Z1290 28),Z6859,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2275,Z3424⟩,⟨⟨(R u7 Z716 7),Z5400,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z7077,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u128 Z2500 128),(R Z4667 u124 124)⟩,⟨⟨Z948,(R Z5584 u124 124),Z948,Z948⟩,⟨(R (R Z1920 u69 69) u97 97),Z7479,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u36 Z2683 36),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4916,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z982,Z5755,Z982,Z982⟩,⟨(R (R Z1975 u110 110) u118 118),Z7600,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2758⟩,⟨⟨(R u71 Z362 71),Z5096,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z6723,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z7832,Z2189,Z2189⟩,(R u57 Z3020 57)⟩,⟨⟨Z590,Z5319,Z590,Z590⟩,⟨(R Z1391 u92 92),Z6888,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2345 u110 110) u125 125),Z3521⟩,⟨⟨(R u32 Z775 32),Z5459,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u66 Z1757 66),Z7170,(R u66 Z1757 66),(R u66 Z1757 66)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4768⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4955,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1012,(R Z5784 u124 124),Z1012,Z1012⟩,⟨(R u71 Z2013 71),Z7705,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z2840 63)⟩,⟨⟨Z453,Z5158,Z453,Z453⟩,⟨(R u32 Z1197 32),Z6784,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2233,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z629,Z5366,Z629,Z629⟩,⟨(R u28 Z1418 28),Z6927,(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2431,Z3757⟩,⟨⟨(R u1 Z817 1),(R Z5479 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1823 36),Z7269,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2646,Z4795⟩⟩,⟨⟨⟨Z289,Z5038,Z289,Z289⟩,⟨Z1064,Z5819,Z1064,Z1064⟩,⟨Z2059,Z7771,Z2059,Z2059⟩,Z2885⟩,⟨⟨Z493,Z5199,Z493,Z493⟩,⟨(R Z1234 u96 96),Z6831,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u36 Z2253 36),Z3372⟩,⟨⟨Z680,Z5385,Z680,Z680⟩,⟨Z1553,Z7018,Z1553,Z1553⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4295⟩,⟨⟨(R u66 Z907 66),(R Z5506 u124 124),(R u66 Z907 66),(R u66 Z907 66)⟩,⟨(R (R u36 Z1839 36) u164 164),Z7443,(R (R u36 Z1839 36) u164 164),(R (R u36 Z1839 36) u164 164)⟩,Z2670,Z4849⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5077,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5848 u124 124),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z7800,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2927 u118 118)⟩,⟨⟨Z547,Z5268,Z547,Z547⟩,⟨Z1322,Z6864,Z1322,Z1322⟩,(R (R Z2292 u100 100) u124 124),Z3430⟩,⟨⟨(R u7 Z723 7),Z5405,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7093,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u57 Z2512 57),Z4699⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5714,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨Z1924,Z7484,Z1924,Z1924⟩,Z2696,(R Z4874 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4921,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z986,Z5762,Z986,Z986⟩,⟨(R u7 Z1984 7),Z7613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z366 71),Z5111,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z6732,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z7844,Z2207,Z2207⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R Z596 u92 92),Z5323,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1397 28),Z6893,(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2402,Z3582⟩,⟨⟨Z788,Z5465,Z788,Z788⟩,⟨(R u36 Z1773 36),Z7199,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2611 u118 118) u122 122),Z4780⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4962,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1019,(R Z5794 u124 124),Z1019,Z1019⟩,⟨(R u71 Z2021 71),Z7713,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2855⟩,⟨⟨(R Z466 u2 2),(R Z5170 u124 124),(R Z466 u2 2),(R Z466 u2 2)⟩,⟨Z1209,Z6789,Z1209,Z1209⟩,Z2239,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z5371 u124 124),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6952,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2440,Z3854⟩,⟨⟨Z875,Z5488,Z875,Z875⟩,⟨(R u36 Z1827 36),Z7284,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2658,Z4802⟩⟩,⟨⟨⟨Z293,(R Z5049 u124 124),Z293,Z293⟩,⟨(R (R Z1074 u69 69) u81 81),Z5824,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2076,Z7778,Z2076,Z2076⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z515,Z5204,Z515,Z515⟩,⟨(R u57 Z1244 57),Z6848,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u36 Z2257 36),Z3384⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5390,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z7028,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,(R u128 Z2486 128),(R Z4363 u124 124)⟩,⟨⟨(R Z912 u81 81),(R Z5557 u124 124),(R Z912 u81 81),(R Z912 u81 81)⟩,⟨Z1893,Z7461,Z1893,Z1893⟩,(R u36 Z2674 36),Z4859⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5081,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5857,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2145,Z7809,Z2145,Z2145⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z554 28),Z5274,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6869,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2306,Z3469⟩,⟨⟨(R u71 Z739 71),(R Z5410 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z7137,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2535 121),Z4736⟩,⟨⟨Z970,(R Z5723 u124 124),Z970,Z970⟩,⟨Z1937,Z7488,Z1937,Z1937⟩,(R (R Z2716 u100 100) u124 124),Z4883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31204 ok31204)
