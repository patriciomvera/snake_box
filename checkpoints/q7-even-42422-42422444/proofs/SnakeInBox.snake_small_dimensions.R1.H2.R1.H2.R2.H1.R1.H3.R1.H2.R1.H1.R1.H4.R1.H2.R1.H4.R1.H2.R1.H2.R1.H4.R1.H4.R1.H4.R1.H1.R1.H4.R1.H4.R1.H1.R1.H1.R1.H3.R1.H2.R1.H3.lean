import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s24712 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026906483658555416) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 136355146186806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 5682263784414951669772) (lf 44535388921869) (lf 44535388921869)) (lf 2007261)) (node (node (lf 42334217805837) (lf 139653278367768) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 8486457149184428113996) (lf 7449485359) (lf 7449485359)) (node (lf 16577716439) (lf 7231952420594004721684) (lf 16577716439) (lf 16577716439)) (lf 3211559)) (node (node (lf 83417800140907063963435012) (lf 900814488306368556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 137997836746760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15504007331) (lf 7453313358275015016484) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 103914654638235) (lf 8633995059783214399540) (lf 103914654638235) (lf 103914654638235)) (node (lf 55530505183301) (lf 138000118644778) (lf 55530505183301) (lf 55530505183301)) (lf 16040911023) (lf 963869282075574283))) (node (node (node (lf 1597579) (lf 954862082686615576) (lf 1597579) (lf 1597579)) (node (lf 101166882275492) (lf 1117010367815008314) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989323) (lf 7231799293808627335180) (lf 6375989323) (lf 6375989323)) (lf 3260675)) (node (node (lf 647185) (lf 8412526031313100505116) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 139654621397068) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 8191048005539336503318) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473717)) (node (node (lf 30238650343447) (lf 7822338316140471222316) (lf 30238650343447) (lf 30238650343447)) (node (lf 105016045559979) (lf 1103483073708097556) (lf 105016045559979) (lf 105016045559979)) (node (lf 61029942616103) (lf 7453367404769078444074) (lf 61029942616103) (lf 61029942616103)) (lf 3162479)) (node (node (lf 2214846487) (lf 1117012566435643444) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 138002265931850) (lf 125908377182341) (lf 125908377182341)) (lf 974947) (lf 16644137014))) (node (node (node (lf 11074084997) (lf 981886979388424216) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 8486421118188385828936) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107619411) (lf 7453250294686092181516) (lf 6107619411) (lf 6107619411)) (lf 3293453)) (node (node (lf 5435957261) (lf 8412616103305648078876) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 139654621462612) (lf 3959840787) (lf 3959840787)) (node (lf 1810637) (lf 7453367393773962166294) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 31338296188949) (lf 1117012565898772524) (lf 31338296188949) (lf 31338296188949)) (node (lf 12684992669) (lf 1130514567479771162) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098538) (lf 909831583702794302) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3383707)) (node (node (lf 2886000675) (lf 954873077803057206) (lf 2886000675) (lf 2886000675)) (node (lf 126458200178888) (lf 7231790284410349322248) (lf 126458200178888) (lf 126458200178888)) (lf 2056419) (lf 1053954470104891403))) (node (node (node (lf 9740205138888510980100) (lf 1035940071326973976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1144031966518755400) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916741) (lf 6051252713483388846100) (lf 14295916741) (lf 14295916741)) (lf 3522841)) (node (node (lf 1812127763) (lf 8634103132980131954716) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 1117019166726733924) (lf 103915996995733) (lf 103915996995733)) (node (lf 140202699612367) (lf 7010591498306157215776) (lf 140202699612367) (lf 140202699612367)) (lf 3391829)) (node (node (lf 981870491076804746) (lf 8043618184630142189620) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 401441) (lf 1130525563267301412) (lf 401441) (lf 401441)) (lf 1941709) (lf 981870486713761803)) (node (node (lf 15369281699) (lf 139652204494902) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 7453250292487068925960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130791) (lf 1035953265466703883)))) (node (node (node (node (lf 155659) (lf 900814488306286616) (lf 155659) (lf 155659)) (node (lf 126455515504802) (lf 7822320309438543102010) (lf 126455515504802) (lf 126455515504802)) (node (lf 112713566560397) (lf 6272559594774731063308) (lf 112713566560397) (lf 112713566560397)) (lf 1810621)) (node (node (lf 112709673787525) (lf 136355146186776) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 1117010369022967884) (lf 4228243495) (lf 4228243495)) (node (lf 16711868629) (lf 7231979442191768993812) (lf 16711868629) (lf 16711868629)) (lf 3326247)) (node (node (lf 99516339626117) (lf 1026915279751790636) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655833) (lf 1130484879725854732) (lf 3825655833) (lf 3825655833)) (node (lf 1876069) (lf 855774096133701668) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 88521223348365) (lf 8043735278220454035508) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713432342723) (lf 138000521101360) (lf 112713432342723) (lf 112713432342723)) (lf 131407411994831) (lf 1053941278180196404))) (node (node (node (lf 873787397950750852) (lf 1035926877187244056) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 101166882259080) (lf 1144034164602519610) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966972619) (lf 7010456379322219577356) (lf 14966972619) (lf 14966972619)) (lf 3514795)) (node (node (lf 647215) (lf 900805692213346332) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 1144031967324061780) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 6789140491931134230550) (lf 122610245066907) (lf 122610245066907)) (lf 3408183)) (node (node (lf 84023517438318590189256710) (lf 1117004869317263404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911211163) (lf 1130488178931875862) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007335) (lf 7231979461982978293816) (lf 15504007335) (lf 15504007335)) (lf 3482023)) (node (node (lf 4228112411) (lf 1144039661758087220) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 138003608223824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 811059) (lf 981886982677020730))) (node (node (node (lf 13221601413) (lf 139650459451416) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 7896161336625625464904) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 7231952416195958210572) (lf 14295916691) (lf 14295916691)) (lf 3260687)) (node (node (lf 3288604689) (lf 1144026466007744540) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1117018066275565654) (lf 12550824099) (lf 12550824099)) (node (lf 14832738461) (lf 82470352060438) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 10330428900450345582600) (lf 1144039661221216300) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 140200551866543) (lf 1130493677161185312) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407411962027) (lf 999906875724660804) (lf 131407411962027) (lf 131407411962027)) (lf 3624075275)) (node (node (lf 15235063971) (lf 1053952271081603126) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 6789077433839769534472) (lf 44535120437257) (lf 44535120437257)) (lf 1859763) (lf 981901273039798283))) (node (node (node (lf 109960827576452) (lf 1026937269984591896) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577741) (lf 1117012567777820744) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 7453205263087864905748) (lf 121510330671253) (lf 121510330671253)) (lf 3277083)) (node (node (lf 14161191059) (lf 1117019161894895644) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 139654621593700) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810593) (lf 855771897110446112) (lf 1810593) (lf 1810593)) (lf 3539285)) (node (node (lf 1286173) (lf 7822320306140008218676) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 1130507971215212582) (lf 1614019) (lf 1614019)) (lf 15906480301) (lf 136349911965724)) (node (node (lf 15369347237) (lf 139652338729014) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 7453340364479616499720) (lf 120410282221763) (lf 120410282221763)) (lf 16577781975) (lf 1053968763756265483)))) (node (node (node (node (lf 548899) (lf 981879282806915096) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 8486403096093294919738) (lf 12416589991) (lf 12416589991)) (node (lf 990904631520952460) (lf 7231790286609372577804) (lf 990904631520952460) (lf 990904631520952460)) (lf 140204310257855)) (node (node (lf 112711552966797) (lf 7527046286976412385308) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 1144034165810479180) (lf 11879702695) (lf 11879702695)) (node (lf 1745097) (lf 882786897804951572) (lf 1745097) (lf 1745097)) (lf 3375405)) (node (node (lf 810733704834072708) (lf 7379535393577343860780) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 1130507969470382092) (lf 1531963) (lf 1531963)) (node (lf 1603336999258325028) (lf 7453340380972290916390) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 121506572181645) (lf 1144030865664933940) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 138001057972280) (lf 125908377182403) (lf 125908377182403)) (lf 140203773452463) (lf 102258474139655))) (node (node (node (lf 2483101701) (lf 109955995058200) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1144040761672384570) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 7453205258689818394636) (lf 16040845519) (lf 16040845519)) (lf 3227913)) (node (node (lf 1695889) (lf 1053928081825644572) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 1144034166347350100) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675162) (lf 7231952421693516349462) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391803)) (node (node (lf 1753239) (lf 8634031084182186917932) (lf 1753239) (lf 1753239)) (node (lf 9224227824150619963546) (lf 1130504671606538262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781927) (lf 855785091249979448) (lf 16577781927) (lf 16577781927)) (lf 3473779)) (node (node (lf 6375858207) (lf 1144042960293019700) (lf 6375858207) (lf 6375858207)) (node (lf 15503843529) (lf 7010393326728413020168) (lf 15503843529) (lf 15503843529)) (lf 2056437) (lf 136351925231674))) (node (node (node (lf 7231862348606289805445) (lf 981894675969933336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 8634031099575349706824) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 7453340366678639755276) (lf 14698569923) (lf 14698569923)) (lf 3195157)) (node (node (lf 10805715085) (lf 8634031075386093895708) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 1144042962574721110) (lf 31339638464533) (lf 31339638464533)) (node (lf 12913148743045081579550) (lf 828746999200677914) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457357)) (node (node (lf 85232590831888008332066826) (lf 139654621134892) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17047216302) (lf 1130514567882424352) (lf 17047216302) (lf 17047216302)) (lf 9224444023324234301610) (lf 16643194887)) (node (node (lf 12013887651) (lf 1026932871938015286) (lf 12013887651) (lf 12013887651)) (node (lf 1646729) (lf 675614717875765256) (lf 1646729) (lf 1646729)) (lf 2007269) (lf 139652204494859))) (node (node (node (lf 352267) (lf 139652204494872) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 1117018065336041544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856248672278) (lf 6789140490831622602772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440925)) (node (node (lf 12013756563) (lf 810742494550982700) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 1130485978969063432) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7181475939) (lf 999887084515360800) (lf 7181475939) (lf 7181475939)) (lf 3473751)) (node (node (lf 18143888187405) (lf 8486403092794760036404) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 137999850209318) (lf 1663171) (lf 1663171)) (lf 1648378493627121710) (lf 918828887084204043)) (node (node (lf 125906229502117) (lf 136354072313910) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314768067) (lf 7453367386077380771848) (lf 129207314768067) (lf 129207314768067)) (lf 2089211) (lf 136355146186763)))) (node (node (node (node (lf 1335429) (lf 136350984929304) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 1117004870256787514) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 666609717644263436) (lf 1695823) (lf 1695823)) (lf 1148555360443547838)) (node (node (lf 7527046286980976582794) (lf 1144008873821437980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 8634112166567665778764) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 81370840432660) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 7822230220957683957892) (lf 7896107278036934131756) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629402) (lf 137998105378828) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099004218327990436) (lf 828755795293700138) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3441003)) (node (node (lf 8117414157133615939724) (lf 1144031965176578100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907571875973) (lf 1130525565012131902) (lf 125907571875973) (lf 125907571875973)) (lf 15973843120) (lf 119852807667723))) (node (node (node (lf 4630683653) (lf 128649974431768) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 7822338331533634011208) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513254010252492816) (lf 7231862344203410636812) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3178765)) (node (node (lf 113261375783050) (lf 1116994972638724124) (lf 113261375783050) (lf 113261375783050)) (node (lf 3959857203) (lf 1117019165652992084) (lf 3959857203) (lf 3959857203)) (node (lf 14832853205) (lf 7453340372176197894166) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 18143619768329) (lf 1117010366875484204) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107373) (lf 1130534358420930582) (lf 12685107373) (lf 12685107373)) (node (lf 197919140249672) (lf 999900278654894136) (lf 197919140249672) (lf 197919140249672)) (lf 3449251)) (node (node (lf 10805813393) (lf 1053944574500094006) (lf 10805813393) (lf 10805813393)) (node (lf 15503909071) (lf 5534689829625983565832) (lf 15503909071) (lf 15503909071)) (lf 2056439) (lf 1053952273296474184))) (node (node (node (lf 1122313) (lf 136352864206872) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 8412679177889687191624) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681647124) (lf 6789077440436839301140) (lf 186922681647124) (lf 186922681647124)) (lf 3277079)) (node (node (lf 11879587985) (lf 1117010365801742364) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 1117019166055645274) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038159) (lf 882790196339834906) (lf 14967038159) (lf 14967038159)) (lf 3244369)) (node (node (lf 120407060603027) (lf 1053941275965177908) (lf 120407060603027) (lf 120407060603027)) (node (lf 516145) (lf 1130507971080994852) (lf 516145) (lf 516145)) (lf 15906726117) (lf 774704900767711243)) (node (node (lf 55528894341157) (lf 963886874261880886) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 693629116385280008) (lf 58829979639883) (lf 58829979639883)) (lf 7986798679) (lf 1035947767908483083))) (node (node (node (lf 1400971) (lf 136354072313880) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 1117021363870974024) (lf 1433647) (lf 1433647)) (node (lf 14967038103) (lf 6494019607249497178132) (lf 14967038103) (lf 14967038103)) (lf 3277089)) (node (node (lf 29139004497941) (lf 8043591158634331406380) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 1130496974085505032) (lf 31339772698647) (lf 31339772698647)) (node (lf 15369789635) (lf 6789194542823244169252) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 1279038238836817932) (lf 7822338320538517733428) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235375299) (lf 1130511270018580522) (lf 15235375299) (lf 15235375299)) (lf 16040943823) (lf 139649519812619)) (node (node (lf 56628540203047) (lf 139653278367798) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 909801898499457032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2056429) (lf 17047683211))))) (node (node (node (node (node (lf 155653) (lf 136349911056408) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 139653681070134) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 5903624713299868942348) (lf 42336231399437) (lf 42336231399437)) (lf 2007229)) (node (node (lf 80999653353768227677749252) (lf 1053968763756265496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 8634031101774372962380) (lf 3154468903) (lf 3154468903)) (node (lf 14967038103) (lf 828743700665794580) (lf 14967038103) (lf 14967038103)) (lf 3227943)) (node (node (lf 99516339626131) (lf 918828887084285996) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 1130525561388253192) (lf 1515577) (lf 1515577)) (node (lf 15772442819) (lf 828752496758816804) (lf 15772442819) (lf 15772442819)) (lf 3342687)) (node (node (lf 121506840682651) (lf 1117004869854134324) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042054213) (lf 1130534359763107882) (lf 55531042054213) (lf 55531042054213)) (lf 17114718415) (lf 981883680853491723))) (node (node (node (lf 1335443) (lf 963869282075574296) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 1144031965579231290) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 7453160222693544607756) (lf 7449731147) (lf 7449731147)) (lf 3293443)) (node (node (lf 253963) (lf 8633886960198017777692) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 8043744303011894837332) (lf 1450033) (lf 1450033)) (node (lf 12765570287405265141786) (lf 6789122477532624715798) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506485)) (node (node (lf 47830836387863) (lf 7896125292435443646508) (lf 47830836387863) (lf 47830836387863)) (node (lf 105016045559963) (lf 1130507970007253012) (lf 105016045559963) (lf 105016045559963)) (node (lf 13208400242012188368994) (lf 828759093828583472) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3285391)) (node (node (lf 4228128799) (lf 1144034164199866420) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 1130525565817438282) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 974931) (lf 918836587893719098))) (node (node (node (lf 13221568645) (lf 1026922976333217816) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 8633995070778330677320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430150867) (lf 765688909446594572) (lf 14430150867) (lf 14430150867)) (lf 3162383)) (node (node (lf 2214731785) (lf 1117002669220233244) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 8412697199984778100822) (lf 12550840499) (lf 12550840499)) (node (lf 1810589) (lf 882787995705966614) (lf 1810589) (lf 1810589)) (lf 3359043)) (node (node (lf 31337759285257) (lf 1144034163662995500) (lf 31337759285257) (lf 31337759285257)) (node (lf 851282596235411612) (lf 137999044706330) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1630363545428901930) (lf 104460584615998) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85763786211339)) (node (node (lf 11208532131) (lf 963880277192015926) (lf 11208532131) (lf 11208532131)) (node (lf 126458200178882) (lf 7453151213295266594824) (lf 126458200178882) (lf 126458200178882)) (lf 2056403) (lf 136353132675083))) (node (node (node (lf 9740205143287027277830) (lf 136353132675096) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 8412697192288196706376) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916693) (lf 6789122476433113088020) (lf 14295916693) (lf 14295916693)) (lf 3162395)) (node (node (lf 10134659219) (lf 1117018062383251484) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1144040764490956900) (lf 99517816152213) (lf 99517816152213)) (node (lf 1144036915530088654) (lf 828750297735561248) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424597)) (node (node (lf 981886983818403978) (lf 1116994974249336884) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1441185969377509408) (lf 1130534359360454692) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 1941677) (lf 1026906483658555403)) (node (node (lf 125905692565667) (lf 981902372551442486) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 7010591485112017682440) (lf 113813212455107) (lf 113813212455107)) (lf 16712130775) (lf 136354743484427)))) (node (node (node (node (lf 286731) (lf 918828887084204056) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 7896107285733515526202) (lf 11879637157) (lf 11879637157)) (node (lf 130305886871693) (lf 6493920523659648335884) (lf 130305886871693) (lf 130305886871693)) (lf 1126034063100707004)) (node (node (lf 95118293082253) (lf 139653681070104) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 1144031966787190860) (lf 7449468967) (lf 7449468967)) (node (lf 1761481) (lf 855765298430066708) (lf 1761481) (lf 1761481)) (lf 3162411)) (node (node (lf 117108525670533) (lf 1053936877918666796) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 1130488178260787212) (lf 3825639449) (lf 3825639449)) (node (lf 57731139018789) (lf 7453250308979743342630) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 121506840682645) (lf 8412670159695316156468) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853827) (lf 1130525564072607792) (lf 117111478853827) (lf 117111478853827)) (lf 131407411994799) (lf 136351521865739))) (node (node (node (lf 1089541) (lf 1053941275965161496) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1117018064396517434) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 7453178237092054122508) (lf 16040714443) (lf 16040714443)) (lf 3547567)) (node (node (lf 81605370723245044590002182) (lf 918820090991263772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450159) (lf 8412697198885266473044) (lf 1450159) (lf 1450159)) (node (lf 122610245001371) (lf 7453232285785140805654) (lf 122610245001371) (lf 122610245001371)) (lf 3424567)) (node (node (lf 84023517546408279781031942) (lf 1144026467081486380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 1130491477466808342) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577847527) (lf 7453340390867895566392) (lf 16577847527) (lf 16577847527)) (lf 3359091)) (node (node (lf 6375596059) (lf 8634112153373526245428) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 138004682096720) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 679987) (lf 1035930175722176523))) (node (node (node (lf 11074183301) (lf 918844280247222296) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 8043735289215570313288) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 7453313345080875483148) (lf 14698602707) (lf 14698602707)) (lf 3293455)) (node (node (lf 5436088337) (lf 8043735265026314502172) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1144039664039788630) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 7010483408616565243930) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 1269787) (lf 1117019162968637484) (lf 1269787) (lf 1269787)) (node (lf 12819316910) (lf 1130494776672829472) (lf 12819316910) (lf 12819316910)) (node (lf 131407411765419) (lf 999906876395864132) (lf 131407411765419) (lf 131407411765419)) (lf 102258473893899)) (node (node (lf 11476983971) (lf 136352864206902) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 7010438362724686807048) (lf 57729259970569) (lf 57729259970569)) (lf 1728691) (lf 1035944469373550603))) (node (node (node (lf 1138699) (lf 1035944469373550616) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 1144034165542043720) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 720657311219318804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293467)) (node (node (lf 10403111059) (lf 1117021360918183964) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1117021365884239974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14899970208) (lf 7453367399271520305184) (lf 14899970208) (lf 14899970208)) (lf 3359063)) (node (node (lf 18143888236565) (lf 7896107282434980642868) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1130514568285077542) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 139648445939723)) (node (node (lf 12148056197) (lf 1026940568519524406) (lf 12148056197) (lf 12148056197)) (node (lf 129206375243971) (lf 855758701360300040) (lf 129206375243971) (lf 129206375243971)) (lf 1144050661371723990) (lf 136354877718539)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026915279751708696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 8633977048683239768122) (lf 11879637129) (lf 11879637129)) (node (lf 1062962225558880396) (lf 7453151215494289850380) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 140203773386943)) (node (node (lf 6346382602072256233604) (lf 7822194192156302082076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 8486529206778466173004) (lf 12819243183) (lf 12819243183)) (node (lf 2040021) (lf 909808493958610964) (lf 2040021) (lf 2040021)) (lf 3457325)) (node (node (lf 954848892909928580) (lf 1116994973712465964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576050203) (lf 1130514566540247052) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603338648727093284) (lf 7010555475006696325162) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3228009)) (node (node (lf 6936696433977169445004) (lf 8043744285419708792884) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840344261) (lf 1130511271360757822) (lf 125907840344261) (lf 125907840344261)) (lf 9372022478413690945710) (lf 102263909990454))) (node (node (node (lf 4630585349) (lf 116553870131224) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1117021362931449914) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396576851988690042896) (lf 6272631652368769122316) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260681)) (node (node (lf 1433739) (lf 136349911269404) (lf 1433739) (lf 1433739)) (node (lf 1450129) (lf 8634103163766457532500) (lf 1450129) (lf 1450129)) (node (lf 9224371956933029609626) (lf 7453313350578433622038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440955)) (node (node (lf 18143619768341) (lf 1117009267363840044) (lf 18143619768341) (lf 18143619768341)) (node (lf 9224218816401005428890) (lf 1130507970141470742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1108016365720846502) (lf 7453367412465659838520) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506547)) (node (node (lf 1318945) (lf 139654621200436) (lf 1318945) (lf 1318945)) (node (lf 15503909065) (lf 7231754255613330292744) (lf 15503909065) (lf 15503909065)) (lf 2007267) (lf 139650459451403))) (node (node (node (lf 73735) (lf 1026930672914726936) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 1117009269242888264) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 855760900383555596) (lf 14698569875) (lf 14698569875)) (lf 3162391)) (node (node (lf 11879456909) (lf 1117009266290098204) (lf 11879456909) (lf 11879456909)) (node (lf 1387139475112869924) (lf 139654621478998) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967070935) (lf 7231979445490303877146) (lf 14967070935) (lf 14967070935)) (lf 3490125)) (node (node (lf 85232590957989897477251082) (lf 900818886352879668) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228325425) (lf 137999447359520) (lf 4228325425) (lf 4228325425)) (lf 9224435015574619766954) (lf 16643194891)) (node (node (lf 15235113123) (lf 1053954470104891446) (lf 15235113123) (lf 15235113123)) (node (lf 13490495625) (lf 7010456377123196321800) (lf 13490495625) (lf 13490495625)) (lf 2007253) (lf 1035945568885194763))) (node (node (node (lf 614411) (lf 136353803845656) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1144039663100264520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1540295949585891350) (lf 7231862348601457147924) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3473693)) (node (node (lf 14161240211) (lf 7379508371979579588652) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 1130488177992351752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7181492323) (lf 6789149506826970382372) (lf 7181492323) (lf 7181492323)) (lf 3359067)) (node (node (lf 10477894764999764770828) (lf 8633977045384704884788) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1728707) (lf 1130534359494672422) (lf 1728707) (lf 1728707)) (lf 1648378493358686254) (lf 1035922479140667403)) (node (node (lf 125905692565637) (lf 139652607197238) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 882780299124572168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056427) (lf 136355146457194)))) (node (node (node (node (lf 1597573) (lf 139649519812632) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 1144026468021010490) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 8781316788803793485836) (lf 5436465227) (lf 5436465227)) (lf 1148555359906676926)) (node (node (lf 7527046286980775231620) (lf 7379508363183486566428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 1117019165116121164) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1071938082557263892) (lf 52232909840411) (lf 52232909840411)) (lf 3375413)) (node (node (lf 954862087519248516) (lf 8043681230626878980140) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814563866) (lf 1130534357749841932) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9003074083391570215076) (lf 7231979454286396899370) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457387)) (node (node (lf 8117414155484147122316) (lf 8412697181293080428596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377247941) (lf 138001460822078) (lf 125908377247941) (lf 125908377247941)) (lf 15973843120) (lf 119856096297014))) (node (node (node (lf 4630814725) (lf 16643440664) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 7896125307828606435400) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728595) (lf 7453223273088327909388) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 1187857) (lf 7527172387765978988572) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 1144040763417215060) (lf 3557187619) (lf 3557187619)) (node (lf 14832853197) (lf 855766397941694486) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 31338296188951) (lf 1144031964639707180) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685107357) (lf 1130494776270176282) (lf 12685107357) (lf 12685107357)) (node (lf 1925227) (lf 101162049732664) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 10805805200) (lf 136351924568118) (lf 10805805200) (lf 10805805200)) (node (lf 117661570236610) (lf 5903624711100845686792) (lf 117661570236610) (lf 117661570236610)) (lf 2023651) (lf 136352864206859))) (node (node (node (lf 40133852209157) (lf 139651399090200) (lf 40133852209157) (lf 40133852209157)) (node (lf 103915728511147) (lf 8486466154184659615816) (lf 103915728511147) (lf 103915728511147)) (node (lf 1531270608053633044) (lf 7010438369321756573716) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293463)) (node (node (lf 792721505079361672) (lf 1144031963565965340) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1387139475112755220) (lf 1117021365078933594) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 17114587351) (lf 84669375315994) (lf 17114587351) (lf 17114587351)) (lf 3293521)) (node (node (lf 120409073885339) (lf 136351521882164) (lf 120409073885339) (lf 120409073885339)) (node (lf 516129) (lf 1103489671851704356) (lf 516129) (lf 516129)) (lf 15906726093) (lf 810733698323546123)) (node (node (lf 10773132750418740527108) (lf 981901273039798326) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979607107) (lf 6789122469836043321352) (lf 58829979607107) (lf 58829979607107)) (lf 7986798647) (lf 136354072313867))) (node (node (node (lf 1663115) (lf 139652607197208) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 139654621364296) (lf 3288719403) (lf 3288719403)) (node (lf 2023639) (lf 7453250299084138692628) (lf 2023639) (lf 2023639)) (lf 3178789)) (node (node (lf 46731190542357) (lf 8633886968994110799916) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 1130504670667014152) (lf 65424767508503) (lf 65424767508503)) (node (lf 15369789603) (lf 7010555471708161441828) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 1279039888305586188) (lf 7896125296833490157620) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 1130514568553513002) (lf 1613893) (lf 1613893)) (lf 16040943791) (lf 900818886352863243)) (node (node (lf 10846928735012479320070) (lf 1053968763756265526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 999873890375827464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2056413) (lf 774704900767711256))))) (node (node (node (node (node (lf 286725) (lf 139648445939736) (lf 286725) (lf 286725)) (node (lf 15503515811) (lf 17047683126) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 6051198665889813790732) (lf 44535388872717) (lf 44535388872717)) (lf 1941725)) (node (node (lf 81000833945388945089052676) (lf 136354877718552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1117009269511323724) (lf 4228243499) (lf 4228243499)) (node (lf 135804653068439) (lf 8191183112428646236180) (lf 135804653068439) (lf 135804653068439)) (lf 3260711)) (node (node (lf 117108525670547) (lf 954857684640120876) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 1130534357481406472) (lf 3825655861) (lf 3825655861)) (node (lf 15772442787) (lf 8781478931584518651940) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 86322065875085) (lf 1144026467618357300) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 1130507971886301232) (lf 55531042086981) (lf 55531042086981)) (lf 17114718383) (lf 1026919677798285323))) (node (node (node (lf 1597587) (lf 981883680853491736) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 8634058113476532584506) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 675616915288408076) (lf 7449862223) (lf 7449862223)) (lf 3318163)) (node (node (lf 385055) (lf 1116991674103791644) (lf 385055) (lf 385055)) (node (lf 1369121227842879504) (lf 8634040113371674230868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510733373595) (lf 7010483406417541988374) (lf 121510733373595) (lf 121510733373595)) (lf 3522869)) (node (node (lf 47832447000599) (lf 8412634126500250615852) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 1130514567077117972) (lf 105015911276715) (lf 105015911276715)) (node (lf 16040911075) (lf 7453340386469849055280) (lf 16040911075) (lf 16040911075)) (lf 3309935)) (node (node (lf 6375612447) (lf 8634103146174271488052) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 138002266128458) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 974899) (lf 954865381221548043))) (node (node (node (lf 10000375941) (lf 1053944574500093976) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 1117004871196311624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698586323) (lf 7010555458514021908492) (lf 14698586323) (lf 14698586323)) (lf 3211535)) (node (node (lf 3288473609) (lf 8633995046589074866204) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 1117012568717344854) (lf 12148170915) (lf 12148170915)) (node (lf 14832804045) (lf 882787997316579350) (lf 14832804045) (lf 14832804045)) (lf 3178821)) (node (node (lf 31338296188937) (lf 8486529189186280128556) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 1130525562596212762) (lf 1564735) (lf 1564735)) (node (lf 1630361895557480490) (lf 909834882237677636) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235328024)) (node (node (lf 11476967587) (lf 981894675969933366) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 666607517010395144) (lf 1646665) (lf 1646665)) (lf 2056371) (lf 136353133191244))) (node (node (node (lf 9731907717) (lf 139651667558424) (lf 9731907717) (lf 9731907717)) (node (lf 97318390243469) (lf 8486484168583169130568) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832803989) (lf 7010483405318030360596) (lf 14832803989) (lf 14832803989)) (lf 3195163)) (node (node (lf 10403094675) (lf 1144039660147474460) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 1117021365750022244) (lf 103916265447573) (lf 103916265447573)) (node (lf 1827037) (lf 7231979448788838760480) (lf 1827037) (lf 1827037)) (lf 3473749)) (node (node (lf 8043618171440365453450) (lf 1144016572013559860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1597507) (lf 1130496976098770982) (lf 1597507) (lf 1597507)) (lf 15906676941) (lf 1035913683047514123)) (node (node (lf 12148121765) (lf 1053959967663112246) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 828737103596027912) (lf 120410416455883) (lf 120410416455883)) (lf 17114783975) (lf 136354743804004)))) (node (node (node (node (lf 286739) (lf 954857684640038936) (lf 286739) (lf 286739)) (node (lf 12416508069) (lf 8043681238323460374586) (lf 12416508069) (lf 12416508069)) (node (lf 130305886822541) (lf 6789068428839538032652) (lf 130305886822541) (lf 130305886822541)) (lf 140204310388959)) (node (node (lf 112710479126669) (lf 17047683096) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 8486484170782192386124) (lf 7449600047) (lf 7449600047)) (node (lf 2040023) (lf 7453367392674450538516) (lf 2040023) (lf 2040023)) (lf 3260715)) (node (node (lf 117110136348821) (lf 136350985011244) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 1103475376589717516) (lf 16711622837) (lf 16711622837)) (node (lf 1603338648727339076) (lf 7453313359374526644262) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506533)) (node (node (lf 103914654638221) (lf 8634031088580233429044) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571876035) (lf 1130507972423172152) (lf 125907571876035) (lf 125907571876035)) (lf 140203773485263) (lf 136351522578484))) (node (node (node (lf 872488965) (lf 136351521865752) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 1144039662160740410) (lf 32438747504683) (lf 32438747504683)) (node (lf 1827023) (lf 7010483400919983849484) (lf 1827023) (lf 1827023)) (lf 3178761)) (node (node (lf 1187979) (lf 954848888547098652) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 8634058127770183745620) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 7453250300183650320406) (lf 120410684874907) (lf 120410684874907)) (lf 3522871)) (node (node (lf 1237138) (lf 7896161321232462676012) (lf 1237138) (lf 1237138)) (node (lf 9224227824150620029098) (lf 1130494776001740822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135805726941351) (lf 855785089639366712) (lf 135805726941351) (lf 135805726941351)) (lf 3391859)) (node (node (lf 4228112407) (lf 1117019163505508404) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 1130534363252768862) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1666396739890462770) (lf 1053944576715079738))) (node (node (node (lf 13221666949) (lf 954873077803057176) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 8412670170690432434248) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 828739302619283468) (lf 14430134467) (lf 14430134467)) (lf 3326223)) (node (node (lf 5436219409) (lf 8412670146501176623132) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 1117019165787209814) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12913148743045081579550) (lf 7453250302382673575962) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375437)) (node (node (lf 50031738724379) (lf 1117021361991925804) (lf 50031738724379) (lf 50031738724379)) (node (lf 17047216314) (lf 1130496975696117792) (lf 17047216314) (lf 17047216314)) (node (lf 9224444023324234498250) (lf 111057654382666) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 116553869885451)) (node (node (lf 12013854883) (lf 139651399090230) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 7231799291609604079624) (lf 57729796874249) (lf 57729796874249)) (lf 9224480056518695862450) (lf 136353669611531))) (node (node (node (lf 106507) (lf 1053958868151468056) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 8486529204579442917448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761367) (lf 6272631656766815633428) (lf 1761367) (lf 1761367)) (lf 3326235)) (node (node (lf 12013723795) (lf 1144042958682406940) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 139654621610086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1859683) (lf 882793493264105504) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 18143888236557) (lf 8043681235024925491252) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 137999850012710) (lf 14161584323) (lf 14161584323)) (lf 1648378493627318318) (lf 810742494416699403)) (node (node (lf 15369412773) (lf 1035947767908483126) (lf 15369412773) (lf 15369412773)) (node (lf 129207314784459) (lf 8191210127429340741640) (lf 129207314784459) (lf 129207314784459)) (lf 16712130745) (lf 136354878021734)))) (node (node (node (node (lf 1138821) (lf 1035922479140667416) (lf 1138821) (lf 1138821)) (node (lf 12416508041) (lf 1117002671233499194) (lf 12416508041) (lf 12416508041)) (node (lf 1062970472097464460) (lf 666609716033650700) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1148555360443678942)) (node (node (lf 7526974222789667537028) (lf 8633850931400998748188) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 1117018065604477004) (lf 16040468655) (lf 16040468655)) (node (lf 2040009) (lf 909808495569223700) (lf 2040009) (lf 2040009)) (lf 3522861)) (node (node (lf 954862087519248530) (lf 7527172396562072010796) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 32439015923739) (lf 137998105182220) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260036) (lf 7453277332776530870314) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342697)) (node (node (lf 8117288054694580748428) (lf 8634040095779488186420) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112713432342661) (lf 1130514569895690302) (lf 112713432342661) (lf 112713432342661)) (lf 16040960177) (lf 112159514787894))) (node (node (node (lf 4630618117) (lf 119852807667736) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 1144042960695672890) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396576851988690042896) (lf 6789140486433576091660) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293449)) (node (node (lf 1695883) (lf 139648446152732) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1117018066141347924) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 828744800177422358) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473723)) (node (node (lf 13745439023113) (lf 1144030865128063020) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 1130514567211335702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273498697) (lf 882806687403638840) (lf 57731273498697) (lf 57731273498697)) (lf 3539315)) (node (node (lf 2214830105) (lf 900822184887795766) (lf 2214830105) (lf 2214830105)) (node (lf 15503843523) (lf 7453115184498247565320) (lf 15503843523) (lf 15503843523)) (lf 2007251) (lf 918844284475113544))) (node (node (node (lf 188423) (lf 1035937872303685656) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 1144030867007111240) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043744303020015894674) (lf 855760901994168332) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211543)) (node (node (lf 10805715081) (lf 1144030864054321180) (lf 10805715081) (lf 10805715081)) (node (lf 1387139475112869908) (lf 1117018066544001114) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14967070927) (lf 8191210137324945391642) (lf 14967070927) (lf 14967070927)) (lf 3539277)) (node (node (lf 85232590957989897410068490) (lf 954862082686631988) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228325409) (lf 1130496975964553252) (lf 4228325409) (lf 4228325409)) (lf 9224444022773874507946) (lf 16644136984)) (node (node (lf 8338730055520019054755) (lf 136353132675126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 7231817306008113594376) (lf 1663051) (lf 1663051)) (lf 2007221) (lf 136353803845643))) (node (node (node (lf 1155211) (lf 1026940568519524376) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 8634112164368642523208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761491) (lf 738671708118220820) (lf 1761491) (lf 1761491)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 7527082324569524437036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 1130491476527284232) (lf 34638441930791) (lf 34638441930791)) (node (lf 15504023779) (lf 6789167521225479897124) (lf 15504023779) (lf 15504023779)) (lf 3391835)) (node (node (lf 1279039888305635348) (lf 1117002670830846004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1859779) (lf 1130504672948715562) (lf 1859779) (lf 1859779)) (lf 16040943847) (lf 136350984929291)) (node (node (lf 125906229436549) (lf 1053967664244621366) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634004080183119200394) (lf 8191237149027105013768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056411) (lf 17047683079)))) (node (node (node (node (lf 1204363) (lf 900818886352863256) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 1117009268303364154) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 5682272791614206427148) (lf 6376005711) (lf 6376005711)) (lf 3187075)) (node (node (lf 139275) (lf 7822230220953321111580) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 1117021364139409484) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275530) (lf 6272586621870053474326) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391797)) (node (node (lf 1237015) (lf 8412616112101741101100) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 1130491477332590612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1099008066820014244) (lf 7453340383171314171946) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3506539)) (node (node (lf 8117414157133615890572) (lf 8486484157588052852788) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111747289221) (lf 1130534361105285182) (lf 117111747289221) (lf 117111747289221)) (lf 1949872) (lf 125351036895243))) (node (node (node (lf 9463472261) (lf 17046093848) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 8043699260418551283784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 7010528436916257636364) (lf 5839167571) (lf 5839167571)) (lf 3244301)) (node (node (lf 1140957193) (lf 7822320292945868685340) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1117021364676280404) (lf 3557187603) (lf 3557187603)) (node (lf 14832853149) (lf 8191210135125922136086) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 31337759301641) (lf 8486484153190006341676) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 1130496975293464602) (lf 12685058221) (lf 12685058221)) (node (lf 61030076604459) (lf 882809985938522174) (lf 61030076604459) (lf 61030076604459)) (lf 3219847)) (node (node (lf 1335331) (lf 139650459451446) (lf 1335331) (lf 1335331)) (node (lf 126457663258818) (lf 6789068426640514777096) (lf 126457663258818) (lf 126457663258818)) (lf 2023635) (lf 981896878281670732))) (node (node (node (lf 9739988966106397196292) (lf 954875276826345496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 8634040106774604464200) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 675621313334919188) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3408153)) (node (node (lf 1204243) (lf 1117012564825030684) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1144042962843156570) (lf 101716973740181) (lf 101716973740181)) (node (lf 17114587343) (lf 6789140497428692369440) (lf 17114587343) (lf 17114587343)) (lf 3342673)) (node (node (lf 120409073868947) (lf 139650056765492) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825606689) (lf 1130514568150859812) (lf 3825606689) (lf 3825606689)) (lf 15906726061) (lf 85765531074571)) (node (node (lf 10773348923200854310916) (lf 1053958868151468086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 7010483398720960593928) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986667575) (lf 136354072715354))) (node (node (node (lf 1155085) (lf 1053967664244621336) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 7896161338824648720460) (lf 3288719399) (lf 3288719399)) (node (lf 1761431) (lf 792714903646765076) (lf 1761431) (lf 1761431)) (lf 3195173)) (node (node (lf 46732801155093) (lf 1116991675177533484) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 1130507969201946632) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772475619) (lf 7010591500505180471332) (lf 15772475619) (lf 15772475619)) (lf 3539291)) (node (node (lf 88521223397525) (lf 8043699249423435006004) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 138000118448170) (lf 46734143692867) (lf 46734143692867)) (lf 17114718439) (lf 918833285130780683)) (node (node (lf 10847144907794593103878) (lf 136354877718582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 999873891047030792) (lf 1679437) (lf 1679437)) (lf 2056381) (lf 900805692213133336))))) (node (node (node (node (node (lf 548869) (lf 94561624227864) (lf 548869) (lf 548869)) (node (lf 15503581351) (lf 7527172404258653405242) (lf 15503581351) (lf 15503581351)) (node (lf 1495237412451287052) (lf 6124985642184786214924) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1941693)) (node (node (lf 81000834017446539126980612) (lf 139653412601880) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1144030867275546700) (lf 7449468971) (lf 7449468971)) (node (lf 1761493) (lf 828743702276407316) (lf 1761493) (lf 1761493)) (lf 3309863)) (node (node (lf 117110136283283) (lf 981879282806997036) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 1103463281961631756) (lf 31339772813337) (lf 31339772813337)) (node (lf 8634112179769926238370) (lf 7231979450987862016036) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375461)) (node (node (lf 103914386186389) (lf 7896161325630509187124) (lf 103914386186389) (lf 103914386186389)) (node (lf 97926681079912863791333380) (lf 1130514568956166192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140203773485287) (lf 1053941275965161483))) (node (node (node (lf 1597603) (lf 1026919677798285336) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 1117012566838296634) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695947) (lf 6272586616372495335436) (lf 1695947) (lf 1695947)) (lf 3416479)) (node (node (lf 647199) (lf 1144013271868014620) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 1117010369559838804) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066955) (lf 7453205264187376533526) (lf 122610245066955) (lf 122610245066955)) (lf 3359031)) (node (node (lf 84022336846697872777953286) (lf 8486421102795223040044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911276699) (lf 137998642053140) (lf 105015911276699) (lf 105015911276699)) (node (lf 131407143526567) (lf 8191210149419573297200) (lf 131407143526567) (lf 131407143526567)) (lf 3342703)) (node (node (lf 2080595991) (lf 1117018063993864244) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 1130534361910591562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 811091) (lf 981886979388424203))) (node (node (node (lf 11074117765) (lf 136351924568088) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 1144026468960534600) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 7453277316283856453644) (lf 14295916739) (lf 14295916739)) (lf 3244303)) (node (node (lf 5435957257) (lf 1117004868243521564) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 1144034166481567830) (lf 12148170899) (lf 12148170899)) (node (lf 14832803997) (lf 909809593470238742) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 10330428900450345598996) (lf 1117018063456993324) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4228341815) (lf 1130534358689366042) (lf 4228341815) (lf 4228341815)) (node (lf 131407411962059) (lf 909834883848290372) (lf 131407411962059) (lf 131407411962059)) (lf 94560952975371)) (node (node (lf 12013838499) (lf 1026930672914726966) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 5903633718300100444168) (lf 57729796874309) (lf 57729796874309)) (lf 1859795) (lf 963886874261880843))) (node (node (node (lf 13490004101) (lf 981901273039798296) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577765) (lf 8634058121173113978952) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295802005) (lf 7231844334202947633172) (lf 14295802005) (lf 14295802005)) (lf 3244315)) (node (node (lf 12013707411) (lf 8634112140179386712092) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1144042963514245220) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826977) (lf 855771895499833376) (lf 1826977) (lf 1826977)) (lf 3490133)) (node (node (lf 981886983751221386) (lf 7527172400960118521908) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11880144581317376901187) (lf 1130504672680280102) (lf 11880144581317376901187) (lf 11880144581317376901187)) (lf 15906676909) (lf 136349911056395)) (node (node (lf 11611185285) (lf 136353803845686) (lf 11611185285) (lf 11611185285)) (node (lf 129206509478091) (lf 7231979435594699227144) (lf 129206509478091) (lf 129206509478091)) (lf 17114783959) (lf 139653278367755)))) (node (node (node (node (lf 548883) (lf 963864884028997656) (lf 548883) (lf 548883)) (node (lf 11208532105) (lf 8412616119798322495546) (lf 11208532105) (lf 11208532105)) (node (lf 1062970472097464516) (lf 7010429357724455305228) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 140204310388927)) (node (node (lf 112711552868493) (lf 7379472334386467536924) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 1117012568046256204) (lf 11879702699) (lf 11879702699)) (node (lf 16711868617) (lf 882786896194338836) (lf 16711868617) (lf 16711868617)) (lf 3309867)) (node (node (lf 117110136283269) (lf 139649519894572) (lf 117110136283269) (lf 117110136283269)) (node (lf 16644513972) (lf 1130496974353940492) (lf 16644513972) (lf 16644513972)) (node (lf 1603338648727339044) (lf 7231979452087373643814) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539301)) (node (node (lf 121506840682637) (lf 1117009267900710964) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 1130514569493037112) (lf 117111747289283) (lf 117111747289283)) (lf 140203773452495) (lf 139650056749067))) (node (node (node (lf 1409359877) (lf 139650056749080) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 1117019163908161594) (lf 58827831877675) (lf 58827831877675)) (node (lf 1958095) (lf 7231844329804901122060) (lf 1958095) (lf 1958095)) (lf 3211529)) (node (node (lf 1433745) (lf 981870486713974812) (lf 1433745) (lf 1433745)) (node (lf 1450157) (lf 1117012568583127124) (lf 1450157) (lf 1450157)) (node (lf 9224371956933029675210) (lf 7010591492808599076886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359035)) (node (node (lf 14362534034) (lf 8043735273822407524396) (lf 14362534034) (lf 14362534034)) (node (lf 9224227824150620029082) (lf 1130496975025029142) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 8191210153817619808312) (lf 16040911015) (lf 16040911015)) (lf 3424627)) (node (node (lf 6375596055) (lf 1117021362528796724) (lf 6375596055) (lf 6375596055)) (node (lf 15503794371) (lf 5460866824533992112136) (lf 15503794371) (lf 15503794371)) (lf 2023669) (lf 136351924568075))) (node (node (node (lf 13221798021) (lf 963880277192015896) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8486457146985404858440) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 7231979437793722482700) (lf 14430134419) (lf 14430134419)) (lf 3178773)) (node (node (lf 9731940489) (lf 8486457122796149047324) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1117021364810498134) (lf 1482805) (lf 1482805)) (node (lf 1576312102422429726) (lf 7010555466210603302938) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3440973)) (node (node (lf 85231410240267290920763402) (lf 1144042959756148780) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139650796044462) (lf 1130507970812559392) (lf 139650796044462) (lf 139650796044462)) (node (lf 9224444023324234498218) (lf 122052770775120) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 125351036649483)) (node (node (lf 15235080355) (lf 954875276826345526) (lf 15235080355) (lf 15235080355)) (node (lf 1646789) (lf 675614716265152520) (lf 1646789) (lf 1646789)) (lf 2040053) (lf 136353670062164))) (node (node (node (lf 221195) (lf 136353669611544) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 8634103157169387765832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1540295950055694418) (lf 6493992585651732906004) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3375389)) (node (node (lf 14161207443) (lf 139654621003804) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 139654621642858) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6913040483) (lf 8191264183819008819232) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 15944730714125) (lf 8412616116499787612212) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1130525563401519142) (lf 15235326147) (lf 15235326147)) (lf 13503516619794991923246) (lf 94561624227851)) (node (node (lf 15369281669) (lf 1053962166686400566) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 855758702970912776) (lf 129207314800843) (lf 129207314800843)) (lf 136905708437688) (lf 139653412601867)))) (node (node (node (node (lf 1204357) (lf 1053936877918584856) (lf 1204357) (lf 1204357)) (node (lf 12416589989) (lf 1144024268997722170) (lf 12416589989) (lf 12416589989)) (node (lf 1062970472097415308) (lf 8191020978444014092300) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1148555360443678910)) (node (node (lf 7527046280383705464964) (lf 1116987276057215004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1144039663368699980) (lf 11745452199) (lf 11745452199)) (node (lf 136353804878024) (lf 999880487445594132) (lf 136353804878024) (lf 136353804878024)) (lf 3178801)) (node (node (lf 954862087049461892) (lf 7822320301741961707564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 1130525561656688652) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820260004) (lf 7453313361573549899818) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359083)) (node (node (lf 8117414157133615939732) (lf 1117010367412355124) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111478853765) (lf 138001460625470) (lf 117111478853765) (lf 117111478853765)) (lf 1949932) (lf 116553870131211))) (node (node (node (lf 2483200005) (lf 125351036895256) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431523) (lf 139654621249594) (lf 102815948431523) (lf 102815948431523)) (node (lf 1513254010252525584) (lf 7010501415318493364236) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3326217)) (node (node (lf 1695919) (lf 7822257242551085383708) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1144039663905570900) (lf 3691421747) (lf 3691421747)) (node (lf 1810651) (lf 7231979443291280621590) (lf 1810651) (lf 1810651)) (lf 3506491)) (node (node (lf 31337759301653) (lf 8043744281021662281772) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107381) (lf 1130525562327777302) (lf 12685107381) (lf 12685107381)) (node (lf 1621353597059760200) (lf 909828285167910968) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3252619)) (node (node (lf 10625473221738958618640) (lf 981886979388424246) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15503909059) (lf 630578719991365640) (lf 15503909059) (lf 15503909059)) (lf 2007219) (lf 1026930675532202056))) (node (node (node (lf 319495) (lf 1053952271081603096) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 8043744296414825070664) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 186922681647172) (lf 5903633724897170210836) (lf 186922681647172) (lf 186922681647172)) (lf 3227927)) (node (node (lf 11879456905) (lf 8043744272225569259548) (lf 11879456905) (lf 11879456905)) (node (lf 11363446580124630417428) (lf 8634112174264247173210) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 17114587355) (lf 882790194729222170) (lf 17114587355) (lf 17114587355)) (lf 3178833)) (node (node (lf 102814874558611) (lf 981883680853508148) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228259873) (lf 1103483074781839396) (lf 4228259873) (lf 4228259873)) (lf 1941739) (lf 17045848071)) (node (node (lf 1351717) (lf 139651667558454) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 693629114774667272) (lf 58829979623499) (lf 58829979623499)) (lf 2023543) (lf 136353804279894))) (node (node (node (lf 1269899) (lf 1053962166686400536) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 1117019164847685704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827031) (lf 747678907372978196) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 1220629) (lf 7822230229749414133804) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 1130494775062216712) (lf 34638441930775) (lf 34638441930775)) (node (lf 15772459235) (lf 7010528450110397169700) (lf 15772459235) (lf 15772459235)) (lf 3440987)) (node (node (lf 1279039888305635340) (lf 1144024268595068980) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161633475) (lf 1130507971483648042) (lf 14161633475) (lf 14161633475)) (lf 17114718443) (lf 136350985707564)) (node (node (lf 8412526040113556504708) (lf 136354743484470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058124478226456714) (lf 909801896888844296) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2056379) (lf 17047683083)))) (node (node (node (node (lf 1335435) (lf 918833285130780696) (lf 1335435) (lf 1335435)) (node (lf 828759099600830600) (lf 1144030866067587130) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 7010438364923710062604) (lf 7449747535) (lf 7449747535)) (lf 3227907)) (node (node (lf 253969) (lf 8043591149838238384156) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 1144042961903632460) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275482) (lf 7010456384819777716246) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424565)) (node (node (lf 47830433718291) (lf 1117002670293975084) (lf 47830433718291) (lf 47830433718291)) (node (lf 105016045559987) (lf 1103472078591655956) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892455) (lf 855777394668585002) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 2214846491) (lf 8634058110177997701172) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1130534361507938372) (lf 125907840311429) (lf 125907840311429)) (lf 1933488) (lf 128652189450294))) (node (node (node (lf 10000343173) (lf 954865381221548056) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 8412634141893413404744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 7231889365801174908940) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 3288473613) (lf 7896107269240841109532) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1144042962440503380) (lf 3959873587) (lf 3959873587)) (node (lf 1810645) (lf 855766399552307222) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 18143619751945) (lf 8634058105779951190060) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058205) (lf 1130507970409906202) (lf 12685058205) (lf 12685058205)) (node (lf 1630363545429098570) (lf 882809987549134910) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3416479)) (node (node (lf 2617548835) (lf 918844280247222326) (lf 2617548835) (lf 2617548835)) (node (lf 126458200129730) (lf 7010429355525432049672) (lf 126458200129730) (lf 126458200129730)) (lf 2023603) (lf 1026932871938015243))) (node (node (node (lf 79791760533807327459983364) (lf 1026932871938015256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 1117010368754532424) (lf 103915460059301) (lf 103915460059301)) (node (lf 186922681532436) (lf 7010456383720266088468) (lf 186922681532436) (lf 186922681532436)) (lf 3490073)) (node (node (lf 1543675923) (lf 1144034162589253660) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 139654621511770) (lf 103915996995749) (lf 103915996995749)) (node (lf 140202699612375) (lf 7453250305681208459296) (lf 140202699612375) (lf 140202699612375)) (lf 3375445)) (node (node (lf 837755303000948874) (lf 7379535397975390371892) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 466977) (lf 137999715794980) (lf 466977) (lf 466977)) (lf 1941733) (lf 954848888546885643)) (node (node (lf 12148056227) (lf 136353669611574) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385855918090) (lf 6789140484234552836104) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 17114800375) (lf 139652607598682))) (node (node (node (lf 24740152582149) (lf 136354743484440) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228259887) (lf 8043735291414593568844) (lf 4228259887) (lf 4228259887)) (node (lf 14430134423) (lf 7010591491709087449108) (lf 14430134423) (lf 14430134423)) (lf 3162407)) (node (node (lf 46732801187861) (lf 1144013272941756460) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1130514566271811592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15504007363) (lf 7231952429390097743908) (lf 15504007363) (lf 15504007363)) (lf 3277151)) (node (node (lf 88521223397517) (lf 8412634130898297126964) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1130525563669954602) (lf 46734412161093) (lf 46734412161093)) (lf 16040911055) (lf 954862082686615563)) (node (node (lf 10847144912193109417990) (lf 139653412601910) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 5534689831825006821388) (lf 44535388921925) (lf 44535388921925)) (lf 2007277) (lf 981870486713761816))))))
set_option maxRecDepth 524288 in
private def p24712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x363c5d1473f8c5a1cfa512c53d1449375e6eb81fc9c8714f456e4e41883602aa39fc3bd078a0182396c73f0e5a16b271cc5f50be217dc71c8347145138fe0298e3e80c7014c0314e3f8062017271ec139018609f46f14b63970638545b14e3b8bf613aa703c52f0b25378e0298e070e021a1c0fd800d000a378a703c0530c6a196c7034dff9bfe07fa71cc5f50be227ca347c7010d1d38de14a85929c2b071470a4e3588f204ba717c0e30259097603a85f30bee09741204d6f887235bc3214e2b852a165a70bc0790d5d38562f985f700f20964121463d8c6218f26f4c313046135c60388230970b17f42fc85f30bee09dc13a86f5851e0912357c5f30bee1aba358c73f0d61190634787010c811b8603a80d304ca3852357c1cb052e0912328c73f0de9193e32580aa8bdf2cfc34b8b3285f71cfc37042c185720b52116c2b90631083e7138101820217c42f982af129d04060808d7082c70ae416941018582193c0b186b30e721aac35787410d36091c15f8e370d2e37a459982ff16ee08b40808b690bde2e3417d820e8bdf08341088b5904922e12080cde9048e0bfc5bb80710d2e2ccc17c8b8d020209241268b851622087457e80d30d2e2ccc03b85f50be617dc0b38df7004a2d3c0d08dfb083202e41fd8295172a108c5ce42ff80ee17cc2fb8e3482032e3403b82470be617dc5ac82d30436085c57e8b8502022c441258b77038a090a080c0c51c5e1a5c5998e2d1646037c09a8e171c560402107c6971bd22ccc02a8077048e17cc2fb8b6905fe17bc5ac820f0386082c57e8243170a38bc09e8b77018a092c02e8b110c5e38b439e8b230ca2037c18281008bdf371c2e285fd0b620c0c0eb82eb1bd216e42f980e516460b442f789ae9c6f193c2f885f7069a2cfa71ac2431c67008c6e341638c9e058a718c28f1c1f0a6c2cd4653842e167a327c347058317c42f98a0282c70c6418d82c1057e0ae411681631bd2193a219c0cb0865193e1238b3f15fa1a5c599867f1622033c7078e2d02fe2c8c5a781330d2e2ccc0678e0f02fe2d3c0d08e2d1646015409386530cb21cec391864f0d0a04046e9803716d2083c5ac467f849a092c5ac82191709058e2fa85f71bd22cfc03b8697166619fc5a781671bee03945888b23017a04d40b1467f8d2e2ccc061813902c738bc029805d0c5a18bc39d873d0cfe19446e98b6902022c44126824b16b2082c5c2410180ee17d42fb8e2d164604040b481629c5b01dc2fa85f71c5938be03b85f50bee00b40178b11164638b6072818502c937be15082931bdd062606881889c57194439e862e9c532cf429e8b4096072c0c5794e278bf2167a712cdc31bdd388e0678e0e8d171cec3454e218bea17cc6c78b7a9c3f1cdc34146318e6e18c270bc0571c2d387602a80ab1c0204aa70dc7410d5d386601f8d889c2f00bc02e463b8e7a18ea6eec5ad1bba1c1a70ac047012537fe6ff86829c27015c7044dd1885a3742708c0ab010a190c39d86389c1f01d401e80929c1b00f401f819a9c17191c0554e09838207f26e8c5f50be2120c271469780ee374230ec0ab0c86187434b82a49c0f017400181269c0b380405546998d3202aa701c7370cad380632b8dff8e6e191a34cc6491b0e049a312c6250d31373603780711679062603a81891b9937f639d86529bf7015401880c30272373e02e80ab1b9e18b2334c7230cd1377e6ef867e9bf3069c0934df782fe37b26fac73b0cfd37ce6f78df18bee17c4149834e9bdf17e42cc4ded8bee17d46f5c07702c537a62fb85f10699379e2f8834e9bcb196439186849bc7049c02e8de18ca6377e39d862c9bbb1d043954dd580f237526bfc07b1afd376e32d81c103f6376631286869baf1a1c05586250c9537462fb85f51ba1375614c82409ba707040fd4dd181d6059a6e7c73b0c85373602280929b97363c5d34dc9815e0d3a6e3c5f70bea371603b81669b8717dc2f882a1069d1ab62be86168c5718ac3564dbb9b761aba6e0c1cd039e17326dfc14d02e91a7639f869c9b7b176423746a78e821a9a6ddc7410d3536e621f84589b6f0494180472f8e5e16b26dac6710dc71ce437146f38de61d043374db38be2177c30b4db181e603c42e64627824a127c37a86270dda11c26d7c5df0cbf173c2f746298c52197a6d6c6df1b571d043794da988de369e36f86eb8e821baa6d2c5f7065e0cc4164823e9b470b5435186290dce11626d0c6710d3f1ce434f4d9f804600942834d9d899202340dc81989b37074c14d823e9b330a6411e4d97852e08fa6cac43d08ad364e00b8025074936461978d8b00f2071414c823e84bf071412f823c9adb0dc46b64d8f80f6109c1b883fa9b1b0a9433f873b0d2d0cce2fb83390665362e2fb83329b1303540344d878e4619626c2c33705860baa6c1c0b50051071e0e381c90b99360621383ba9aff10a41fd4d7d81aa06ea6bdc5970b3e0a546bcc431017135de2608414886f106c21b4d7581aa0f4c0344d738982105a6b8c5f10be617dc51a4d6f8e761b5a6b6c07b084e0fca581caff09362c0a6b5c5d503da14722e1c5690b8616d46b4c4c90682182a6b3c4c90c15359614d82409ac7072c11e4d6187ae150a6afc4c10c1535761eb84a09ab714bc6a94d5981e605826abc447089200a26aac2bf068e0c5a6a9c1cb052e08226a8c4410939) (q (ReplayFast.packedGroup 6 0x385c59e80771bda059c072842f1cb61cfe06980d903391b263648295001e17c42f9842f0b26147c58b8e2116fa2d945c0807308360a241e68b6309a22dba364c0bd018e3962268c1ad03622cdc34b8b44801f003c7128df1001f2e0c00780c5017a031c268467b855602e2268c5f50be217dc5c48b9709a23962322c31305fa26da007ce270c8a003c2fb82911bcd1916322800f0cf6381c3648b6317311b2670b8b8316c617d42f985f716fe2eb46c78313144a2e8a357c4010f7919ee00782910c8a17c45c185f50c9203643ef80b88c93132c71d4645885e393a31cc1a903562e621fbc1b309d5003e6f8800e83b737fc05540118506374a007c00f172e003c2fa85f10022106471485f50be6363c5d48421174100465b181a900de003c00881db170617d42f885f7175613442f985f51b1e06a40378ba907ee3884147873e87ef2e0c2fa85f10fbe0fdc05c828f16f90fde0a585fd0bf6034c06c8e5916a606640b688de83b70a5458b8b6d16fa0a240e08e48802306a40078b8300de014c2fa85f10be617dc05a80b7085e391c05586430e7618e4316867b14520c4c5be8e591c2a0914120802d16be006401181bd048e38fc0ed8083059e03e40b48111164d003e00785f50be2004471443e180f20a3c05c408780f60fda008c42d001f2e0c03780530bea17cc0078153010e2e645b481ab1b1e2e543248e47173a02ac32186450e761cf431686c907c20d940088b87078a29aa324c5f10be60a542c98b170a3e2e6c5bb83cd05062dba0a9c5f50be6107420d8e44810f06a40078b8300de014c0438e470156192439186ff02a61aba332c0d90171054e2f985f51b1e01bc0d4805301562e0c2f885f70cca2d8426886490e461bfc322873d0d9206a45c1806f02a52d861e2806f0352014c1b2801114d7395c1de46658c8a1cf433286430e7618b40d48b8300de014c7338a6b06260554001806094d717d4322873d0d922e0c03785f114d62c6471083dd079e0ffc5bc4b19851e2c5a043c1a900de014c2fa85f10be60a542c98d8f0a3e2c5c0438b6103522e0c03780530bea17dc14480ab0c8a1cf43648b6f079a2e945c083dd08020c4c58c87a901a602e25b7c0530156190c39d862d00c200146eb4087835201bc029808716c32dc41e68b651ade0a140554b178be617dc03c824104bb0ac405c4087802206a403780530512375a007cb8300de014c2fa85f10be602d405b8419001e2e640d58d8f085e2e547238b9d0156190c322873b0e7a18e436483e1000e021c7218b76810f17cc2fb825d04822c441238401010d0f861f083dd16ee100412e8b10801f10645c1806f00a617d42f885f30bee06a42178e4701561914324873d0e461b2437f8d8f001e054c268c3131451054e2678ba316fe0f7412e8401162d003e0298b83085e106403781a91c8e02ac322873d0cca192439186ff16c2054c1e286470e6e1a0c1b2800f0022055418984d108da0efc28f81fc89a306a420c80b7016a17cc2fb8df309a22cdc5bf824508fa39925b0c1a908321abe2678b6e82a717cc2fa8d8f0c921c8c37f86450e7a1b240d484191706399c0a984cf0352106405b80b5170601bc5b041538c8a1cf436486650352106405880b5170601bc6e586af07ba0c4c1fe83ff0802054c5cf8b1b02d2012404a4b6196c22e8c1f08b7e9ccf190c39d862d170d3996011812e9c0302ac70081289cc717d42f983fb80f60fea730c2fd0a7a26e272dc2910171396658a825d16f937ce0d4806f1be5392602985f10be639625c3c053000e01825c1cb8716c717d42f8842d1c511abe32387370d062e0c03c86af16e60d1472380530be617dc5b1828f037e09140fd802305fa04b459c4e07853e381a6f1c2fd1bc538a623b84e29be7038417e8e1c84bb0a3c12e4b9d9be62e72704c02d010d2e2e055864b16bb1c0439285728e7f014c2f985f700f21abc1228b6b004e06f40e2828b16ba02ac01886431bae1cec28f873e970f393c2fa85f31b1e2e1c704829505422e2c1ac8b989c132e1c5d485f10bee10bc7048b7f1c5206a47334e298be217cc2c9851f170e2e8c20d80c700de014c7038b6f05063922704c5f30bf217dc03c824101720ac42cf4b6180a617cc2fb86af048a2dbc0e282891c522d825c3ce090542394c7048295093617d42f98d8f06b22e1a704c5fb0bea17e42f98e5b1c1201ec7304e098be238247324e5b9c12126c2f885f70856398a704c5fb0bea17e42f98e5b050a382403d842b1cc339841fb4e09893606ac03780530be217cc5d080c7083a02ac32387370d0610bc2c9851f1c0e38245b54e5b893606ac0378e5b1cba388272dc5f30bee2dec03c86af048a06f472d4e67869e2e62732c49b0bee398e1a78b949cc30fec1b584170172034c7134e5f8a3e10bc2c94e5d8bee01e42f9829b048a009c2fa842b07f5396e02985f10be62e845b5842f018e10741448e598b26395e28f8dd69c5302ac0188e288c9b19340554a35862617c42f985f71469395659b849b1669372e2fa85f31b95394e2fa85f31732363c24d8b949ca3388424d8b7e9c9f17e42cb4e4d815638a6321873b0c5a01825a3c20f1c522d1a1f0c53d07c1237e2fa85f10936237a51ac53d1469381e2f885f31c0d392e32180aa9c9307046eb4e479c8e0a2c1468b689c8f2dcc1448b9c9c8b) (ReplayFast.packedGroup 6 0x1d0438b46bb8d761c9a365c6bb0e291b2635d87028d8f1aec36e46c38e021c92357c7230dfd19e639186788d5b1cf4363467d8e7a19f22d6c7350b591a5e39985ac8d271cc42d6461f8e5616b21b3c6c306cd004e30f80128023015c008468d81c201546fc46878be21ab2341c0791b3519fe03c8d968cc701e46cc425f80f2097a1f9c07b07e5026e03a809a812f01d404b45178ba2145a177c5d505dd0bc62ea82f087eb01ec1fa43f980f60fe22a7c5f30a9d091603c8244847b01e411e423f80f208fa120c0790481196603c8d62848701e4121461b8be2186a30bc5f10c2d0cbe2fb832e8c2b17c430a46198be21862258c5f50961154e2f98552896717d425944b58bea12d2257c5f5095d025603a8094812701d4049409980ea026228ac5d10a2914762e8851c8a33174428c451b8ba2146a235c5d308d515462f985508aab17cc2aa454d8be61532176c5d505d90bce2ea82f285d7175417543358bee0cd2198c5f706610cb62fb832c8caf01dc6ac416180ee05820afc07702bd059603b816480ff0f5403f443780f210da325c5d51b09191e1b88d808c8b010c6ba400f801e2bfa311c00f15f517be0078afc8b63140c01444338ab6182a1edc25505eb1a84168c7290d2506562ab859e83270654304819284630cf42b4826e841f181c2cf41678aee186a0a9c15319560bdc686415385fa0bd465941018d761b2a061c73b0cc501fe6f880379c4e01fc0a580370202084c01b8e17001e2bfc57c86450a7a2c12055c025075500de03f814b00ee003c2fe85b10bea17142fb80371bee37b40b3817d004610dc0a980ab0bde2bf45b48b1116462ddc10e82190cfe2e341768b59170a0be416840ab80ee17d42fb8167004610dc06e8ded02fa03646fb814b041e1a5c06183db046217ec2fc8415086602ac5c78b35026e2c92168c2d111e1030e10e80c2886f17cc2fb86f48867191c2fd85f9082a02ac5bd8ba7166a2e845898071035a049c20f80c11c090f6e03b83d9852a0d5621780b88463195c3ef40c39c72003c2fd85f915ee2bfc57882fd07ae1054118403780fe1a5c323814b001e00dc2f78afd172a2da45a781a1043a2e3417c80c300e62da40a98b771ba61a1c380864b172e1cfc72040c3855e0bfa055ce3901860f5c11882fd16ca14f45b9403780fe10dc06b821d04320abc17f807f02a600dc5a88355171d00de2e085c503aa38e434b86470296083c03b85fb0bf201cc1ec83db07ae196434181ad0cae08c420a840f1c5a00f434681c11ba61a1c38086230db602ac03483c5071200a406e801308662c7401b8b48886710cc09d8b908d1b2d2c1aa8b668157192c32d80ab024e037c58e80cb164d1a0e5958355166119665a6835516e9195e17b82fd16cd191e02a8057165910de0a5820f0d2e01dc00785f30bee2bdc57f8af515e20a240d182fd086e2c1429e8af9051e38cc122443780e6015c00785f30bee0a545808437083602ac32387370d06195c10081bd0382091457c4657852a17c42f98e5e80ff389c32b807f001e084c57946579c4e01fc007865900fe003c32b868d00fe084c70b800f160a28d457c468d8c8a01fa32cc21315f9195e1098afe8c8b10bc703463980f23592310c2490c39134614d8592846317c44eb41fd80ae07f203fce271c9e01fc2178b1880ff01fc1188b3f035a13446e88b28846306a40d386391ba22cca03fc1531b9a003c3de8645168e1abc03f8afd172a2da45ce8b330a7a237c07080570bea17c42f989ef1ca610b4271846d1bb604aa03fc5f10bee0c4c03f8b6b166a0bf44de407f82a60c4c36480d700fe1e5417e8a35167101fe18985f50be217cc2fb87910f2626dc4dc83d90936030c29e83db01c22dcc5d6842d0382138c2368df30256196432b87230e6e18843468667002608c40a7802b00fe091c0b4809316351e5651a8b728d93003c2f985f715ee2bc47308b048d5f19145a387bd02a6003c2fa85f115f22ddc5b28b2f00ae038417e86af085a138c236812b0cb21c8c342821916aa06fc0fd46af8bea17c472889f28c8b1ef400785fb0bf20a54322820f167e2d045798b3b16522d0c06b82fd085e02e403a87950d9119163de879b085e2d8c14a85fb0bea17e432280d7017201d420a87a3172a394c5cb86af16211e8e2fa85f30bee0c4c3c987a90f5a1e8c72a83d705fa2daa46fc2f9043a2e323efcb2d05ea2cc2322c00f0bea17dc57b8af115fa2c0c322479b852a003c2fd85f50bf217cc57c8b7716f62d9459780d705fa10bc05c80750f3e1e6c3cac41507ae1e523dec47d02611cfe5cb80cb169d10de0078af501962c020a9c153050a0a0c5b44153886e2dda007c00f1bde17dc6f3800e8187030c59c400f9c4e003c72740c38a7a2cba007c00f0bfa17ec2fa85f7052a054c0618e388d9317ec2fa85f900ee01d403d8b0b082a1abc5a046438566396a21bc28916c9030e14a800f0bfa17ec2fa85f70186054e59f80771bda059c072842f02a5030e14a800f0bfa17ec2fa85f7085e030c5a180771bda059c07281538e7e02e2061c42f1c0e17cc2fa80c3085e363c2f882950b26147c364828500e2003c0298b6309a2054c05586430e761b5c21b8b6b174a0f345b744378186003c10783d7086d030e00780c3017a031c5a98b151bee2d0a364c00f0bfa17ec2fa85f70d92))) (q (q (ReplayFast.packedGroup 6 0x1d400e801500ee2cb40c94dd1888a12d2616c4cb0c3130a638086b4960701ec03c8b0282d730a40b58c6502de30b2665c6b10d5130a66148cca98bf15dc2cd4c2998be05c4614416b82d605b46074dcd8092025a2d0c5a10b4e11ba0e8c1d103a617326e5c07104f6193a6cdc07308421c0a6ccc2890362382a6cbc3ff080a31426c8c32902bd361621783c08e7b0a3c12c81c50479010602080688e4f1c9c6c8873d1b09364626d8d8586a20a4c2ce4d8188961dca393c48d061e1c9c0dd833f05420d4439585831ae935e627885109aeb32e405c80771b1535be20083ff1821359637187188e4f16fc16187269ac7034460a4641849619026acc04b022d190604186411ae134ae29782089a231ce42ce4d0d8b7e1c9c161848d061d335629e8570997301e414c80b8995712f40cd40df81be03846004ca180aa380264fc04f00511c9e1a5834d05421c9a5d6c08f04e52eae075812e975311dc5d3c42d07812e5e2138b96974b0ca414c834a97470ca4331426984d22e860698096973f13bc2874b9d887a11625cdc4bf0c151fbe22584b0823703940af41158236005c08a425384a61fba5ccc29906a12e5e1b883bc972b143438487188f57157c2cf43ad8f56101a1d1c3a300360eb25c8c04908120dac1d24b8f8b76145a5c6c6a505a52e261f68b42970f0b0c6c54b85888a11aa5bcc1f105e10db62e385170a2a013c1b683a496e31b7434847e99b760b02199c23906651f8637186b28fb313dc2a647d389760fb425747cb897a1dca3d5c6dd0d991dce0ad84b08ce701bc0398b6b087e1bdc2a1c6e308b10c6e27d84f900510ac622284ae84a7150c129425d85520972129c67309ba0c6c37c870116e20b44035806d00e2166c15187d30c2e0a4c05c82b104a61dca339c6730a870c6c37c87010a85128e19c860a863701bc039831b0876128c25087d88947128c18d85bd0c2a160c228844b07851d961fb861a86370c6c3b284a316f201ac1fb86738fa618521fbc5850b062e0c275431b96f2128c27581b30ce60fdc18d87d30c3119ce251806f00da16bc2e886150fc215dc0bb87e90ce61c045a7431b868a2de425187cb0fb212c42f8806f00da01c43058177064619bc3d58e1b06352e0e0dc80b887ef01bc0368b710e3e19dc1fb81768fd7043417847d38bbe1faa251c06f00e6132c26b84db0fb21f4c22084a297032da42754b7d81fe05e23e5c06f00e62dac25087cb0882121c3e94b7980de01cc25b84bf0fb22dac3e54b778b6615325bace1b0cdd0c7615c831c96e7071411f4b4f80e601c45b64b4b8c220cba0a9cb4f02a62d2c688454380e601c42b585770a852dc603980710abe155c3f087e916db13c42a245438a861fa25b5c43f09412da603a80d101712d9e3038609081d2d9625d84b496c70da41e783ba96c3021c1fd836b1ae52d7e5b081a716bd2d865b08c9f035e33525b0c1ad035206c46504b5f835606a465e44a9837212a25acc033018a0f2c0304b5589fa15325a9c4c303392d4601e8094969f054c65c4b4d81d604b25a5c2fd05f234aa5a4c44b095d12a62548656968f0bdc0934b4581e20b0c0af4b43889612dc26984ae967f03940be815e95e315645784b3d82be37ac07984ae8b6314142d84b3b8a4a14ac2e64b398c0e165a59bc37506e6173259ac33f05d52cce260840e9663377c0fe4b2f86de0e92596c117098e0662595c70b0dee1272594c4dd16492c9e26d8b258b061852591c3d100d12c7621683c28c7b179c26d8618805b00b41e4840500be18f40424b1b8c6e2c663638438962f156c2a94b158b1a1852588c5570c152c2e149834a960b155c581c5770aa12c06277851095ff02f4016805c95fb044c08d80e705d52bee2bc80b895f3007409641b7836e017257bc0e3025d1a3617c868c95eb09f4290856e95e70a846bc4af189ee154a535c5570aa528d621683ba94530ae418b41b7836e18ca512c585017126de23b83ba91e30da41d248df804e0e9a3efc565081d1eb62e7860a8f5309f42908d8d03f91e8e6aa86798d7216b20dbc679036d1c16382834a88f311e4098479b8aa613dc28281f68f2b0da41e1479388da147c1e147918e7e058a3a0c63100c11cfe30f869a8e0b0a8430a45398e0a14e239ec5e70c2909c6150835484db09c4303826c84d7011c068826b0e77063404947398c260a841a84737804603b417681f68e6b0a8405c473386220d2a315c62b0b591cc60c6818f0c150dbe1b7836d0b991cbe02e8de10d191cae1a5834d05421ca62f3872789b61852392c47d07751c8e02b8dd683b7015c0ed4721834237ea38dc0711bd11c5e20e84388e2b17dc6c84713834238f2388c06d1c110186029806080bb014c02e405f80a6017a0a7c06f029d07ee02b81fa82a301bc0a8415580de0552041c06d0105080602b820083ff015c0ff412b80aa04aa094c0550251049e02a812687bb01cc1ee43df80e60f7a042c06d0109059e2f881668e171ce439746ef8e721bba355c7390d551c2639c870880271cdc00947058e6e1c4a381c73b1c951b0639d87208d7f1b0435f46b98d821ae2352c6c10d491a5636086948cef1b0433b46618d82198237dc7050df51b9e38286e68da71c1436946758e0a19d2380c7290e351bfe39487108da31ca436846f58e521c2a30fc7410c3d0d9e3a083668dbb) (ReplayFast.packedGroup 6 0x2d1a5f0c5610b3d00b6060802c8e2f032c38b4b41897a3b0a3c3c4b90f0d1f9e2648e868fb30a7c6954779897a3602388c0bd0e211b4e03785f30bea01cc6c78b408d0715643ec425f8532097a0f8c33d03e119662a48682895b0a5c32c409d8aae0274037806d00e612b461580711882344436985630abe2f8405b823f048207141948c3b085e186c3f381d90ef12f8604e84ad17c201b404e807100e612b46208563070e01bc61580af047e09040e28329056630c2619c23f05360a3c2ce4be180da01c40398c4117c20f842ce4be180da01cc0388c4100d6311a38ec36b08d512b6369871d07fa3b04213809d00e201b430286d30e3a0ff46888563095a2f842af806b07ea009c00d836b017207dc61f8c33055601b40388c430b3a142c2c287e697c3109c3b9c08707ea009c1bb8773048512b65f086d30e3a0ff475e809d0da6158c38e83fd084e12b263dc21d0b3912b6036807100de309c2af8605010e0fd42568027004a0dac0fb8c3f1866310c088850b181211ac4004be18da6158c38e83fd17c202dc7594be18e3a0ff411f80271d7506de30286150c3616f4051c329096102763698d111d7e027430280d109d502762b1871d07fa025c022803d013205a404e8001014601bc03980711d6e33345f08c7b02fe337c09f81b69d6f0ff404b8047007a00641c38eb69d87056c2594ebf8da61c741fe8ebf1d8302c47594ebf8e3a0ff42b180971d7b006c75dc42707e93ae630386051d6b056c68ec4b10b96362a68ac06f00e20c72688c6d31d6a3ae4039807100da31040358d1101a60aac21680b89a2301c4039806d18821c742b183fd1a2a3aec0688d1100e201cc66f8d1506ae347275dc06d00e201cc620806f199a02640bf836119bd3ae675a8563070e3ae4057823f04820714159806f00e601b475d8c2b065230c661880d504453aee06782229d733ae421683e09d7301ac2ce8c518862311e14d80b8986301cc0368c51188e0d5c6184eb7847e0a3c1114eb58da61c741fe84291d670dc41fa47c1885a11dc5b147bf83b209523c3c15b1d511df632f8533085a11dc5b1820d0a311dc624887cc8e3b157c38e85610f7d1c762b0856300da01c43b8855703b21f0412a8b71169d1b4e2ab87870abe1e145a7871d0da601cc03685610efa101c2b1876d00e21c7c34a8eb30a160952759c55f0f0a155c3c38b4f0e321c2427885610efa14341c0877b070a12443bf4eb1865e0cd419c86828e77034439d4eaf89ee156428b447f838211fa756c3851af13aae6c582590e292d460678b509d531114258467f8a0200a21c3c1cb0cfd00ee01d83c70a160e1a03fc4c3068201fa753c1c304113a9611c826e9d4701240494ea189b6392274fc43f08ad3a76255816084bf0c8412f4e9b8976105274cc1b3099613aa389c2fd0e253a5e2af8e409d2b0bec22d4e93845e3552748c6e90d4a0b6a747c0c504fa1c0c650862d00060172746c1c10e45144e6fd85129c270a0c709407f8ac6182a007c07f001d2ede5fb8403176d3a2e27a85169acf17546b34de38512378a2d2c5ab0b4a11ba744cdfd024d381e2e88e069d0f15a404884169d0b06fc73a4e8383b2144a713c5dd087a389c22d4ca38abe145262cc4ef0a1907e671f862d03f21c0a5dcc13b17712f260998bc898af315c0a28139027e316262bcca318c604f462b4ca3826a050c6514de5840237940954e818d3a0b5273fc3370c15359e19f8d669cfb12f43054e7b81fa39dc73ccdd3058139de07e8b9c9ceb09f439141d58b8e172c0ea4e73837e0a2c0fe47418e821b6238dc03d019e01a2347cd83077919ae21783bc862702c405786130b25053e1b583f281070c4c1258083029e000c0068640810719ac334868f0c7e1c6c00280829ce3024c04b8e6f8676359a736c49b02a9190613d86409cd7069c070812a9cd301540d7864e9ccf03440bf80929ccb1134730c3790b99397e2558d6c88ff0a0c10040ef81de11fc0974e59835a04aa72bc42b0a8e0de41fa4e5597063912729c7010df139465b08d769c9f1b7434d48a187aa14fa400c8a11c9e200407e88cc9c9f03e407f88689143209c45080fb1315392e27884f315251bce37981769c5b02047164e498afa179430a42d78706117c37286e90dea1a9428885a905ad391e1c18da389e214322d1c5a30b4a368a722c4c309d5390e2258b97095d390627a85149c7b1b4c3864b9589e22e5429f4e3b89e21c1c36e853e9c730d042b4809104e50e361c68399005138b60bd8db508b902ae00b80aa9c53012404d450f89e2143c5c6cb8d0e1d07c603a80790ace07c413a4b3196620182713c6df0dd611c2712c0fb17391a1e2f286869c4303dc22c4c258bc6197a610ce21184a0ffc6104e218802100c6614e178bc2197a581c557160538561c286978d2e382637384569c0f157c3054e0589921052700c5750b3137a625b8de89be313042b08df09bff143c6fdc6f50d4137e60f4826c9be70adc07c82d49a130adc16a4cfb98aa09346844c45849a09246224c37986e092c67d4df180f601d420a4def89e2143a6f4c07b00ee135c2594dd187ae12726dbc07b00ee12e46e84da78bba36da685c5dd024a03ec2388da708b132b611783d71a3a32b417e8d0a9bcf13c41178de187ae15126efc43f1bb703f46d14dd785aa374e35286e8965b)) (q (ReplayFast.packedGroup 6 0x1fec0ec8ead0e0e1b7429f856b0c2a175c2ef85e71166236415b843d0d251b5619185f7063e238a367c4f1112222ac46381d9056e0c142ef88db05a5129619185f7063e2292191c5f7097a0cec5398cdf0ee504661af80a30d9e0464191443b880e38f4288432387aa03fc2528323070a10ec04086d4887717dc18f894c864739242fb89d315322a7415b8d110bb613bc68584b70d4a16b43d6843b064512962fb831f15c90466051835f0d9e03fc08c837987aa0de41c283e90dca117a1f4c4f10e0231ca1bcc4f11c9217dc1ea84a503b223ec2e783e90bbe0fd430a837706f215ac2e6853f056a1c6434f82d891f7275454d82b7060a176c16986a10d361c0430f853f087a15ac3948a88894b17dc18f892886470c8c258411987aa0d7c72480a30d9e03fc4e88909010205a403d88fb094a0fa468583f50692009c012801b017207dc04d8119180a302412482b3181523ee07f8ee315c227dc27985db056e342425b88fa9213251c4a289090bbe13cc46d49d19c962a544e885df11b7236c35049099a2224224e8cd1113a123ee34d86a30c3e19d477346cf9c920f5454b898111f626944d58385010213bc20386cf0e121b8c2868535135e25cc2478d9513292a5e1ea8a9709e22e041c28c390102101c36686dd18e73acc29f4c398bee0c7c47e4b818bee0c7c4c14a978bee269c18fc5cf07d2177c68583f5096e0ddc1bc87ad063e173246dc7010c2a15ac29f435f970229cc1af88d51dc2236a476c0470135236e1af80a3170226445398a87158224d455b808103b22adc54383e907ea009c00d836b013607dc61c88998702125452a435f970229cc1af88ed1dc2028c5c08a7306be229c44c88c911de23940ec83851d5a1c3424686e71b2a236a539c4bd06763ad21afcee101460d7c4d883d5153e253c0408ae7070a1b5625b86d4929312dc3d648ff86ee39821afcee1096e25241ea80a311fe03fc0b48edb152e02041af86d515d20dfc24a8a72952f2a8454b81d907d20fd4013801b06d604640fb8c73070612545234949896e252447f4e6d9dca0b524a4cedb014624ac07f81690bee25444a487ad070a0fa41fa801b06ee0dac08c84b102960c8c644835b1cd91b5607f84070d9e1b54371867708ba3b9e5be843b029612c21afc1d9070a0d7a772c71f0d453b8e18289f691ff23fc770cec707d20fd247fc4b7014617dc1ea89b30f5a26a42788985070a23fc04084070d9a1b7429f856b16713b7604084069d6f12c4743c5b50c1538c6151859e9703028c252c3e907ea009c718823e87d310ac2cb40a3867217dc03d83e91d0e028c5c087ad094a0cc476e8eb704ba167a76ecee106a12e0619c83e91d0e028c77085f71dba2e045604edd86720fa474380a31dc217dc76e8b8115dd3b7619c8e871dc217dc5c0833913663b742e88ee301fe23ba771caa115d20e147718ead1dbf1c3438786a50dce3b7c16c4ee383ae0abc1374b8180f612dc66f825d170209ca770c0af016e0aa41fa82730036025276fc5ab08b93ace2b585968e3f1b9c22f435f9d5a38f420340a386be1c7c0518ac086bf0d7c38fc5cf1db90d7e1af85d11db90d7e1af80a3867217dc25b8edd1d6616d4051435f95de08ac1f48e8707aa12dc76e85b50962052c4d98aa111de03fc5748b6d070a1c6438f869f0dc619dc22e81750b560d7c16a4b5196a209da76ec4b709453b6e229815d09613b3e157859e9d8b0e146ca4ebb86e23aea743c4bd02b63a1a38ec42b0b250fa61f4807b07ca12ec38e4bad887e10f4561471d8672128c2db832d04ba1c74150859a8e3b09745d680b8894717dc25146018be2179c2e6425b84b6166a2a1c07b0052044438e43e987d2150c76785968a873b142a183390bee180426087ad1581150e19c82330bee08ac1ea8edb0c0213043d6860b0ba22bbc56f8ae911de03fc21f854316d9180619c85f70c0216bc6af4601867208cc2fb8b250c320fec192837706f20dac2e68d750c02023c20b4edb8bee3b6c26087ad13653b6e2fb84c109d6337c5b48b609db3008c0128245016e0fea76bc0250036045a76ac70116d93b4e6e984568fcf0e4c3f34ed1889a00a2767c42b07f60dac3f34ecd84ba166a765cdbb14513b1676285969d931b9c3864ec588560a6c7624ec786f20dac28a4ec5848a009c1fd4ec387263902760c1e90a39150e2a187189d7f03fc07e88049d7b00a4165844f0b993ade2ef8b249b5b10fc5b58dad08ad337e66f8b249d67186466fc5af0c153336215859a87d30fa466645c3853239521f4c3e90976170a1f4c07b07d20f9475980910682056475b824500520a3c66f431d863a36ec0b14eb7838a097413b4eb38976056c2e1c5c309613ac638587190a893a961c18d94999b333425d84b1097617d42da860b04b6167a743c4b10b6a17d42514d11860a3422666c3e51a2212ec19c823702ba0fa403d84eb0376023c6664e0f837613aa688cd1102be008c12283e11c1d39c61578be09cdb03fc22f8db502e93666748845e9b03072c14b82449a2302bc122802302bd342e2ef8618999b33340144cdf83ce09da666c417009e0ab413b4c458ba2182a041c27f01051cde2fb8e7081c7038c39b4641817e190261bcc45186d310e02b8d98988317247584c3f8aba3a9261dc1ab1cd919961498664986310f46854b47835a) (ReplayFast.packedGroup 6 0x169619d8495036e173c798814b1df2169443b8ef597022ab622b86df153336ac53fcf89093d21de19d8495036e173c798814b1df223ec7c284cb093e1bdc34f86e31e6a1a4e54c8f368c4f127c37b86e31d3e0e0c4df8f671095169631384f11e6a261c4bc89551aba3e142ee86f709961c2c37785a48b4f0cec7ac8495036e3be477a892f1f0e21dc2d385ab087a1a4c4f18937060a07647b04877892a115c37486a51e7a115c37486a50dca1bd47c284dd017221dc6d18d790a6a07647aa857d127924be556892f13b629fc52581d9060a0adc1c08f609deb0cec0db8ef91e6a25f44c9898912ae0e142ee843d1f0a115c26586df0dd63bd42384f87870a3e1a7c7c1b706763be47b485ff1eb23e3a7c8c4f10e7d3e3e7c284dd017202347284f598692161430b473f8bba1cfc3674ec793e23d647634f4d8676130c7a64f8d86763be426182ed05e2085c2ce860d07ed3e2e36789dc8c4f2a944ee8f850bba132c313886c9f13132c7c24f87870628f27c2c4c307ee185271ec43f1c793d1e21f8441154d06de19d8ef90986056c26b832f16820fa41a481b71b3a3d1c05c4f839ca635727b0cf6105a53e062f485cd0cff13fc33f438f871e11aa7bfc33b02b62e627bec30513e13c8e0ef81eb1e453dee0ef81eb00513de638a817d05d93dde47d8aa09eeb158420b4f73870a1c7c7564f719ca62db27b7c57d0b2d3db618488889ed7177434b4f698ac21cea7b3c5dd0c4d3d966e9845c9ec70adc18383229ec337ec6bc4f5f870a07643fd86a30dce3a7a7aecec91af13d362fb8f4c9e5717747954dd79bae3ab276fc2d51dbe11c216bc0fd05ad3bb619d80231dd93d6e19d8b989eb3177439fc2b70e7d3d5e03d80b89eab0acc2ce4f3b856e0c1c07e82d490ef27bc49f8f3b10ed3d4e15b85dd0e153d460a5819697572eac097802305963ad27a7c1d9070235e27a6c5610f5909560ec825505ea0b6a7a5c7fb1bf637ba287c1d90a1d3cbe16483251e5d3d2634e865c9e8f13841f284b29e8b006401181169e872dac7a0ce530a7d3cfe29a8b9e8d2727bc49f830503b21a4a79ec9c50d9e246a79dc3071e73076444a4f37922a26fc36789669e6b0c346d748fb87ae0e1474f8dad0dca052c38088fb1b153cc62fb8eb51b16008c7984f33966e0f0a798c02708aa0742797cdb3053608fa796c1970332011408b4f2b887a1a5a3bec4f50ef93ca62b584cb06f13c9e22686009e4b10a40434f2386760b0c77c802883eb04240fa82f09e43045c7834f1f9e0e01240cd4f1d899614fc2b583789e3716fc32f4b999b162e64197432381fa0c8a78cc24d080d3c5e21483f49e2b0dfc6ca4f138b06165a788c1c51dc93c3e27a85189e1b157c7454f0b8b7e185a784c55f0a393c1e0cb819b01a2025a782c43f1ab93c0e00c802707493c060f7851c9dff25d418588589dfb3b9c4164efb9dd60cb277cc077003e3ad277bc087085210ac1bc4ef5824a2092779c07700f20cc2778c4430c013bbe19d8eeb00523bb60ab8eb49dd70b2416580289dd301dc03a819a9dcf0c14185883a9dcb0a3c11f4ee38a663b8621783ba9d8715947614ae78ba2159439d4a9f95ce0e1454f4edf8d3a1bb233dc36b07f1170e2b184a28a870aac10f40a38146174c2fb807b0cf612fc27585c3010e0fe405b8027004a006c1bb836b0a8611ac19d817d0c16158c75a8da506a216fc5924ec792821b3c4f84eb989e62b82088c0250036044275bc04501a6024a75acd8b065e0a6411f45c3898a15842e9873b0946170a759c5c90659170e262856109d639842e14e6789f6078428b467b81461e1c22284b91db6399c2b0867a9cdf17a42e64893912635e2733ce6107ea009c00d85429cc302c47074e4b8abe3b1a723c55f0b2d38f6220892c9c6f0d441964e31855e09da715c1d906bd368e6eb8da29c1310f41c18e471baf382438649458c12130c4a248e7870a239a66fc43f18e710f45624c39870a36b2051c0a31b1d2e361c28aa097030e141c18a42956703f422c4a99887e0e0c22b473b8bee39ba2e1c07b07f62d8400d80d10e761cdc73380930b6e362c2e1832e952f052c1158d8a950702040bd4a73847e0cb24e8c0d1012525160b08d8a921303ec417477391221c720dbc6051d721dcc21581b691f708ac5b648e781fe3b7c6bc48e181fa1c7a46dcee51a11028e05185611d751c7e38f870c91a3181427548ad8b7a1862051c8ad0145233e15b873f1a21231615b85db0c3d22b625d83e90cf522ae159859e913b16a429f4895856e0b4a449cdfb05b52246715859e8dab38dc2cf467b89d6383c06c859e894b0acc05c43e98bee0cec0ad8eb686bf03fc16d8d990d460dec33a841700fa05ea191cdd71ced0c7e3748661028d0466159867a8147028c1ea835f1c920c8c7708119063e224c46888cf115a233444e81d909e61fec35087010a7e15ac46983798bbe185218fc0a306be3b8408c8379063e24c454189dd1566076404087fb0d420b447188256863f17dc1ea84a50daa07641f486a10ff60c7c4ef47fb856e0c1416946d58bee0c7c49946cf856e0c140ec82d2894b17dc18f8ab486f30d7c77081190bee0c7c4c7411981460d7c1918e49023212941bc88c5112a239c45888e1070a076427782b7060a1a4e5c6851086f30f5419186d509e21b3c1bc80fd07d2)))) (q (q (ReplayFast.packedGroup 6 0xcec77c81b709860d2432089cf1c8a067426e87391aea034c2ce49d999ea341429e8d00939f12442618487128616f42f2846b13330da41df46418676124424383491332391426e87391eaa35d201accf319f230d467a8cff038200d4320499986763be44a1817d0bca3ad44c3c027077d24ee773893a92f713c429f495588563d5a4a7c2270082088249dcefd0612256a482cbdf195233cc67c8cfd0e26337243bc877036d23ee261819d008e23de261819d012e22662d284ea90ef130c19d82c3021a0bc47768f230f9f111c313c36908d512965c1887686ab39242be868709ba16741a484a4836f06dc31383548b4f0e1448243558b6e3da416182cb0b7e0ad42e5835511ee2b044d9893b15be25440ec8b8d0d250d5619d85a71eb21f3c44c893b11f6136c3948e4503720d5249dc94d153a2b6c7af8a0091f713c447d843f127624e4494894f121924ee21f84f103b21a4c1c289ce9133260c4d7895b13420e14278843f0d2e17742ed89971d4226b23e7c7cf131e226426d8f84925f02bc04b4355898624b41aa48fb958a10f47634899954e24cc55e89df155e1b362208f908c4f123436686270b7e23ec24a82b511ee24bc44c8add17023a7c37486a50cbe0c0c16982d503b203f440b489991f6189c36688f70586226449785bf092a0ad432f830312aa24ec191881a92ab076434983850706291a497cabf09e2125447b892f1552110449a873f13c11b3619d84c3092a0b0c16586cd1e5a0c9c3438ba91a151b3619d84c305960b0c49685bf1285189e16188fb092a0e8c31389b111f612541d1862711ee0b0c15a84f10d9a226421f8985133225744a7c3851ed523de16182cb0b96130c19d815b0f9612d426a83f500363c82366c8fb092a0e8c31382c31321189e16182cb0b7e0ad42e584c306763cbc2d38ef70c4e26044ca8789131a25641c2843d0bba1a5c27789ab0d0e250c1938f2c8c4f172c2d3849505860ad427886cd11ee10fc16184f10b7e125419d84c3059624b44a18f2d02960c9c6d98d0b0ad6132c7a183d70c4e25ea4a1c4e71f0924b600a81171dd123de4c989571f0e3caa366c4f112f2261c4aa88f7131225a42ee83d708820e0430f8d210e0e1b344a748fb8b6e3da22d3c4d70f9506de19d8ef9036e12342d384c312862bba2d3c9d9036e24b424687790676169c47d43f789860fda4ecc1b7091a0cec77c83e91581253e78c8d789287136c1fb87288ef3134c3bc492d836e12342d38aef0b4e25442d38f7f158215842fb8d6715be26cc0ec848b0d260e0c53d46939eba3a7a2d3c33b1df20fa626d85e71f0906de0db83e90b4e1a4a47dcf7715bd1a4e19d8ac11efe2b7c7bb8aee8b4f3d6c0ad85a70d262b7455f8a9f129e26c474f81d90dca1ba437a86a50a2216a416c80fd11151a4e2d38eed092a04bc1d18abf17022b444458a03024a0c2449645a79eb6056c19d85a71132276422084f11eb6052c19d869311f624ac4c2873f13ad22665638a9112862ac44d18385087a07646eb45a786763bb47ad812f02b6169c44c89d9955223ec54548999eb6052c19d84410d2623ec432889913ad24b61868cb0913311040a584c31ece0494265849509d60e8c523817d07060bc41768da31986086c1e68bcc8d2724d454386931aba1bdc38488991af1169e5488ac715620e1421e84570dca1bd475681d70b4d0fa60db8f4d07d121de21e85dd024a3d9c238814b0dda065c17d8e2087d317dc4a885611ace26cc0ec83e9125a02342b085f71ace3da419d8ef9098621dc0bf8d7b09d524b62b08d77014610a45b0487793662b04776833b0e2a3ad400c888d022e03f458f43e989860cec0ad83e9065e362c6ce84d519711a4e0eb81d91322169e18682ea8b4b02c427141b7867616942ef85a7036e3d1c49685df0b4e06dc7a385e50bae130c19d869310ee27645678a9d14022bac1c28f6d09de115c37286df0dd21bd437586610a22075c178888901ee04940a38e9908e127662ef85d7067623ec54489d513b2052c2ef89d510c63d9c26584c309d605f47c649d986761c5417880f708b2218c36f81250dd611ca349c5df1e8e175c5538abd150a277c1eb86930296357437b86ef10de049423946938bbe277c55e85d70676362c1158b6d10de1c6409286ef08e506de2ef81b709862b6c5578941158a2a3c4f884f1087a0e1439f845713421ba43308f8d10f203dc18481251c4e3a640a345a78b5e3da22d2c33b1f1e16942d38f470d2624b649689d9129a2a7450083851da61b3a4ecc4f111f624a44e7ca8912631cfc4ea492d954e24cc55e84f10e7e277a349cf8f0b4a169c7a381b706763be434988770baa3cc40a5892d070a2ab2496ca8913aa3e142658f6710c524161c18a4490ef260c47d89ae8d27169c7a381b706763be4553898f0baa3cc44ef814b1f0a132c7b3886e8b4f06dc19d8ef915b62abc4a08ac5151e13c421e838508ae1b9437a851103ae07644d082f113e203dc43c81251f0a132c71345a5892a169c2d286930b5610fc2208e3d14fa2a9452489d903b20e041828f608d271694167833b092a06dc2e78f3102963be443b8ef5067623ec7c284cb093e1bdc34f86e30d2521de43b89311f162a6434d487794fe1bdc34f8877125a1b3c4ec487789e21c247a98905139e3d3c4e045a58b4a10fc2208f35130d) (q (ReplayFast.packedGroup 6 0x16444fd89f509b6279426b89ef0882132c24a84931392277432886ed1b792a2e4fa84db13ca135c4f78441099602dc2ef8db3053a125424989c913ba19443768dbd13f614cc27fc4ff077528960da839a93eb177c30a82a11a15276601f806892ab0cf40f282ea8fbf1454733838c8e3b0cf430546d5809a0e92328c46105f619442bc84eb0996135c4f78e9f093a0dec1bf838307aa274c3ef89f48af3130422b837f13a513666df8da10581118627384d913ba118427481b30f3e185430c8b25054219945c1834b116220e407d8a010b9e12342e189e512162e74374867702f602045f089d289b3124c50044618bbe28021cfc58314490e6e21f80fb08b236d46df419389ae13aa082c6d50b2d003e2e8855f001e0cfc0f68192801f0414264839f0736003a1cfc55f1122165c74b8515081e13dc38e400f8abe04146f8859f056622442cb85d103c2399c24b80b90afe0e7c2cf82b31122165c6f880b909b210ac7228d77031a003a1f7c07700f612d21cfc30f073e02bc155806904510e7e18782090af20acc1104391855616042ce41e18abe0e7c78041058abe1744082834103d2064e28b85c110ed061e0678096801f2a2c43b8219001d041649d8104810702fc0414105820a1eaa0a9c55f07423c02082c1530abe04147458217041608640f081d705663a5c6e689d907420e441f782ab1a4211842338487069a064c273813112a9054e2af81051d16086410b862313b2131c62241059a420fbc4ec84c70abe17441a68b2f03de078410c820b042e188c43b8bc90a2a171c27c846b090e04140978d8319fe061c0a94bc9965e27641c88219042e188c2af85d110ee0acc0f7820b03c2075c69083ef0556119c04b834d090e064c098846109ce255659c8bdf12aa054a597c2ab056627642af851d0a2e0e8427d82090af30c3c034822487df0aac15989d91a42157c27b85170af230d41f78db7017127662af8b2f0a3a075c4ec8bc88327064c5a68cf8965f157c597859e9b4714b42e64d59887e11725e4c9b315822f2407e888c965f2cbc0f788f099f3064c5de814b19f12cbe155855f0ba23a2c28b85c10b9216ec27d8b2f0412010c18782249a4317442af8baa83c713ec0f185169a3b360429985750b0209125edc19d033203946ac42a984ea09dc154824484a308bc12847ef89a61fba5e4c9b31b322b025decc5717b62f245de4187888a12d40c3846a9a27393c2a04cdd8aea153a2bcccdd0e7a15e2169c4ad05a5341603b80791b15340e2af851699ef2a642ce4c37986e344c61e824f19ed33d603d8cf491f70d1c4ae42d385a6191a0acc15911f5340616983ba99ff392c1fa4cc3838a090a2bccc350af2330a67ec2c305d915e62af8579199a1a0a67cc847111220b440c822f063933d61b580288a370fe427c836b0a3533ce15c8dde99bb13dc2af854f0aa615e4661ce4b07e527664ec8aa09967034c54f4cb185320912596cb2d11f932a6731803686ef0ddc1f94c738542164a58fcb1f12a131c651b8347140930d627b855f0d06154c0e28adc97bf12f448284b107ea05646c14bcd9e8e31cc5574bab8bee0cec43b4b8d81a6167a0a9ca0515de2a8456f83d702a52e061b48aa4965b258c11789ae963f2bbc1178a3695bb154c2bd823c95a3145c2e484f909f60bc4556c10300512a9616282c700512a7e2cd8a99815e02c42c94a918b261672545c8770b32370c01b4a7f80ae3a3a53ec10d05e5276653d837f1581273e0488e04925f0d1c424492d89861eb2073c0e701d21732482c4bd095d23ee22984b086630d0427b855d0472153c47d815b097a347439c833091f72b9c27b855d0472153c2a9842b07e60dac0f4851a91ef15741a085f310ef130c305478786763de417546278f962d042cac45107e9144e2898d768a871054289cb6107c635fa197c01d12590b4e2f485328593144c16941b7824a32ca085cf25014500d60ad84b4805b130c0db8035092621dc49d802d0b960ad4085846b06f626cc53e8f6115dd042e4e7802d059221dc0db8493061e121c24884c30ba63da401a810b03ee0cbc2a18a7f09d5150e19d817d1c320cc41c38543047d0cbe0ad8db70f0e139c497402d90ee06dc249893b061e0cec2438bab0ba63da401a849109860cbc2ca815b136629f457789d9065a0e1c016819d11ee23ec38d80191dca2412016c33b10ee00d40db8491090e124c2e98f69065e16544d98a7d15de27641968ef912760c3c5d581b902fe00b400c8c32805b130c0b48069005a355c3138eee805b009c0e283a7186a31c46548d0319fe2f7c09a802c93b3056c49d830f12860ca41a880b705260a8414e808713b20104113432f836e00d4243833b139e0cbc0ad817d1c8a29fe21684e294fb07644a849cf836e21dc249830f092200d44a1835105260a744a7492f89860cec0cc892f1b49250e05783508c83252c0ec89ac8b2b130c19d8eb500323c1a1a4c4ef0e7d00d60db8491069216fc01a86871752186201ac3490b7e130c19d8327006a3ba44a18196806b0d2416485bf1eb208fc0db85d310ee124c261848712760c3c248833b0bee182c188810b08ce07dc01a84dd09ce2cb41aa83c0806b05a47248f850c2a082403a87770f1a16540ec8034869306dc1a4833b1df21904248868717511d9649481d91305190626187648693) (ReplayFast.packedGroup 6 0x3a36309854b1dea138a142c071050a382a64fcd6306df10740d2c4e7182d067e1b78c9e81d7382c0d281a1033e305c5ff8c0101d638d22b6c0c700c10a9612482a4864b0c9412f8eab0a7616342b68c1a977701c47464af598121c4e5d28c008907027c2908e130d121aec389853d0906304a389c52104fa15b22b7c52104fa198c038806f0016302460087a903fa0ca414c82470d12090435d853b0add198e13e80570e46193c742861d037a07043618c05048e30242b7825f1746198c29d83251d691b6e2908b311775120e0538c1509060dc42138d6d07f60ff429d843515ea1b0c36d4483890630040d381ab17fe11e460b44838956305c0d78b4d17fd03b660a851f04fa2cc405a805905462c245838b6f083e107460d8c1709ce300c06d8af3181e1c4c5ff848301da191a598c00100162cc2790c07308362dba076c3b3025e03bc0768b3a96372c6c030408b8682022c0ce4ead8ac60abc7564a3194620d1c4ff4a2d93f20d1c5164f1988f611d42e6492f925e20f2753cea704513afe453887098af13242074bc79ade323a5decbbd1926100c60a4bbd880a0ffc6094741818e1d04238c3ff08e12eee1458b6e8f8b1f1413a4909850e3352453cebf1212229a511c9e1068e287a4f4ca23068e27a24f7cc57177a27bc5dd8137178d39be06b80b89b9b0064682c027075132ae2ab8c6f8aee165a221c4431cdd131e086833f098e3ba244ec07500ee32aa3fcc08101fe05ea3eec43f01f611623ebc70111391f1600a801f0f430abc0fb46cd87ae3d0424e468f8ac2165a125c24d049631ba05ac0b500421a3c246849507751a3e3478f2b0eee3c843e286cd0fba12dc1f785cb16723412366c68f1e561ddc79087c50ff22e1c3c6807910721fcc7b787290abe1f5c3d086cd0fc91f166f887c500f220e43f987b1045e3c643ee83d70ff239247b787290996157c3eb8dcd1ee21f92790cf210d1d3cae34785631ede1fe26b4c5691ad11a3e05a80210786005400f801d09161a3a791c30d1c2d3c862be87f899c3338409c8cae9e3711044624f199bd21fe277ec2f504a13be6059834a9def084c2ce450b980a142c6084ef5896e12d2777c07b00f229aa776c46707512e1e03c8077066e2e1a767c6071d9d096e303857704b62cba166c027004a0b32769c2af0ac6167a3d6c5630f593b1e2f8860a95e301e403d8af09d8309d406980949d5b0cf40f2826e9d5308645f04ddd9bba263a74ac0d500813a3e03b80b89d0317fc2cf4ddd870a260a286cddd0a1939360df827d03f9392e27788c4987f071461f4e3d873e1ca2713c82d03b221fa710c8d301fa2292702c5850b31377e23b86469bb7074411f48df8032237a6ebc045013507a60f485670a2d104e209837896830fb45a04dd18bca161c29941878c0a181c0cc403d807a061a654cca906d600da6d4cd95087a36a26e6c4411ba120e627e88389b1b093c05f8d8c9b87159428e4db781ca03a42584db5898e11aa6d2c57516a9368614d82449a430e042864cff8b5611ca67ec021074d33e60e8823c829f10a40a74c27893205825dcc1d10cc52e3e2b18561123e02045224b6581022062492c01712490c6615f831893df05040d98c5717722ef2493c07100de309a492c025074d1b2e1a0855d1259045e01f81168ab3109c1b883c28a6f148473986890d9614da27bc55909ed248e1f68b64924312dc26b84b0920703f474048f581fe3422180c301125111c620d843486030c042468922860324941818b8f11ea124c490843d1016240c07e8125056e177416a892b0d36177c35386eb060227bc2384925924a124c49049258cbe178c49185e1124e240c2eb85bb171e23d421e84951016245409280fd0a6a2494239855f0a2a1bb41bd8e94971f24a45c78925061a197c2f089270a6a125448a4b8f861a07b478d82eb0c0e2e3a678c391069533be19b82f099db07b47864ceb83da13d417586070a2d337621483f298d308ac5144b8f971e197a622c3f1095d30fe0278cf4986b27f418289ac985b014c7264bdf87fe00ea5e4c079052e02e25a5c241047a074c2a644f789ee153a597c5770a9d27ee25c8ea893df0d1461649e5818a01824eec63300bd274e6d08174937316fc2de815b0f960cec5a5446f887a11ba485c5d30b9a118c17848b1810e15845b048398aae337201ac4bd006907d619f81f48fdf17c4703479f8ace3b023bec339187d1a6625b87ee82b312f40ac41e38ace078a328c33719f907e602b81f88b23015434c44138bc21df2208c4130c0a10422bcc3c90066017a230c2af03ca08a20c9c4b7032502365008839011a22c40da890a811b164424989dd08c215e427584d713de12544e4848d13ca10f432886ed099636f44fd879f09ba02e441c85f1011a274c78a86df1b56127c0a58b2f0f5a0cfc19d895913720c2c15c8dda965f181c0cb8199008a09a4545c57d0b3902360468a8a9217124c4ee84610af213ac26b89ef099612344f2843d092a173c41c80fb073611644dc86df0dd236ac33b849d02f601f44858a8b8ac2150a485c9dd1392274c1bf8401010233b448583a30ace128a2bcc48d13ca124c4ee843d092a272441c8461096e130c26084e50af227bc45889d31dee1ba407d81b506fe19dc0ba817b1516126c6348ceb009a364c0894a8b99e2100467745919516))) (q (q (ReplayFast.packedGroup 6 0x30240388c2c8143017c3de8bff018603740128017004602dc0588419085a109c2178209182e304c60a8c1b180e06bc03980c705fa0be46078c0d0142328409383bf00d21c9c5d781391805049e1e283d10a522eba050cc15018e1ef45ff8055083210b460b81af0186109c60980730e0618b402f802508da04941df83cf07a230442bc8bae80bf1ef45ff805501860374012805f083210b42138c17182630540d78073018e193470e86c708da02841df83c5079e11c460840a180be10b460b87bd17fe10640d78c15018e030c2138c1300e6015432686c70162005c1d88069175e30641e6843880bf3054012805f07760a94063802500be0ef428f83bb089e11b43de8bff018603745848b07035e107470e806f1bca300460380f107bd017e0938d870c660f445d7805f180e028460583cf0a623042095c023083e1f6460d40a1803a190a02fc3d1175e049c6c386330cb637641e280c303fe04ac60580a100bd04ae1e280c3025601820ffc9e5025700140fd4127878a1ef45ff802516122c1c3428c0f024e027c05381af0342069c60b8c031802077407880f3175e04ac6038477078607fc59d8d6304e309c460d41ff818600941e1851f03fe2c64344412b853a1522093c685181e0f143de8bff01860374012801d0256049c23683d107862ebc28f81391806305433280c706de1642342c3c50f7a2ffc06180dd004a06b472c812708da0f0c28f83d1175e04e46018c1506de031c02f859188fe301c297859c88ff2cc40ed405f8f7a2ffc02a80c301ba009402f829105260a3c6038c0f181206b4038847f0756382a02fc7bd17fe030c06e801d017239bc05d80d9182a2ebc60181390342049c2c88d87000218cc02f4549803a02e43de8bff004a2c2458381af0342069c60b8c03180212a407883df08ee0f0a23fce031c3e04ac3c9847e8a632d6460c45298db63062285c3c516dd09c61388c188a03148460c44859d562eea1efc5290a6217321d5c0c718290ab6605828786ba3032061c3df050e306c14680c3181d0a1e01187d88187007413c80c31826109c05c83df00460a1c1408c09181608441568c0d0d0a08f2061c3d501860f7c13c8025002e00740118b09160e08243ec84fd16aa14c460d86830aaa156c2ae8c19050208f46058eeb0416084c2e68c15180a2ebc6ab83cd00621d041d58c1081870f7c13c80dd003a121460d828d050e0a046078c09181636041c38329062209646008c05055a084c60c80b9175e00c460a83cd0ada18b421684270186305c61d8c12899b149c6d1448587be09e40118d2a87bf09e400e8023180e09f41418c0b181214041ef825d047d0f7e603828318120a24607850b0652009400e80171dd614041458c1b00462c24583854907be305c266844f1d7a121407a44cd8c263a3422984e287bf301c1418c090516306c2a58c130a760a24607850b065230041888501182a02a405280dd093630ec33681010d920f7c2668d6f0d5f11b45b1450b980e09e4144834b181d1406603828b085e306a077c521051607f434486c70a15007e280856b004e008c5848b07003e2ffc09780ef077217a41d98dc11a01007e28f801f040a301a00fc6af018e06f400f828b0d8a01c40398c0918260a3c0e28427180a39bc05c8baf01b2300c0fe81391bea18b471f46c58516107c06381bd0e451abe00f81af034206b460b8c03181e10b433246ad981a2d1c607834b0d0b250c3288daf12750a160d6863100aa031c1428c090c5a002438182890d03356c603405f9cea017a1b2c0310a6d03262178295016a39ba01dc27d03ba300c064842f0342015c1e886810a3e0ef45cb8ba906ca0da46098c171822366c6b786c500763062340c27d019206840df81fd0d021a146ec86ad0d5e2f7c60b841d1cd22eec0398c091826152c3238d8f08da12642664bdf885e11dc6ef87c10776304c608836517be3062310cc0900e2188273ac3cd1831032e00d8068818f031c0658e748db70a2c36d4ef583a20912623c3cd188d39d660181dd175d311e20e8c2c890708446064271816a02e465c829d052630246038c0b00e2070413880c51cea120c1e68c148a17106460a83cd0a151c9621783c28cfb0a1c60d827b181614bc0e6453784163012285c0c7087107760ee8ef5181e08541098c0d06a6302a124c2151819077660c80d5180e14dc32283d10e4a36240208c09003600ac602850b038219ac770851f08fa384c5ff86810cfa07741248c0b043a303417c8c468a6f191460d8c111832301c77b8537078e305277bc0d507a2010229bcc050a1614da77ac0d5016a0a7405c842f1ded311e322821918223064787850b182a0f1c1e889c696bb0f141e583bd06d23042066c0cd18291c9621780d500f2311a138c0b50a4209c460d4201852e3024038829118160a7c60d805504f2033420f8b8a801b306c20f80cd0a3e09e405b846d07661c945ff8055035a0034603829718122d746e5400d835a015417e8de51c16387470f800d04013796004800b1bc91c961db8724854b11dc60b41cf84f60a920e6c0bb01ae2ebc60a80d918063bd460380af041202ec06b8baf182a03646018ef5180e07340e7802701622c245838f1907853bd6038813903420a0c3908de3083a107c6078c170e72306a6b8c12d17fd1cce13d82490e6635c2755c41f1829) (ReplayFast.packedGroup 6 0xec5d780530e06382c6e78a7f0c5a387c002846d00c607f41e2851f0781000e0048003001b01c40378af4800702845ff800b01b2300c0d080bb016200ec5d780531b9e000c0198ca10d5e3042004c0a117fe002c05d803b175e303c0d6800d18160364601813900be02845ff803b175e002c0068c0b01b2300c09c8c0f0176082c60280310e420174004862d1bfa2d1c241409f980a070c00580ad000203aa006c359181d002e000800b013e10b460b81af17fe0034097409f80762ebc00580a117fe06b460780c3034e300403b81af182e2bcc138401f86d20eea006c00b08fa2ffc0d782a480173054061801f013e301c13e803b175e03340008121181200346088033079203b4616862d00e6002c6fa8c1303f6109c65c81cd181d00360908c0900f23054061801f013e301c13e803b175e03340298369018e382c0398c13084e32e405c8c0f0536306c077851f001a2cc41e2864681df027c603850104a5031e0908c0900f2305400f80ef018e0ef465c80b90776303c14d800c818f03bc061801f013e301c066842f084e306c6098073024e0efc28f80c70cc6303a093c01f013e301c13e80cd00762ebc02980c3084e304c039864d0d7610bc60d861d048e02dc0908c0916122c1c2b8853b08ea11ec6ed4121982a030c00f809f180e09f401d8baf019a014c0388bbb1b96382c28f86c30c6203b4608836901de2e5c3358c1319aa306a077c03b175e305431880ed079e3042076c033079215b2064c1a11805031e061801f013e301c13e80cd000207340ed40c3824e1f0423b8c11182a00ec5d780a7003e027c603841b0792304c0618558816700040908d70813f02cc063801f182a0a5c60480cd00762ebc60c83cd01da081c6028b97013d02ce063829f1836007c60a841f052e3024038829d181e09e405980cd00762ebc00083c501da30140e18c190192305c094851f076604bc5ff81ad0401032601d8baf00a600040d88c470e0600ac36b80c881db00c403086350c4a073a04fc1c3003e00ec5d780c7016e02cc0008c13013e2d64608804f01d70da401440c7803e0a8c05a812b0171007e6058c1900762ebc00f851f01da007c05a852107b2306a00fc0eb183602d401d8baf003e301c14580ef07c202e460483ab052601c47098c0f1c3e031c0508bff035a0bf4755847e818f00ec5d783cb18221f047558c43182d007e0d180eb183602d472d841900020ed460a80c70056007c6c140c780762ebc60a83cd018e2c6a0d1c03b175e068c076cc07052203b460a41a381d6306c07783e118120eac7098df50c5a00ec5d78b5d00762ebc030803318220da41e783bc81df0a2c01d8baf075610b42138c15182e304c1e68f2101de06ac0d881c11802303c60483290e7a06fc60240eb816a0f62064c02900af0da41b88c1118260f1c238403b875600ec6058213180e015c14580c880af00ec60580570193032460d4057983202d401d8c0b034639bc20c8213180e015c10c8c0503ba300c2908e731c3e03ac03984271825068e01d8c0b0426301c60c81dd180609e414a8293051e306c6078c090a42068c242403b807630520e6c2fd1ae100ee0ee8c030076301c10a8286807700046b881dd1806068460c80cd07a207341ab835d181e30342b7821b183600ec60241cd883610746098ddf182d04ae217859c81db2c24583820b180a00c40768427182630641e6874118220da41e783bf08ea11ec6e0820881db02d407641298f8239d423b8c110ab200cc3a08c1281db396c06c8c0301da051424140ed8416301401880d91806305405d80011aa6302402e8c19039a18dc1e68bff0d8e1c5c71a8c16818709f4066851f1e4203b460940a1800204b204fcbc9181218b436080b501720a7c60d84231211017e6f18c0680ab2ebc09c84e7180500063de8bff00aa02845838b090002017c603809f1802069c061806f0756193c361852f1836147c2b9409f81e203cc1ef405f82522ebc000851f00be1ef45ff802505fa04ac607809f035e069c0908c17180210b45d28c091c2637d43168063078a26da095c025003a005c3de8bff00be0bf460780c30002147c0508129175e04ac0ff8c0b06963bac60a80c706a201545dd8c09174a300407a806f089e1c8c5b7864f037e0f143618c05064a0eea0ffc00103fe1494295842f01860334050851f02522ebc5dd8c090f7a2ffc02f82fd181e04ac0128017003a008c5848b0706962e9475e8c01077601bc28541ff8186033405080010a3e2eec60487bd17fe017c17e8c0f1836198c037871282570a4c14c8c0b181203345dd412980be1ef45ff812903ba300c0958c07042a084c156412b800202843de8bff03ba300c0d08c15018e147c02f8b09160e0be4606821d0436302c6028c191d0a15bc0378c1b180214ac2928db08253303c17e82f70492301a093cc15083a305a050c05f0f7a2ffc60a841f083a306c60b812b180e0bf439c8c0e8003305401280a10786000415240dd8066031c3a0843518260ff472f4001818e009405083bd0f7a2ffc0d7841d00020f445d74001804a02841de83c5078611b43de8bff0186037409381291942361c00089dc824f009405083bd078a0f0c227805f0f7a2ffc061813d079e3034608803303fe301c17e8127181e306c6168d0d054201c41a580f5065230220ffc0c31aa6)) (q (ReplayFast.packedGroup 6 0x10f478a85d90dbe1bac13c84728517124c4d74287935e098c2e7828713620a2668589f506950a1e13d84c10ac2170c0518b33082a01240688736850b12544d742838ba62e6a13dc4c109d5098e4d7848d04c609ec7b789b084f72654249898d087a12544b984cb135617646de86ed0de20bec37f8f15130209ec7238ea5134909ee4d5849512e6139413187890ad60a044d2827b0b3e135c1cf80d30a850a0627785350a4509fe047851284f7391c218810484c7098c4d84279824a2562138c385087a03ec716426389ce26bc1318db3068a181424a89730bbe135c4cf84db132a110426e855f134a181c2658789092626344158ea50dbe1ba46d586bf093e052c2ce865f05460a4c1818363017206d406981991145098e26d857d135e12545d3425f83b6354c196425381fe117a124c04f1a0a07da109c0ff02e908361d183a9009235da100cce117c507fe2c38b550aaa157425641fd84ee09b419c8da083f7013477641f9859a2cda05dc1250175079e15c82d883bb0cec0ad8eb483b70a7410441cf829a06d41a38dbf16ea0c620e6c3d71f0614fa0e5c55b0e75071e15f872c801300242e38922838716c453541c18fc208b20dec16305b603e407e88b6835f13bc2ec85ac835b0ae416441a58bca13742c7861483470e4c6e141a197e610045f84187984233020c1c04d1dae0ea20a8cb37077504ae00c8023022504a614e834a824f02bc0dd412192de04064b3838512d103be24a85e10e36386401f80690cbe124c06b830d022a045c07281870b3d03b620284031a8103ae068809881bf1c1430c40dd8096011c0cd40db81d23b42066c54118520c5a064c4d118e60cb2063c0e502c1030e0228094817703e418381471e923422059cb37077d02a62828008814f15846af40a58ac6079c71840a18aee185a04fc5f31621022e1558e0480c71f7c733831b071a3c02030c57b15f5017e20b841506d60fea02ec057119603e44c4405781f603f444f405580aa317465a8143179d015602a8bc5027a320a02ac137026a2f9201dc0ff1cf2117a019c33d058e040c5bc40318bea12ec015c5d50e39003619f87ea8017157411c855280130fb458b40078ad2273a002c03f1645000e20e80c10802126c0a8866d0cd2040431f83dd000e0212000c0a117fe000c0068c0700660004607827f05ee120c6054001801a301c0508bff00762ebc0048c030272000c00580bb015e0004002820b180a00c433e805d181218b40e58dfd0056084406f86ac806700140068c07000602845ff800b0066302433e8536806700cc607800d180e02845ff803b175e00246018139001602ec00081cb005630041b2872e8067002c60a800d180e02845ff803b175e00246018139000602a405280bb051a0d9460d805d0c5a0a14744402b865236445d18dc5097a022a006c0090006002c057800105160a241418c1b181e30240068c01065236446e284bd011609042bb834e801b02845ff800d181a002c60a803b175e0024601813901761a346c386331cea018a006c0030512303c1458c1b001630540508bff00762ebc0048c03027202ec0068c051c7e18dc3638c19079a1ce438b8c16801b000c13e82171815002600580d9000b302c001827b18120a0460d827d0d01000e0058003193e00ec00280db0015001600180a701422ffc00580bb00762ebc06c8eab182a300c60d841d000a04e460b8c070e72378c607400580762ebc20e841f182e306c29781288007000c603800901422ffc00580af00762ebc002813d181a08341a5800d00230b0c677400d802200240018c07000a003400580a117fe00ec5d7813918060364605813d181a250c1068c050176014c18783791ab61882008c00501422ffc01d8054801b00ec5d780a117fe002c057813918060d2c0d38c01064e0032002c0a117fe0014064800501422ffc0d781a4801b002c6b180a117fe06bc60b81a7180200ec5d78b09160e04a425483de800b00240018c07001a002c05d803b175e014c6e7802b006600c404f8c10800700ec5d78005180a06fc00580bb015e0024008862d1bea07ec02b868b0006302c3998c0903fa02845ff800d174a07e40d38c0080af001460281bf002218b46fa81fb0012002c05d803b175e014c059800d0e0500460028c0500762ebc01880a117fe002c05d805d00c204e46018e751ac500160508bff001600ec5d78001000a04e46018d63002218b40768c1100ae376402f807100e6302461f8c1280bf00ec5d7800b01422ffc09c8c031ac603b460880bb1cd21f0460b4057801602845ff803b175e001409c8c031ac6004431680ed1822013c02f86d701b2302c00480bb03fa07ec28f80b3183215bc02b83cf0cd6306a02fc03b175e03b4608800b015a00040de80ea8023002401d8baf01422ffc00281391806002c05d805300022c245838df5001a1c0c05981a703f6004460081bd181236445d1825f0306098c30540058012003400280c30c5a18dc6fa86c7001602845ff81a11806358c0d78c17034e300405880ad00762ebc0008b09160e12a402f80c701ba3042063c04f06d200a40de81c703fa120428f879480bf002c0508bff0342300c6b181af182e00ec5d783c900bd030e00580a117fe06846018d63035e305c05d803b175e15e402fc7c1182100160018c0b01422ffc00580bb0162) (ReplayFast.packedGroup 6 0x37c42b085770b3614c4585816688e304a42608a150be200ac003837794d210fc4ba88c3029a03fc6dc86df0dd236ac33b849f1d3236fa003c5610122001c1578ccd18be2d820f3c0fd060e110a0e6c90112a6076407e81e7156506960a687dd0fc20c62094c64f034a28f45038a39147e10fc1bb8a4309e2127450385df0b9e17c44df81cd148215f40948483085a11dc0a841cd868e0afc2e785f108e2176c0e6853d0f451276278843f0b9e17c41bc8d0b1c9215ac1a28a41137e11c615f85db0b5a033435c822f084e245403f814d11750dde3da85df0b9e15dc2ab80a106f2188414c8b291d990a6614c85f116960ddc5dc41a58c9e06945258a4d19562944504847108821234524447187ae11c45278f6f1c92158c2658917093a394c6f3447189e20f5c4e081cd857e176c3858b2b0e323c720d2c64f039a0e1465585a1034a299c2388a651ede158c48d86551b2a3a8452b4655845e1b7c70d8d55138911c665585a1034a11c421e848d14ad11c61c28471138906961c283ab0f72195453a857d034a196e08c859c8cab10fc4e4847189de0afc23845a1941a0eac50941cd94c6283c21f81cd1ede39240ff8563099629bc48e83d7045e127437b86f91d421bbc3808a590b4215120e6ca0f14c610fc3db85df14da32ac53783d709e607341bc84cb093a1be43808b290a8a08bc48e85631d9907363db856b0d9a0734265814d07ee2302310cb050c420dba327ca4514d228545388cab14a6193c72484cb087e29e41eb849d0df23dbc38085631bce247a327c0b514f229dc327872914be176418a453189ba046218ac4f107ae10fc1c285311d8a1a5c37283151da9193e278843f0ad6160c2c286cd039a132c0a68e551185129e1eb8b9487570f5c1c2843f1d3e1b9436f87011b5625ec794849c83ff0eac6b681fe86ef16f41bb84a7162919362ec84ef0cf1190e6a58d470936336231fc92302ba1f4c1f685570652070c2a88af301123a6a11dc2391d66002a06ec4bd066e056c06e87cb021208ea31bc33b1cf918d652985a714e10cce2948c450051037600882c3066e056c5a080dd06663c1a319c4b709ae171c2dd84af0a8e1892318c4b709ae17fa316c81d03b2214a268c80909a206d4447462589ae1852310c50319b918762ab8c5e8bff390c24b45b18ac235ca2c8c17d0375163e0848aac8b0f216418489ca834306845d945798ba612fc7634573824a0adc76f4571876609ec1ea84cb1aa115be25c8b848adb0d04048856904ed1596086833f1b6a154e2e582ec8057158c0154549866e029a11dc5cb0a5208ec6c5432b8b9a0cac67c45198b7614620b6c5ff0b2d0486090898b06fe25fa041c16d0105150e1d483a50aca3a2a29dc06d00e630aa253c4a708520dda29bc339065914c61eb8c388a5f355c235452b8ac61662294c45308a200a2292c8d10b3d061e61081871846101466345238c2e138a290c87f0616269a09bc52117c604dc5df4521826a04f463f450b98b632bc0a18bca85ef0bdc275450580f23142280ca4115020e0c54944d981460ac2268c9191012240447980bb111d092e125800089530cf40f282f2894713041c6c59f082a034c24041c18ace07040f1838c801b172c22384491ef60032242c4291b8e009473144838b7e17242994481882a3a8c207447f816206ea23dc53509de348223ac14d05821a6c3518e1b0cea08b41ad8dbe88e3176c34b405f8c12181c02f441f9a2236ec213441d802a33f21b1c2af0f5507060e085148427229c75f88d501f226420f9c22b1071070618d81f30a39017602e886701fe20920dec4870916123420f833d06721074238847501fe11ec2f384db0c2a18641a281bd10f2211c6dc814d038106f607f841f08da0ce418581b5037a29a4513803b05820e0c34d86a30d3a2b5470d86750d7a28a40bd8363045601f41518df8837b06d4185856b01fe0d0419c8247088636e437286e90e021afc33086770d4a0d8c0a48147042605ec0de8d11054639ac03e81d70caa09b42bb863b045628cc6b0871088f7223451b8a2515bd11d6437830b036a03e450e84d9155d11c64c7896313422894416441d891a0d0419e88a5067a12341a0841d090e107c19c88d311ba22e421c84439cf236e220fc48d067a24ec19c84870d32052c1a0841f091a0cf421c89b311de28dc44682c1036a274a21cc4391c4203ec07c898e887321bc40180ff105910d647d8964884f0d1c18c441f89be179c06f441d914a0c2c401441b860a23d2204ce57095d079e6e981e687c3057c34c43df8b7e16dc2e285cb1de907462e485bf0b8a172c0e88d1c87bb057c25a40f181e205920ffc4fd03fd0f662e98442805b142401640838352020a059c5b3016500c62b48030871f13141c743b38ac22cca1d5c4fd1ba10e9e2f986ca86df155c59742b189720ac21b2c5e7164d0d762ab8da486af01b44934327867e2b42192c55715b90bf60dc872685f30b0c3c342f7896e2512071c01701c50b6629d80a28593191c20a42ad9efa2682024c04906d610241d342a5895635fa0d8c1b1171502ce2dd85c90b8202ca094c1290d0d0a6e1848297868e0a2a149c3451b4d0a3e1a087ac85170afc6d3428789823b1a142c0f71ea109e62b484a284c7098c145898c84c720ac13189b11c9226ac1438981050a25cc4d7848d132a))))) (q (q (q (ReplayFast.packedGroup 6 0xafc190468d867a158c75681e5055e354c3468276881312dc20446af81fe39b2204c5bb08111ab65f0858302311a963f7800e8d2f00ac7568e5d006d1a3638d8222853b17942be86871c923a84216829d06aa0d2a345cdc509ae037a344c11500011a1625b83dc8d0302bc103894e8cff19fc299452f897e14ba204c5c709ae1024312467d96a2088a073c0e7022519e6023804b033919a615987aa8cc704643d5465589b613aa26fc4df1691193e19f88768c6b12fc2188e0e8c671c942cb43a19e2e028a18dc0b50a3a145c1d0831a8c6313cc36645a18d1e15842d084a28c5b17dc19746058132026c7aa801b0e4917fe4308f731105127e2fb849e8b5b1a3c2b08773094516862b588a08b2b0464111458b9d9214422c4c4b70c15161e5a58550896b0f7407284b488a7155c2ba859688a3114422983f502be12ca2b9c561094514f6087853c89ff32d409c8be4885b14cc21684fe8ae315845f080d30a251526302859682cb03940b2453d820e00a2226c44d1f0113660728112887f10fc7b282c0894b001c53d449d8bea029a20dc5890b1602e214cca17068e2732006c5770aae0a640504007800e124c0064321845e3ac214bc14d08820a5a006c00d10b105ee0b384d709b100360038487097e00342e98a71094a3bfc20d85c3123e0c844ba8a5f036a03e416d86a10d361a8c37a8dab0cea05ec5c78081148a15c41bd8d79093912960038487097e00342e985f10056106c19b849f0506027c5c781b5094a135c32382b0894b29e45228a5f02d229a422083d70a62052c2528125139514c637984a0894b0b0c19b8eb50262009c1fc8c2301d6329a20dc587000e003450a84a5090e297c20d89ca852f3e0c6f3400d939600344618007090e174c53885f100fe0c241978a1514be25d448f8f390d361a9c14b400d9396230c00384bf0be200ac18485d3021a0cfc263800d14e2029c6da8f1f02960cbc003848714be106c50a429985321882252c14b029a129453444d18882392a252c4451241120e1a5861a88031774183857287ff061c0d0813d0906129420083ff189112966998405189506860d08bb707fe10145da4483989a34dc2018d34884f0434328441b868e109c665828a86430c844ba4221844a08841bbc0d700d1054616681508643076448f42798c8a1c6c5a9405f82560bc2003c2790b9e001c526805f0be20cbc45e8f35064225a21b0c0d301310c864e0848d109a292405dc1b5017509e60038a5284930c8431041cb8aee08e42414007800e123402f80070a7a0d8425284cb0b9e130413c8561039604542a4853109a2139c124884f12d606d41858e2a84930ddc21e84590dbe1ba46d586770d4a15c412485951062106c40e4595836a30c463081d912a512962b085df16523d6425283788ae316c403e817b036606d40c9857110a10d8629e854900be001c0e581150a620e8c1b0884b12ce28ec1858323056e26fa1b0c38506ee072c2e7845f0dca0b441b084e586f239246c2436189ca139c2e18c6709a206d41b080810c5a095a2a4c53d00be001c0e5848d117e226c3fe830b06460adc454453d9e6a001a298c0071e6a25bc429830b091a296419182b7138d072e2e785f1065e123452c87b70676177c7ac88531f0a072c4e344a584f615dc5b480a31aed127e2ea8548893b31bc53c44838c421852238c5571edd0cbe261833b00fe027c016400794e2017c2388eff000e045442c88c312ea10e40da84830ac2130419783391c56247a197ceff065d120e77f83a30c6a0c3c640432f8be2029c1878b20800f11c4538805f0676130c1978483093a001c42c897514ee29a431a80fd09de10fc22e86df118a272a003c49d067617c405380070b5e16cc0168f59165202841b780b90652367224ec4d713723e12241cea1092d11c6538805f0be2175419b80a708e221645228635118603ec24b87291d4215ac2bb863114f229a41eb843f12f6359422e44718baa17c4261807f038e00b220fce7706163a421bbc0ff01f6207206ecb8709ae03720f3c3851095072e3db84c30996135c26e84a514c504a613c81cb0059017e02f812903cd0a2626b89210b2a12ca13fc43d0bb213bc34b41e780be135c25b8e490bfd0736395863c838f175419f809e82cf15dc26b86250c66059c2de836f174a2482094c4d70511017e1bb812900be292c5048a4d038e22f479a89691382053420f80f91099071e2b085cf0be2359c6b48969122e2704367869b1c3635541178cab14a1017e0e383770bbe173c094856109823b1c59481cd0686079c1bc89f504f615dc5b4805e83cf37c42b0825d0b3615dc13f839e839b3cd41bb41c786ee071c09441af8d4a06ba0e3c5f10b9e35a42b08d671ede11c424e848d038e246c52b896d14ca214418581d9087a176415c84ef0f21071e2b08f6f0be2173c6b48d67038e120c21f848d039a079c42a8349109d073621f81cd1061120e2418808838f10fc2b08f6f0be2359c4b8881d09de12344a9896b057e0d1c2ed8309038e1aa46d3449d94c625bc4298483861633ca238ca0f141a24444af8a11087e13bc4da848d0e7e282a1bbca53142a04a42388483093a29c41bb849f14d10dde2608376893f15844ba891f14f20764117869306f635cc62b807d07aa1efc5b88b6c893b29a42f885611ace230c51288588907) (q (ReplayFast.packedGroup 6 0x102113c4c307de089c5a14351816e0d421dec9d512523a4c54e439b957a1c1450e4371815e1afa1aecc551a86101469f429180f6089e1b88204832b28b45118a3113d210f4277858b08b5062665e8bed027a34ba096cec104dd046e08d812d156905161148291044904ee08d8f3f1af22baa096c37f07062a5208dc38107062a1206bc777045e1ec2032c0d700ca192c0f5822681e312dc76d406580ca1254769888d01ae019408d81ed00ca035c08d81d70baa03c46388ac111de03ec2fd849d034903c603280d702360d342ea809f032a08642748c7101e1046e2ea82f305d6017c36b872101ee172c2e282c7008a019c05382250fb2122c2a48131013e3aec342873281c7038c09740f1825a051206bc49100cb03c4020806503121c840f280f1008201940c4872103da02c44a1871b0bf2035c395811b1e46065467b411b844e046c39081d70baa04ec49780a7032a21fc3dc888901ee21bc7b988628277089c2528721025a175405383a318e204ea113c2c30d961942096c0e3025904ee1ae8791078e34a465b813b19c906260788041128602bc2ea84bf03120b0c325832d12aa077c04f823e831303c402084bf0162250c38d85f9015e035c2ea818905da118c2ce8b3b0e8106260788041090e12fc05889430e3617e439585d50b960b1c053809f09d6169475d83dc81e303c416186510c9607ac0c486ca836712fc275418981e212fc161864b03be25542ea809f0d760aac083c2270d02097a078c34d01e2005400e80ad03761d14089849301e2005400e834d015a06ec3a287b7022503c6230810701e2062417982ed03da07ac2df865f13a2139c27485cb058e057c25885d508fe06cc24b84a517020e6c21987b48737075c476809f08fa22c41cd872f10de21fc43c81fb87061a4a0c4c0f103123c8c23f848d07810626078847f020e06240f68afd0dae006c78783bc831303c459f8107092e1a640c484e90baa1cdc21981fb0f6b363c208473781e22cfc08384970d321754274847f031238bc0d983a3013e021c1cd888c81e31cdc17685bf0cbe1cdc17682c705e6077c0f58029020e125c09682ed0b8a0bcc1a685d513de24bc3da80f1014e1ee6476816b10051ed61b88b42886717cc21947378e6e3c8c24681070cbe16fc17581eb022600941df45ff8a6a17fc43545898bea162239bc34d1c5e1ed2083c447020d1cce1ff85538aea231a083c4bf020e0bcc176855303d62e02083c493090e12fc1a6810708c6119c57b87b908fe049c0af84e7031217e425887c50482381c323873708220a5c399872e8f8b175404f47b989261ede243834d15ee1ed6638814511191e8e5d484ea8e8b2be403a807713de24bc0b587448aeb28644ea81cf151d0d766968cbb0276339a100c0af04110516100835d028a04ec5e5435d994a04f45ee42d3907213f41ae857505a50c962ab83250a991e560b08b988f270c244594791997e33a409d8d30852f2224401887310f2211c43f8863052e2062385c8d3143a24cc5428aaf0e1602040a68c1c84e325344758ae5159e2af41388a9c834b2b7c50281a515810e6e1ff8a19118e2a141cd8a8e8e671ccc1ff81251511069647781a5146d1c9e4bd8eb90a7d17ee5778aa115823dcc57443eb87d62c5a18ac5db062901060208069007e0bca226c44d040917e62fd85f50bf217cc01b8ca90e4d1e2624d8bf88e731ce45e84787977a2f1c646440f972e103a3b9c02507511d0604f8a908e573a54395473b810e3c9459244e389c613aa39cccc90792331239bc41113aa0ffc41d4733830e231c50c8929151e08bc0a68c9c8e5f22241ff8a9c8a7b2a9429e45538aa611aa396c6471dc21552395ce1905e5183e30785ea8e4f105c0434723804a006c089472195fa0bca12cc2591e211c7604a80af1de91c4e71d8dee8a7b14f41764379974e36141bc4711824a27da385caa7024a277a382c22f126507ee02681fb004a044a36bc6d705e51c0e724857d08590a7e14f86168d4b0d04352435386a6094237bc0eb0325046e5a2811a8de7158c03c80750f8a09ca378c1190b351b5621581188d731ae420845718ae235ea352c4c90fce1a9234bcd7f014500ae2fa84b70055193e6cf8600859707b468184f90abe399c6b5849f05961b54008463782322f8229dc5f100550a46148820885972e1c1658062864f157c6b541f18abe07d419341c18baa193a019c1f100660702223c563055e0cf42e984bf0b863b1c1a686970b3510de2fb86368253132409441d18b6e07421c5c4c707150c1e1838df284770ce411d438f80de14ea13ac447071d062e0c58465022906ae2fe85f904ee10dc13a40038356000a377cef31df51b6e19c8e368daf013457e46cd8ac60a0a365c11301ca2e62363c38307022172224c5cb0892111c7bd82ee8d8b0cfc53e46c3824a33fc6d3426584ca2e82360c02507e907566ab823703a914ae157852a8cfb0abc2b1833d1d5a354c0f2867c846708cc05c46bf9d4e089a35ec0b503da0c9a1cbca991ea90b2e165833703da3ad407280108237046c176438b821a0cfc2b282ed072e0e2c552458f868e286a102c6bd03d6077c2c741d5840a075235ec33f166a0bcc0848aa48b1f0cfc2c78aa505d910966788686836310940d846bb86a20b0c19b864b16e60cb202fc2c500bd1ae600d80928643) (ReplayFast.packedGroup 6 0x127c1fa8dd711be025c0c38aa0825b0b0c19b8b870bee04b424f81850506157c5cc81a30f2a031c0118017124a14ba0d1c2b109aa196a0c2c003061a125c5c383b90cb504b6229849f1d7500ce0f681a30baa0cf42b380330f3e07a40f183990b8e16ec154871d0259030e11b81e500220b0c19b86db1b1602bc153823104da061406141e78586079411c877d054e1b6a0e4c2031c6d06865a68b98833f28ac43f89f705162b220c4cb731c6d019e033822282e30ac43ca4153840e0e1c71b41438f0e068409a8186828302dc1044139816e0d44539410782722f9a074c87f156a2b545158a2511c5025e569888d024a281203acd850b2d010629a8c588007000c19e833f0c12181c07480750156025c0208be1072a0e24159848100f62a941778219092a0cdc1a68c71091604c4113404180ea03a40208003067a0cfc303810704f208a40a14107892601d407480ab012e0e7413a804100060cf419f85fd0c0e17542438df10bd6112455285cd05de072428385970a8e128a055c1ed1a0617241774097820e125403a81410156041c074804100060cdc1a685d518e20f4c0a1848b03be07ac16f85eb012d050e17782c502890506248810780ea0104001860704f2041c1d18f0303da0512083c49300ea000c3038041020e107413c88df028a17542fe892505be067c24385ea820f07b40a9810680eb000c19b833d008201d4303859709161564392842f004e0dd4192810480eb0c9c0208003067e182403a865f0bc60652071c84d03ce214a03ac003066e0cfc19e804101d201d43048607081e1294638834d0282388c08d8d7d01c505060a08b9707650506638834d027634a46448be70282050c0718c4f1006139c0b78cd3172e2cf20a0c3610136166c00d866a8277046c25240e3989e34a46448ce5028205c203ac0e900060cdc1a6833f0c12038c03b8075015a31c43b481bb02d5043e67d8d1e820f399c4558069028903a600182e900820cfc074812b020e0f440a241078006181c083803f04d5041e00182e9067e03a40958041028903a600182e9008217f430385d5021e124424984870bd622ac1108069028a118c6e0404181d2010400186070b3e122c0988f23066e31c42cb834d020e0864113410785de0b141e8813a81d30104001833f0c12181c2cf8597066e0cf422981071e4617f42ea82e105d23adc675818907a60134112811301d213320c4c12b0e4631c42458f750276019c08980e90416069414b413b8fb20892083c4910083000c19b833d067e181c0208107031204ec114c1ed03d60e8c1d4836b094504ee1698f231d160bbc1d182c70276128a0c4c33f05d201343918542820f000c19b833f067a3c8c169804118e20d343038327094a0a440838e230b6206240e8c2190b3d0626638834d0236322469482ef03a22b0412680fb0f25041e193833d066e0b4c7918107045206245b3422982360b8c4464107864e0cf419b82d31e460cfc1778229058e074417c8361020e2d9a17cc5b102360934171cbe71a52050c6444291864e0cf419b82d31e460cfc30382e911562764095824304523adc2d8811b163e346a020c0030082181c2cb857f090e2d8a020c0030c12010405a80e2808317f42ea82e105d2043c23180411671093640c887f10c60e041264279808609ae4558068841736dc78b84b4840325445778a371d2628120b8c171100506565d48e610781062630486071d76363c323841709a609ac275413d969a11e44fd413b892e0f846c741079b1e0f8432340e3889211aa070ca2d0706288a032c1ed1d5d01062668220800b28ac11789468007175403284c3013e000c161864b0b861c5435d82f902b602dc002848b09c50016161864b055602bc0ef8041020d000e2ea834d000a000c05385b90cbe31c475485ee800700140f681e50276038c0018495027a22341a68c7107a2038209ec003000a12540f680650716130c2ea809f03ae03dc2fd4137877a286204bc5ef166e360c799400380ca00140f681e50276038c10082790cbe16f409b80650986175404f800503da07940f5813b01c6080413c84930cbe16fc1768103012e05a41b881d701ee06541d18cc3069a1e8c2738dc5027a191c6c2859d0416000c421887510be21f44098cad106d04f61d181d701ee0654661834d0c8e36142ce820b0522000c432835d1ee617fc42b4003827a06241ff8003148e0f2c1e68d3c85230a4441f886710ba21b44068cad10650a461ff8a8684f30d346388497021a159413c822781c22232100c00500ca04ec26181eb03be3c8c24b810d098e1f3c29e413b8916019426185d5013e1234638834d027615840538df10b1200dc2f7820507c61c6c5b0413b891a00140f684a500ca130c2ea809f18e2121c0f28cc303d6075c1a683a30236346c1cd820105da03dc081822702362ba438f813a844f2e4c2ea80b5089908060f581e50986172c16382e3044e3714783400580ca130c2ea809f05e60bac36285bf058a197c100849705220e5c002814485230ebc148420180ca122c17582c505e6042410083b7052302d4102413785222e9c48240e1826e142a001cbe917962f4c5f58bb101c2000a1b8c0410e56226209eccbf1a621e4409e8e1917dd06565118a2d05320e0c0ca409784ca025c01e8370849b346c683824d189d08060a282210402))) (q (q (ReplayFast.packedGroup 6 0x2e404c84d701ba26e459486268133064401185d500be0cfc26180b90132043416e80f70be20c340e38195865e2ad454a8ac915ca2b8456a83d7173a13cc37286df0e0236ac2a28a971e09064605c805f013204341738eaf059502e602f809905ce0cfc01180b9055e064205cc05f0132008c05c80df8326135c0be81a301bd02e6011805f067e130c04c810d01ee0c341818cab0fde061466f84590dca1b7c37487010d4e386c3758661026e065c0ca835b033e069415f80b905162b3c5628de7127106964238a2f1442176c3614197937627dc48689f11bce28020cac19510fe211c15f80b8832b051c0e08125159e2b1449c8de7144106164ef8aaf154e2ae455a8a1d030a3d1c15f864c830b277c55e89331d2628720b2c2af0ac63ab430e808b07bd0266769809900be0cfc011816500220564178416580be026401184d7067e227410b83f70b39056626b81590b9616fc0c241278a2235e42778aea817320ec431888510e621bc2ed84ef087a385204cc05f067e008c2618ee901320b0c00881df042e071c619859d065a0fdc189839e8133017c19f84c3004602640f58f071b8a009405c8b1d1c8902e627383c30e4a02dc241409980be0cfc261802305e216fc1638dc50342065a02fc67d00bd018e10481db053d017e011812705ce0b9416e8063170e026405c805f04be059c75a80e509b200fc11182b31dca04642c884e105ed02e604c84b901710266031812705ba0b9417380230132017c65580c68133049c17282dd00c602540638491130d018e01181c3024e2bdc07b80630132008c186816519560a5c0d281710aa60654385809b99be0e1422e86df0d4e026c0da8e2c832b0c340318127004603dc65582970aa605c40d28099032a12440038381039222cc47588e911b222e446e85db09e214d415f84410a1907260da808108ce30ba093c063061a008c2f885d503922e1c19b82c30022077c0f5821700ca049c29484b709ae3aec25741278e2a058432b80251b3e17340938b1d0a49049e0938b73065a183c2ce41c9861a018c04c802301ea070c0a6ccab029a0a5a0e1c1670326135c25b847f08a20a2425786c102bd0536655814d11d60724469414d836a070c1388aaf12662a1450e8f4707ae05340408530839f16ec1b741c9838622cc47488c711c6236445c831511b9070e07d800102e202042ba4195892211fc1e040f5897e02e6248819480c7008c0f6855f1e12022c03182e5009a1fbc23481131e2619a400e80b880c707b40118131061a00440e18d030abe17242e384091bd603d405a8063092d070e68185c90b8e157c2048deb01ea0c6a0e0c7111591069647189f715aa073c515409b9166236414d88b8813323b41b08e230132026c11180af003208220c8c53b0ac6064413b41a38b7a24820d0c4e701bd062631c8dd50c2d0616345892082e3244c40c890d112e073c4a041538a9e154428183f2827b0d2c30b4139849631b2078c561071903ae15980608193155c2f981c10b2e1c8c3924097812e3bba014c02907e2070a04bc5c707dd02562ab8c6f004500362bb800d0c29019e26b84b701e20cca032c2170c3900ce0da81748047019c03281ed1a0617047578ced004600cc346406780060c34011806503da3abc6388d030b92157c7338ced1e120d3412180670b5a38a44a888ef163e2a840408c3c80cf07d435e406580ca008c001830d18e10196011834d00060c3404a85630056111c0338064812b008c1a68003061a0c0c51b888d15d228144a880950986019c0e38561163e08045778aa10d661ad4355870105162db46f38ad307aa032204ac003061a28144468023146e0c0c4778097163e080457786b30d6a1aac380828b16da2b4c1ea809501932d0c56f409780060c3444688ef036a25445028023146e0d3418185d50aae03245508081012a2b7c2c482e501d603ec56084870ade025c714813d183d03ae63280eb000103262ab888d11de06d450283030982025456f83ed171212046bb809701a204c46524095839e053407d831915821acc24386ab05162b4a033c1c10bde08742cf4065834a2232011c02300ca17542fb807e80cb008c0f28011066e158c1578277008a079c033849f153e0252011c2c3170e008c03281ed03e1019601185d50bee000c186832f15d1008e0338153004601940c2402385860cdc06480b7027210ac2188189004605c402f41858aae0cdc2fb82830aae000c0d0818502a6019c391848b0e4906160018557030a06863298010830b0cdc2ea85570b12127c001830d00ce03dc5748ac115be2bb42d38db90dca1bd462c853514f5054e0018c7b02a606140c3c2170b39061603382c3066e2e1c2fb8003061a061402f81870446121c15585eb1c6e074c48541879aa607220c2c25f027216520a9c3370baa152404f412d81ce074c063c0c71d69039e0638d8a80cf17dc2ea806700fe114c0338003061a33b4061c02d15d1019e76980c308a60b0c19b815301ce16042bf8e3716e6019a073c2c308a60cdc0a980c300060ec42ce821700cf124400882c3066e2e1c02f8eb509b2046403340c388a60b0c5c385f70baa04b40c281e5055e158c06181fd00221c6c02282230a5a133429381d501cd061619b82c3025a160471b857f08a6000c0d085f7061a2dcc11f865900223c34013805f07b2) (ReplayFast.packedGroup 6 0x7f62af8ca306ea18ca0fbce411d16013c47841f58536332c74941f1865232c20f6c5390db1044e20683a280970454089804b0c9507ae214810483d319740a441e79dfa058a0bdcec3001d057608c820e827b17842f48496815b32e42828522811713241a086a50f5a17040f440239da602b44748003135a079c5768003135a022c517813d1572121c0bd8acd15b211040ae81d70c822b8468184ed13fa008c467415d800604f455c89ad02ba0b6c3518629090e2b3405688e902ba22140da8147024a27f209ec003135a252c05688e9027a07ac0da888483d702b4474815d05b61a8c33a87f915361584260835e827b000c4d6815d03ae19045708f0913fa0dec46d40ad811628bc19d85f70986381c57080ad0b6e18b2056caed011628bc2fb833b0986381c5708ed30fda04f4196814d015904f60f5816d0c5902b600189ad011628bc2fb833b0986381c5708ed3129607640ae830f16ae18b2045ced315da000c4d6815d015a2b8432081630d36386c4a5831113fa3554749822b15d60dbc2ab85bb0116017a056c55f15da252c00189ad062205744fe808b1cce08f40568aeb045e3a4c35986b50d3e1c040b181d71a0613b42dd85410ad604f20f5c61307ed05760018c348053057401441e781f222120f2c42b1cae0fcc651802700361e82097c125078a02c44cc83bf004a04bc39c4195800626ca09cc1950271078e76582c083bf1a7417d81ea809b0134001896a809b013418289c2809b013448c81df06c62962026c1df14b2157c0268a5b03c629742798a610ba20b3c52f8e470ad6124c524884f01fa07945058bab022a079c38c869f0dc607ae16a85ab1565079e45f8247009a296c279853f0b4228ec04083d700021bdc52b41e5845e344c16041e394c2077c52c85771c8d077e284800714c10136530857d14be29842098006802b005402641db9dd60cd20eac07b0abe1eac36a8596838b0c3c35f419d833a0664072811681db03b46cb8c52829b071426181db0bee0cec70381d50cf206e461980790aae027c0a6806116ed07763358596829b155c0a641db838a08f439e8cc30af6155c2cc41d5838a000c0fb41d38726003a0e3c1d9038d073e1a6803683970764580415182a20eea0e4c1d9057208bc6bc8f610e0e1c3c70d869506a60c5a0e3c00312b5070e001830e8383206411788468363001c42d4161802e1dca065c1611d6902c61e083bf0162032a0d2ce271031035e06b87f2819b0ae406641a399ea10520d0cc6906dd067e47580ff1579065e4708c58832b0004125824f18f106460ec89128223044413a4185870625e20acc3830bb236546d486e509961bfc0ac861482e3106c299416587ce161a0acc56b050105362a5859682571a74358812a826f156462b412d83ee07143cd412b85820a14116412785462f82086c08d1405002e1f6800b0476171c31f41098aee1ca2081c38508b903de2ab8e0081eb217c434837f10a5038e36380e281d303f420f40e78a060faa06fc0b10c69037617f832a81b70a340d8405d82d20172064cdfb1d05031e16688fe817301dc03d84b280af117c74f805700ba1ffa056c57709ed02ae54280811265029650c83d7144d028643c83d710c5026e54a8ad507ae2b9204cc239039e072a033c04704c9008e01189e70bb227f2011c5db0bba2b32001c0670006008c5c38354812b18ac14d406780461094001c003004501962b0857716061bc2031c6e10b3d0116159859a8007000c00ec68f1be21ab2008c6ed08e5000e00880031e6a0044001801d002201141618b87040a17dc2ea80630bce2cda031c011008a0b0c4aa864b03da194407b81df003a109c2fb833f0baa019c0ee8194808b00440018011012a3cd4022404d815a01a2022c01d00ce004403181ed03d6019408680450e5218f426d83650b0a3be472a404581ee075c06f818519be116437286df0dea386c022804d026d0196261833f05da3c1c16381591b89018e008801d098617c419f85d505e60bac08481030b7e0b14031868b0342182c0328198812b05944aa4067803a0cfc2ea84c3013d019601e8269043d00760088003012a004400e82c312aa192c0f58651066e019426c871480cb0194008801d0c9607ac0ef8b8700cd02560328011003a192c0f581df05860cdc5c385f70baa12e429e80f50bce399426f40658022000c008801d0c96077c5c3865103d6019406d82c312aa0cdc07385d50c02196439440658022000c79a8065003a0b0c19b80110ca2192c0ef89550192031a032c491092e0194008801d08ca1942032c0110baa0074161864b03be25543288337013e031a00ec0110006073400e405f86960282002c00515c901361c28126808b27dc5728a2b1d26251a00ec1c31e6a03d400e8cab0022013407b805f03ca0cf439080450149017e074829702e2154c04d8184809b007407a8011095218140a6401d802207b402f80ab0abe3c24455804d0b2e044c00e839e80bf07b400880ab08ce3c22008ced30046017c2ea80990586004422584090c01004604c82c3066e2e1c02f80230baa004404a83e9025a3bc409580c6802302641618337170e008c02f85d5002207b40328715017205847bd87290c7a136c17e8f270cb20bda032c0990022019401140b9889e193a04cc023039a017e05c805f0baa130c2e1802300be)) (q (ReplayFast.packedGroup 6 0x2d3c3f88239161a01fa035c09100d6056c6ce838f06ae0f941194145806e1ebc01b80d70d6e1bec07581418fb604ae03087f681d700dc070c06f00e62dac07540cf81c20a6201bc0cf06820e9c01b8003025500de039806d00e217dc2fa86d3006e2c3c0a08b12806f1b4c71985f50bee02446fb814503e2091401b80b7010d0516369807300e22dec324848516fd033e039806d00e2033c36982ff161e2dec6fb84851c89033e001849509261234095833b019e05143bf40cf80de01cc067877b00161e141c18dad0f0601843c740cf82ba067407e8673019e1e9c03087b282bb01b403887470e96345435a82d10f7e0566005874e828b1d343e387a51a2a1acc355829b0f2d050676c8dc6826b37b4369412b813a24b2082c0fb0ce21a7c371810501fe11642d5819d05a904160078e250f0103ee037806d16fa05e407d800e81d712843e68441090e1f5206cc00b0fc5035e68a80d380061e2a067c7e91a29033607e8672819717dc0e740c99c3201a406781988173191c20840b3851604ac35440a981923ce2052c00f03c6023a051c3bf0782009c0a040a180162b52025c0e5167e05f4025408f908e212424a806700c2210400588430006003c0478cab00f220fc42281d903f5023e249884680f3019c76980790ac2155c405881709e2201c24682b7101e17740508f15011d028636f861f087a023e249880c80f3019c769848d101e01e440a881b0bbe124c0ac880c80f33b4c7b7881a80cf002c0d8400980120e8201cc1d909e20ae41178163063a3d84350869b00720b443808e1b0f7e09442a08545145202fc0b78403051a108c0d48e1080c71ce409a8c9907923242030c4d71c92064c030848d092a0de2030c06300c2000c6f4858305420e7c33280d50389018e26b84b70e5218942de8559095d018600181671bd2135c25b86190c3601842de85830b0a12bc4908b830146057c0128be107e9018606c84d7096e186430d85bd052a12bc2158de909ae3a3c39a88ad1241010e047890c8013002434b400f8016209c417882d001e20a4249857d0409003e4168203105a1234249882304022082005c04300c2003c0c9800b079e3a5a007c043096e157c007806303aa12bc26a83ef0cc5002e02184b700c2002c2af84eb09aa0412031c44506d9010e2af8043001e01e4031849303ed018e021848d00f2157c03a404380f2157c0218e970a2a13e40ee40438016003c03080631c8a010c050800309d612fc21c860900f206741bd8d931e0602cc0338983151e2a1422186af01520292059c43904c62b6c55e84430d5e28cc054c2b506c6032a033c3d713422abc35782b713e1010e005800f0006157c2cb859f019a01840318e4509d612fc21c81150ad601e40ce8043016602e453488c3148a25d4033837b015229e2066c55f0a3619ec0f240b9992a324c1e68bc280cf157c28e81e500ce1e1a054c439033a003c05480b905aa1a84368840706c602aa05cc2b713bd02a605487dc816710e442c888910c621e4401882d10de36e41bf80a98dca1f5c35740a191d623741eb88c6812f02844444089860a2802021c07900c6003c030855f03a2145c78484f9008606cc1d2407980c6018424a819d1c8a12441e285090006045403c830f190a320c6438c6303da1c5a03cc0030871018e2af859f0b2e10c405a8118801f0184007819304f637c4005855f0ae1003e030827b0016157c007848d1c8e224421882090b25003e031800f03a605ec24581fc80c7002c0318f0d06c6157c03c8cb303c2024a03cc06300c209ec005855f1e1a13040f5841480c7018413d8df10982002c2af807900c610542d8851306d60a940048d7b06c637241a18c7105d205ac47740638abe018a03cc06104f6002c2af85d10b12018c28940618abe02d42cb889100c210bc5c1406189d2157c2cf8061042e067410c86231c0e07bc005825906c6000c05a80d90b2e22441a1847f1d1e1cd462081db06d21452030c0611a06123424a8f0d016501862af80790f56000c723800b1e1a036415581bb0ba22eac1578d030b7613b418184e70112160c007888d0922122c03040898ad6164c5c186190f1a1fcc3d880d7068a033203ccf0d0abe145c78484fb0c8a0512030cac1136628dc73d8ad28063218c5b2880280171eac0ea8af101d61a0a004c0310012002a014cf0b066900262b084bb07da025c00480a90aa200a403080891aed002e03c800a811f071c4fb40798976158401885f500f2028c255808f0c0616dc6c5408f8bea12ec2b083e500f6057430540798baa39fa018c00b07ca01e431b400b8ac23a6c25d800b0ac200c421b84810ac200c425d85f50c16034c10740318ac200c474d40358ac21662018c5b5006a002c25d8561171a1202005c5610672002c157803104ee09bc04785050b3500c605c856109760ce42fa860b1c0e00c4005820b04c23a6a105c2af0b6e0ce4379856104e614dc0478af30b3502e61f2807b04ba2f82005c4bb0172002c25d85f50672158474384ae8017002c01880a2833b0c0c0ce820b107636bc41e420b833a000c182820a844310e4344419d8606087c6d7800306120c2c4ae403d807a067210fc0031275082e181893b0cbe177c417420989ea2d8c28a42058bbe104c41388210c4a2094655868f04c60eac40f4203892a2072100c5df02b1) (ReplayFast.packedGroup 6 0x2c001800712ee001c046848d139a019c0268f6309262952046c00b094901be55a848d156a12540048b29014a0f02021c55b0b1a0592014c56109820184084865516d23942004ccab0b5e010c00485691d9e0a1a004c5af0bbe179c2f280e700c22f34005804301b6008c07080030bae00240038029070614d428682b7021a38244f3402993ee2b2429082b7064600c2004c0430bbe179c0308bcd001617942d780e701b600244fb8ac91ec600c2004c5af0bbe179c2f280e700c22f34005804301b6008c0708009011a2b3c39f894c8013039c03083c50126010c2ef85e7179a002c2f2802301c216bc06d800906f601bc7b48031043e03f4449843f032100262f885af014e15846f88d730012063413d84dd0c6d00261d985611ae617c42d780a700060d0c00482d9004a3a7401440db8046038400185f112b6265c13180a71da623f406d88a5068601bc1bd8031076630c426582d881b73da44b181f5006101be22b806f0dc9010e2ef85e50046002c07085e700c22f3407380030bae010c4ad8997134e26846ee826313060f5c76988fd0642258c6ca86e50dbe00b43688edd01b5010e76985df0016039c2f380eb13ce010c074c0e9006103ae2ef80610bca008c00580e10bce2f3407388c50d363cec01840e78016018400185df0bca179c2d785f100462abc4c78aa713be2ad42778f1b0d36039c688807f0871039e2ef85e50046018455789df0bce2a9c001898f156a13bc78d869b0d9e24ca070c4ef09e62b9206dc8e3114a236426888b2818f000c2f880c707f100e615b819d1a12100434d84cb0d4e0a4c30c402b805600e206cc02b01b5035e0158e84802700ac00940ad89ba02b2066c47501f200c2061c1010702061202bc48d01260f1402b83791c2e084472484770199015e00180d712ae000c06b80c301262f8402b847b12f9015e38686e70e0e386c769800301ae23e404985cf17c232ac4be826307023a4c4b084930c5a015c4c440d78126030c29a8a8b1da603640ec848d01ad03667698093018614d465580d9127e3d2c48340d98126030c29a8daf060613bc069883505ae124c4ed40c39516000c4ce80c3151627b2061c2b7151636bc1818cab1da6024c56b893d03b22f840618f6081af2044483812f126d034e0ec8dff0ff503362ef870281870e0454640a58bbe197c724857d085a08442ce409d836a235a04bc19d05ad024e039800b000e125456a8491155e122c00189a1158a3b4c4a0803101170764074407395be21ec2468ac70926000c4d18ab1087a06744f982b70bba0494481801080e303f40ef406b80c22ba201bc00b02760cec261802d156a1f9454a809b15aa3a7c6d686e502961b44203807d033206e424b8e3d018500c67698037001621fc001800f1dce0694018806b111220ec27888950d4201be38085a080d732ac44640479ede008a018c0030016206443f888d00c221e40078031021221cc220883b0e7e13bc2298022806300dc01888630006002c0d2880310fe2234030800f1112025c27888e7087621bc1c0849110b100de005887f111a018443c8003001e3b9c7698819034a00dc431806b0aae01ba01bc00300163b4c0d284c3111a003c773875500e21874039833b008e053401b4073911a018443c810910e61104001800b034a21fc0078ee7011e11c415c8163035e008a038c02b0006002c76981a5103221fc0078ee70ea22224016808f038200e40f38359014901ae001800b1da6069440c887f111a018443c800f1dce218c035806f911201b4016808e80db058c7278de680d73b4c40c800b10fe223403088790006003c0848873088201ac5d581ff10760d24011406b911a15dc431800300163b4c0d2887f00c2174c2d785b310de18541b7854d070a053c0a68b5a808f027c0e18b56806f00dc19d84c905660aac0358047009e3dd2035c0e70ab61bbc0968eeb07ce35d201bc2af1c7100a600184c10c22183403085af1afe102c013801b1d8e024c057823f00520d0a015c02b00d600dc001876c806f01ac015874700d600ac01b806f00da06d407c81730ce21a7c183876e80d701ac039874902b201b403887bf05ea1b3a039c06b006e01bc0368071036a067407c825502e619c434f830700161e72035c003006e01ac246810509261dfa01bc0370eba00dc001875b00561d64036807100e60f6c3fd407383b2002c3b1402b80d6124c035806f00e6022c338866f0d3e36ac0158b6b0942110424687c68057000c01580370ec21e0c3e480ff1a221e62045c003005600dc037806d01161d843c18b7d0f91022e001803700de01b4045817701f606d43a6408b80061d6c3af80cd0e8500ae030808b00561e3a045c06101161ecc19c82cf00d600dc09a809d1291022e01b808b00c21daa045c06b09260184037806d0fa2034c35b867516fa022a069cd150117000c3c7406b828200dc3b3806f00da038437e867702ee06d43a9403780de01cc01b84c300d61a446d58e1b0dba022c06b87db0f5e2dac19d87cd0ba6002c04f87e3169e1fc2045c037025501ae01b806b0eea01b4038800b0fc61efc069406b806e04ac01b806b0f860514039806d0fb603ac37c86d10e02022c3f883310fc6101c1c083850ee21eea045c037169e0362035c1450bee00dc767806d00e2024404587e300d61f6c07586f90e02)))) (q (q (ReplayFast.packedGroup 6 0x4c01a803900120f5c0208bcd01f62ca41fe800b000a000c2b585850afa184c4bd87190dc602d472a84390206234c769860501560882020c021006a002c002848b1d421ca40038089004615ac29a87128073018400980210016001401c856b0afa15dc011803507ae25ec38c870908f6016a01cc491000600842cb8563001600142ab803509e2181c24380610026001c018821f007216fc2f2802308f614d43838dab0dba378411580451aba052c6c58041165901162d58441132e143c49c40398042087c0058005000e0e041fe855700c21cec5948013006a0f5c01c801f1a6500e601081c2801b0ff42f8800d009a16ec004825b0d9900362bb81090aae0ff4030800d001200e43108045015900362bb855707fa01842f8828300be00e430b82490019017e2ab83fd00c215dc2dd8d6d0a990136030809900be2ca4026404189e200a4020844100ce244c48682b90bba0252033c44109e20764036873f137501064cb8a211272076403640298082122c003850900ce018408487291d42121c0148013006a15ac011811b0a6a129c3498a8480cf01042458007090e2b04018821f05ae0652020c48b000e142403385f30aae04240358951037a121c053809f012e2b04477801302360654035895101fe356415780f70dca008c37a804080cf00d40eb848b000e022403589510ac606f404f8013055e09bc13b822b00fa019c5f08aa0811300d40038509000601843948ea1090e004c2b580230a6a3b4c014811b094e1d92014c7290b0a0d94014406b83b20652033c4f107ae37841c083ac806b00d457740598a6a001a01ac00304c6022401a88eb1402016455e819f11ea1a8c37380611b72004a02cc00304c6280404480670fe6018424384bf00262b3c220800b00b200144a6873f01c20d5401140678006098c519803511d601840668012806b002c0338a330006098c7738035129a00140ec81630d361a9c01880930062019c519800304c63b9c01a894d000a07640b1869b0d4e130c0dc865500d5024e51987f31c7a01ae567829b1401019e2618059001600b40024065855e15b2026c55d046a15ec0a94043895e004a01dc003135100de1bf8006806b17c403f400595d200c400189a7000a238c4fb803501762b2201ac003134e0014471803113ee0c1c35186750d421c0407c81b500d61ca424384db002605d42b585770afa00ec24d872715c900160e1800300d6001451580e7008e042c01b8ac9013600c403389f7026206da002c5f100fe0c440e6800513ee251c1888031159207d401a8ae4800b01ac188806713ee070c0218ac90bce04240c480050136013468b4043868e251c18880310006269c0fa829b15ca1aa400686b10b76068201ac577006a0aac021806480af158402b40378676130c04985f7012e01643bc848b090e00da07dc6870c32185c01184cb0ad618c2073c55700b900860738495091a03ec0108a3481f7039c24a829d175103ae00583a281cf123424a84e481bf10bc05040dd83b20b6a06dcbd509362fc2063c34117b5013e1d1804f02c213042b481a2815b0184056404d809a031a053c04d11ed029602681f8814301340a8400d809a003204fc04d0b1101fe026807e813b013406e4097809a029a049c04d013d02360268d6880e70134398405d809a2eaa02cc04d0b85015e026860a8077045421c821f0386321201cc5770c29004e00180390026002c4cd401380b2004a01cc01300e6015c046800b0072124c0094039802601cc02b803b0bbe2aac24680fd15862eb401c403b802601cc02b80a48027013403985f1007601fc009403b95be000c4d0805d144e0ae40058ad51282076401d8a8f01260e0404b8f61035a2b6c29a84710045025e00182ac80c70134316405d809a004c005862d15a9016e2488006808f01347b4403b8076289c018804d00e6000c0ce80130be235a44a08047090e2b144d0800b15aa07640b1869b0d4e0a6c4f84047809a01cc00189a1012617c40098aaf006235a44a0800b15aa076404b403b809a004c0948ae715a9004e00980a50026016401840338706001a009c093009a0674009805b006612fc01d80f900162b5402e8063151e158c2e18a2705821a8403986f508f6011a031c05d0ad200cc0398ecf0af10176009800b15aa016c0da803b01f200cc001819d1282076416d86a10d461bd433a8f3f00460174088868f0ae6114c06f83fa80bb2a0c547403b8026000c4d040338026000c4d0806306f6016c001805d00260f140ce8aaf036a39b4038803b04a60adc15e865d0dd2051c33b8033034e05543338e031cd611b424b40638026028402d80130006067402e8aaf022a0e0c0e18c8080b7004c46e405980ae01ca009c48d0026027424981b51196039c7b188ae8027039c24980db00060454246819d00262a8c038865d028e052408e805913c60adc736837b0796018a009c19d0926039c06d80fb00a6016c075865d0dda051c092811f0246276c4578e7b1cee0c8c2d1843d0dbe1ba42d482bb0cee00cc0aa86670cda004c364837d06ce11bc21084ce81f7067424980e701b6052432e80eb81b6067434e8d0905f639dc4ed40e7800612344c9889f036a255c0928493033a262402e831f1c49036e07c80fd119502960058874811b002c4f5406780061482026ce81016a0464217816c800f) (q (ReplayFast.packedGroup 6 0x5c050842f016e0904009817d02fe0064208801b01da061c495810f012a024c5f5401b9a7a2f9c04b8d3e80331044497814300a9005e006802900be002400a834d0092009c03584e90262139c01080810132000c005851f0e36012c10a821d043636242088019002e006c1218ee30b8e010c03e8b5f009e190c00e80a108320134497843501fa288a026c04d1a1e313c68380bf01ad013e1a680cf01da30dc495402980d60204323401580d60204323833b004e13a4273808100de00540328d890051005600680210102139c2748027002a05f40bf815707222e0c2bf8c7b0b3a061c10880510cfd012600680210102139c2748027002a06e4035809909fa106c0298049042a081c3238b830aaa01bc1da80290112027200ac07700f60054009404989fa17cc001802100a612b4052872c804f020404c800b004e37341d1808d0122013c0d540278132002c04083a300ae012401340578132002c04083a30006060c274806b00ae01a41644057830202640058081074605846e3805680d3181c089819a8093012402f40659c1a00a202ec19d000211643748661029201740038c9080bb067400080970291014e01084fd02e1009e06880731d45004e0148012804b01b4029401f8122031c032400d801a000c04c801f022a01ac040800904260674074401f80f2003400f80810135007e041800d00d60204004801f06a20f0200fc1b909ce0034261806b0102007c2de85bf0c8e0efc1e080a300d2009c01280b7129e0894014807d03020174196855704ce08fa041c08100d600340584079813201ac04080a7133101a63238ba7008501562c789d6800b01e40024053851e0012025c0ef000900fe2478004805f17b400240218bc2001200fc65f000900060358005003e1254017821518ee086c63a81bf007e31f413e8c990e360004060824f0f52326c6c68e4d0a3e361200fc005004200fc63e8bc500a6031424a8c990126323c4cc83690f82007c28f8ee1192e0d4464d80d9191500fe002802f091a124c10e8bc51932002c24a80930c8e323c1b483a30ac2083201cc08b119900be0ce8005092a001404c8055005e11fc2468069078100be01780051a6a015404c803f1a76024c5f2871b1d2a00e402d8c25017100be02a80990096320c3228be5005e020a039c40d00e5020e3228be502d200fc2738085189a2e440c7817f0105021605e8aff0c5e18ec04283fd01d5026e5d48e4480ab001404c8069091a01544cc8d3480d3027c0024055800a026401f800b1c2e016c5d4827a8097026400280031dae385c0028c25077d00fe040806b0c8e0014001819d00d2338c3de803f00aa062c24984e70096020e05a801280d3067401f8be5027e13fc7178c82807f001424a800500060674034809b0196320c01f8ce313b21c6c1bb80af189a348c0108493022e3d1408a80e509863344064834106760d3c11e8d2d0106346204dc005184a04c2034c00501aa123424a80690036124c05383be8133124c002408b800a0084001899113c201c405d8870810312540024031803e191c1dd801b06e63624018804280e30114035c48d000901160048aa880830ae415b89bc8073001428c865e806b030c09040318c8e0eec0148025184d00a60148031006a00e404980fb17ad00e66a2849b19ad00d604b809501b500c60188097012a2fd2018cbfb01263522014c0e30c86001c080402381fa01c40f4400d9c2e0016005808b000600244d98023043e0034004800515420114769895100d607240d6803508a602aa011c103000602640028029001200e400688ef15420204022802280530024769895080470764018821f01f2095405688930135003673880030012008c01a821f0062010400289b312a20384006402381ea02642298005043e00c402080290922002401180ab09de033406e40418012065401484911dce0104082806b02c61a8437a80f308a600244a887f5000a00d4015800c820b00e4081c009146d01060148491008215a42628091059103ce002802301562e7a035c00912a201ac002408b892200a202bc4c900ad00a6079800b000a3b4c0018009006202644a8802901162b4a079c0091581026e01181f3006902260798088805300a404d410199b6353c24d8d4c81f72fdc24d8bfa8083002c244804081ef03f405640f580122542043c42b010d02d605a8d3680df01bc036801281bb07646ff80dc8183030405f8c7c80b7016c07a40e9990e03a44cc8c8081d3025464140e7806609fa071cbfd0f122f62070c9b3019b03e447740cb996a04cc67140b59a72126c66840ad81ba37ec0e540ab8046016400240a7892e027e09e865e8137002c0024099801226ca003c3c9000d025e1e68006812b0f1c00340938796001a044c49908a9021e24c808680fb12646e240138966004a037c15b002501b625e801280cf17d4009406180de2ada02fc5f10195016e28480e2809b3494667849b1a4d01161c08006808300a4002401d82721e1c1804009803a0022006c1d9112603741bd86a10b620b4403e812704ad002603080130042002400684871512110476989290006260c0058005195600d42788930801b00840058005000600244c18ed312520764006403980c60012006c02100062a144c1802901d22a22004c00d007200240208b29016a196a020c02100c2) (ReplayFast.packedGroup 4 0x10f4092801900210036004800b13f2003404c800913c10036004851f0002003400a8e7100560dec007890e80572f8415985611ce200fc09b86330ab21ae200ac00900020054007838513ad00560048ed3121d0036000803300b2065c006400f805620f2006c0091079001e019801c800302640058081001a00d41d18007022a3b4c03580090c8e084c00780011922388c04b8bc0801f0264040800b001a0e8c0038115001226141098786801b001c769806b0102130432380f0800f01ac0048081000e1a3c5f08047001a005421a834d0bde037a003c0090016001c031803a800f02640058081074601ac0048435069a003c0588006801f0264004834d086a002c04080350746130c769806b001e004c67280490c0e04c401e8107196d012604c800b010200d4004834d074610d4035800d1726037c2cb402580ce0092021c0990116235201ac0990069008e0da80228063024c635402f806e03f400e4023833a008a015c19d01ed00a60ce80a8804f06740594021833a00aa00ec19d1cd9006e0ce86ae803306744814017833a3662006c02f0019005610e800c8027004c040847f09d201ac273803080273b4c00940078036005404a800717dd00565f580931a85004e00680210102139c274802700d604c40048003009200541a6802900be))) (q (q (ReplayFast.packedGroup 3 0xcc00c801703b2001200cc099011603fc00c401b8012004400d880500122324000802f056e22d200dc0090085005600488e5013204544008011007200544408099022a200400880390746000400cc1b5003616ac02e401581320034000805b006e14040da8023002600c2008c0110ac201ac03a4011802601ac13d87c10c8e0eca007c0990992007a006c001001a0adc007808100b20044073809909de00240698ed312690046008809900e10046007808100b200040068033005200140078081001a0004003c0fd056e001a007c00f0012002c440400f8132002c0308001001a0024005800f00d62b2a007c5db056e) (ReplayFast.packedGroup 2 0x540118019002e130c0358063005600a400881f5004e0d0400f4007801a001c004801a800f0024000800d15c627fc00388868057026402240298132288a011c09910e1007e04c89348037026455d40198132278200bc099157d005604c80608023026450f40058132005400883a30002045400d808b01fe)) (q (ReplayFast.packedGroup 1 0x1400880250a56003c043805f00fd0046003800508a600b4006803300120004020801d01fa222c40d87570042023a006c009000e004c002800108a6) (ReplayFast.packedGroup 0 0x204001800b00d60014004800d000222045658f6313f1001600384530026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24712 : (runProg 6 (evenMask 217) (s24712,get4 s24712 0) p24712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h76 h79 h84 h91 h96 h99 h104 h108 h112 h116 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s24712 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4745 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R (R Z5504 u60 60) u91 91),Z943,Z943⟩,⟨Z1928,Z6885,Z1928,Z1928⟩,(R u126 Z3205 126)⟩,⟨⟨Z267,(R (R Z4893 u63 63) u76 76),Z267,Z267⟩,⟨(R u7 Z1139 7),Z5712,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2232 99),Z7129,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3500⟩,⟨⟨Z461,(R Z5210 u91 91),Z461,Z461⟩,⟨Z1364,(R Z6012 u104 104),Z1364,Z1364⟩,⟨(R u121 Z2548 121),Z7525,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨Z681,Z5369,Z681,Z681⟩,⟨Z1724,(R Z6488 u116 116),Z1724,Z1724⟩,(R u120 Z2858 120),Z4279⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4789 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5557 u60 60),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6909,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3323⟩,⟨⟨(R u7 Z306 7),Z4946,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R Z5752 u60 60) u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7185,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3568⟩,⟨⟨Z499,Z5258,Z499,Z499⟩,⟨Z1475,Z6130,Z1475,Z1475⟩,⟨Z2620,Z7661,Z2620,Z2620⟩,Z3818⟩,⟨⟨(R u7 Z710 7),(R Z5395 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z6656 u104 104),Z1758,Z1758⟩,(R u57 Z2939 57),(R (R Z4364 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4818 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,Z5658,Z1073,Z1073⟩,⟨(R u57 Z2095 57),Z6976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378⟩,⟨⟨(R u7 Z338 7),Z4996,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R (R Z5788 u60 60) u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7266,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3620⟩,⟨⟨Z558,(R Z5290 u60 60),Z558,Z558⟩,⟨(R u126 Z1546 126),Z6272,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7782 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u1 Z823 1),(R Z5444 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6740,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u121 Z2958 121),Z4539⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4854 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,(R Z5679 u63 63),Z1108,Z1108⟩,⟨(R u108 Z2164 108),Z7068,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3439⟩,⟨⟨(R u1 Z398 1),Z5043,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,(R Z5855 u60 60),Z1320,Z1320⟩,⟨Z2441,Z7444,Z2441,Z2441⟩,Z3708⟩,⟨⟨(R Z647 u79 79),Z5332,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6392,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u126 (R u120 Z2812 120) 126),Z4091⟩,⟨⟨(R u84 Z894 84),(R (R Z5472 u63 63) u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,Z6823,Z1897,Z1897⟩,(R u121 Z3046 121),Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4772 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z5522,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1957,Z6889,Z1957,Z1957⟩,(R u126 Z3209 126)⟩,⟨⟨Z286,(R (R Z4899 u60 60) u76 76),Z286,Z286⟩,⟨(R u7 Z1146 7),(R Z5723 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2271 108),Z7137,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3506⟩,⟨⟨Z483,(R Z5216 u91 91),Z483,Z483⟩,⟨(R u32 Z1400 32),Z6032,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2560,(R Z7537 u116 116),Z2560,Z2560⟩,Z3778⟩,⟨⟨Z689,Z5374,Z689,Z689⟩,⟨Z1739,(R Z6516 u104 104),Z1739,Z1739⟩,Z2863,Z4300⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4794 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5565 u63 63),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2018 71),Z6923,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3337⟩,⟨⟨(R u7 Z316 7),(R Z4954 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1212 120),(R Z5760 u63 63),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2334,Z7205,Z2334,Z2334⟩,Z3574⟩,⟨⟨Z515,(R Z5266 u60 60),Z515,Z515⟩,⟨Z1487,Z6172,Z1487,Z1487⟩,⟨(R u99 Z2655 99),Z7733,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3830⟩,⟨⟨(R u7 Z719 7),(R Z5407 u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,(R Z6680 u104 104),Z1762,Z1762⟩,(R u57 Z2946 57),Z4392⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4825 u63 63) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5663,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6993,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R Z5011 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5805 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2394 126),(R (R Z7285 u104 104) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨(R Z572 u44 44),(R Z5302 u63 63),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1594,Z6296,Z1594,Z1594⟩,⟨Z2758,(R Z7809 u104 104),Z2758,Z2758⟩,(R (R Z3991 u76 76) u91 91)⟩,⟨⟨(R u65 Z847 65),(R Z5450 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z6754,Z1831,Z1831⟩,(R u121 Z2962 121),Z4559⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4862 u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1118,(R Z5685 u60 60),Z1118,Z1118⟩,⟨Z2180,Z7076,Z2180,Z2180⟩,Z3446⟩,⟨⟨(R u65 Z422 65),(R Z5049 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R (R Z5862 u60 60) u63 63),Z1331,Z1331⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z7459 u116 116),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3715⟩,⟨⟨Z652,Z5353,Z652,Z652⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6416,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u126 Z2818 126),(R Z4116 u60 60)⟩,⟨⟨(R u84 Z903 84),(R (R Z5480 u63 63) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,Z6850,Z1902,Z1902⟩,(R u121 Z3058 121),Z4695⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4776 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),Z5527,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1972 u104 104),Z6893,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3256⟩,⟨⟨Z293,Z4926,Z293,Z293⟩,⟨(R u71 Z1161 71),(R Z5731 u63 63),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z7150 u116 116),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3527⟩,⟨⟨(R Z487 u76 76),Z5223,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,Z6068,Z1447,Z1447⟩,⟨(R (R Z2585 u54 54) u58 58),Z7599,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨Z696,(R Z5381 u63 63),Z696,Z696⟩,⟨Z1746,(R Z6552 u104 104),Z1746,Z1746⟩,Z2869,(R Z4313 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4801 u76 76) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5580 u63 63),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6940,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3353⟩,⟨⟨(R u71 Z322 71),(R Z4962 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R Z5767 u63 63),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2344,Z7249,Z2344,Z2344⟩,Z3591⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),Z5273,(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91)⟩,⟨Z1497,Z6196,Z1497,Z1497⟩,⟨(R u99 Z2659 99),(R Z7739 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3839⟩,⟨⟨(R u7 Z725 7),(R Z5414 u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1797 99),Z6722,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u121 Z2950 121),(R Z4416 u60 60)⟩⟩,⟨⟨⟨Z87,(R Z4841 u76 76),Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),Z5668,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z7003,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3413⟩,⟨⟨(R u71 Z362 71),Z5017,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1302,(R Z5813 u63 63),Z1302,Z1302⟩,⟨(R Z2427 u63 63),(R Z7357 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3675⟩,⟨⟨Z621,(R (R Z5312 u60 60) u63 63),Z621,Z621⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6328,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,Z2769,(R (R Z4041 u60 60) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5458 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z6762 u116 116),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4587 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4867 u63 63) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R Z5696 u60 60),Z1125,Z1125⟩,⟨(R Z2212 u44 44),Z7085,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3454⟩,⟨⟨(R u65 Z430 65),(R Z5193 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5964,Z1339,Z1339⟩,⟨(R u57 Z2512 57),(R Z7480 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3721⟩,⟨⟨Z663,Z5358,Z663,Z663⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6444 u116 116),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R Z2849 u56 56) u63 63),Z4211⟩,⟨⟨Z908,(R (R Z5486 u60 60) u91 91),Z908,Z908⟩,⟨Z1914,Z6857,Z1914,Z1914⟩,(R u126 (R u121 Z3151 121) 126),(R Z4715 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4782 u60 60) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R Z5540 u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,(R Z6899 u116 116),Z1977,Z1977⟩,(R Z3260 u128 128)⟩,⟨⟨Z297,(R Z4936 u63 63),Z297,Z297⟩,⟨(R u71 Z1169 71),Z5743,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R (R Z7165 u104 104) u116 116),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z491,Z5249,Z491,Z491⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6096 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2610 u116 116),(R Z7647 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3805⟩,⟨⟨Z702,(R Z5389 u63 63),Z702,Z702⟩,⟨Z1754,Z6592,Z1754,Z1754⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4339 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4809 u76 76) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,Z5653,Z1058,Z1058⟩,⟨(R (R Z2055 u48 48) u56 56),Z6951,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3372⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4977 u60 60),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u57 Z1242 57),(R Z5781 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2380 126),Z7259,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3596⟩,⟨⟨Z551,(R Z5283 u60 60),Z551,Z551⟩,⟨(R u126 Z1535 126),Z6232,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),(R Z7760 u104 104),(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,Z3861⟩,⟨⟨(R u112 Z799 112),(R Z5427 u91 91),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u99 Z1808 99),Z6731,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u121 Z2954 121),Z4500⟩⟩,⟨⟨⟨Z141,(R (R Z4847 u60 60) u76 76),Z141,Z141⟩,⟨Z1103,Z5674,Z1103,Z1103⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7043,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨(R u71 Z368 71),(R Z5027 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5830 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 Z2432 112),(R Z7375 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3691⟩,⟨⟨Z632,(R Z5323 u91 91),Z632,Z632⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6368,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u126 Z2803 126),Z4055⟩,⟨⟨Z882,(R Z5464 u91 91),Z882,Z882⟩,⟨Z1885,(R Z6777 u116 116),Z1885,Z1885⟩,(R u57 Z3032 57),Z4631⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4881 u60 60) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5703 u60 60),Z1129,Z1129⟩,⟨(R u108 Z2222 108),Z7107,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3472⟩,⟨⟨Z452,Z5200,Z452,Z452⟩,⟨Z1349,Z5984,Z1349,Z1349⟩,⟨(R u121 Z2541 121),Z7512,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5363,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 Z2854 120),(R Z4251 u63 63)⟩,⟨⟨Z935,(R (R Z5498 u63 63) u91 91),Z935,Z935⟩,⟨Z1922,(R Z6872 u116 116),Z1922,Z1922⟩,(R u126 Z3197 126),(R (R Z4732 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4749 u60 60) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),(R (R Z5505 u63 63) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,Z6886,Z1931,Z1931⟩,(R u126 Z3206 126)⟩,⟨⟨Z268,(R Z4894 u76 76),Z268,Z268⟩,⟨(R u7 Z1141 7),Z5713,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2233 99),(R Z7132 u104 104),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3501⟩,⟨⟨Z472,(R Z5211 u91 91),Z472,Z472⟩,⟨Z1394,Z6020,Z1394,Z1394⟩,⟨(R u121 Z2550 121),(R Z7526 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3757⟩,⟨⟨Z682,(R Z5371 u60 60),Z682,Z682⟩,⟨Z1726,Z6492,Z1726,Z1726⟩,(R u120 Z2859 120),Z4283⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4790 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5558 u63 63),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6911,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325⟩,⟨⟨(R u7 Z308 7),Z4948,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,Z5753,Z1182,Z1182⟩,⟨(R Z2321 u61 61),Z7192,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3569⟩,⟨⟨Z500,Z5259,Z500,Z500⟩,⟨Z1476,Z6136,Z1476,Z1476⟩,⟨(R Z2634 u35 35),(R Z7692 u104 104),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3823⟩,⟨⟨(R u7 Z713 7),(R Z5396 u63 63),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,Z6664,Z1759,Z1759⟩,(R u57 Z2940 57),Z4380⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4820 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,Z5659,Z1074,Z1074⟩,⟨(R u121 Z2112 121),(R Z6980 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3382⟩,⟨⟨(R u7 Z339 7),(R Z5000 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z5790,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7267 u104 104),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3621⟩,⟨⟨Z560,(R Z5291 u63 63),Z560,Z560⟩,⟨(R Z1547 u96 96),(R Z6276 u104 104),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7789 u104 104) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5445 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6742,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u121 Z2959 121),(R Z4547 u60 60)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4857 u60 60) u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1109,Z5681,Z1109,Z1109⟩,⟨(R u108 Z2166 108),Z7072,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3441⟩,⟨⟨(R u65 Z415 65),(R Z5045 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5856 u63 63),Z1322,Z1322⟩,⟨(R Z2453 u79 79),(R Z7448 u104 104),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3710⟩,⟨⟨(R Z649 u79 79),(R Z5338 u60 60),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u32 (R Z1627 u30 30) 32),Z6400,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,(R u126 (R u120 Z2813 120) 126),Z4099⟩,⟨⟨Z897,(R Z5473 u91 91),Z897,Z897⟩,⟨Z1898,Z6839,Z1898,Z1898⟩,(R u121 Z3047 121),(R Z4687 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4773 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z5523,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1960,Z6890,Z1960,Z1960⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z287,(R (R Z4900 u63 63) u76 76),Z287,Z287⟩,⟨(R u7 Z1148 7),(R Z5724 u63 63),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R Z7140 u104 104),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3517⟩,⟨⟨Z484,(R Z5218 u91 91),Z484,Z484⟩,⟨(R u32 Z1406 32),Z6040,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2576,Z7572,Z2576,Z2576⟩,Z3780⟩,⟨⟨Z691,Z5376,Z691,Z691⟩,⟨Z1740,Z6524,Z1740,Z1740⟩,Z2864,(R Z4307 u60 60)⟩⟩,⟨⟨⟨Z35,(R Z4795 u76 76),Z35,Z35⟩,⟨Z1023,(R Z5575 u60 60),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6926,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3339⟩,⟨⟨(R u7 Z317 7),(R Z4955 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5762,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2336,Z7221,Z2336,Z2336⟩,Z3575⟩,⟨⟨Z519,(R Z5267 u63 63),Z519,Z519⟩,⟨Z1490,Z6176,Z1490,Z1490⟩,⟨(R u99 Z2656 99),Z7735,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3833⟩,⟨⟨(R u7 Z720 7),Z5408,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z6688 u104 104),Z1763,Z1763⟩,(R u57 Z2947 57),Z4403⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4838 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5664,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z6995,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3388⟩,⟨⟨(R u7 Z343 7),Z5013,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5806 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,Z7298,Z2401,Z2401⟩,Z3670⟩,⟨⟨Z599,(R Z5305 u60 60),Z599,Z599⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6300,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2761,(R Z7815 u116 116),Z2761,Z2761⟩,(R Z3995 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5452 u60 60) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z6755,Z1834,Z1834⟩,(R u121 Z2963 121),Z4571⟩⟩,⟨⟨⟨Z194,(R Z4863 u76 76),Z194,Z194⟩,⟨Z1119,(R Z5686 u63 63),Z1119,Z1119⟩,⟨Z2187,(R Z7080 u116 116),Z2187,Z2187⟩,Z3447⟩,⟨⟨(R u65 Z424 65),(R Z5052 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5864 u60 60),Z1336,Z1336⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),Z7462,(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3716⟩,⟨⟨Z653,Z5354,Z653,Z653⟩,⟨(R u65 Z1692 65),Z6428,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,(R Z4119 u63 63)⟩,⟨⟨(R u84 Z904 84),(R Z5482 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1903,(R Z6851 u104 104),Z1903,Z1903⟩,(R Z3069 u91 91),(R Z4703 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4778 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),Z5528,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1973 u104 104),Z6895,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3257⟩,⟨⟨Z294,Z4927,Z294,Z294⟩,⟨(R u71 Z1163 71),Z5738,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7158 u104 104),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3531⟩,⟨⟨(R Z488 u76 76),(R Z5233 u60 60),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1461,Z6080,Z1461,Z1461⟩,⟨(R (R Z2586 u54 54) u58 58),Z7634,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3795⟩,⟨⟨Z699,Z5382,Z699,Z699⟩,⟨Z1750,Z6572,Z1750,Z1750⟩,Z2877,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4803 u76 76) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z5582 u60 60),Z1051,Z1051⟩,⟨(R Z2052 u48 48),Z6947,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3355⟩,⟨⟨(R u71 Z325 71),(R (R Z4964 u60 60) u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5775,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2345,Z7251,Z2345,Z2345⟩,Z3593⟩,⟨⟨Z547,(R Z5275 u60 60),Z547,Z547⟩,⟨Z1498,Z6200,Z1498,Z1498⟩,⟨(R Z2661 u116 116),Z7742,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3840⟩,⟨⟨Z758,(R (R Z5417 u60 60) u63 63),Z758,Z758⟩,⟨(R u99 Z1799 99),Z6723,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u121 Z2951 121),(R Z4419 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4843 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5670 u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z7004 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3422⟩,⟨⟨(R u71 Z363 71),(R Z5019 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5816 u60 60) u63 63),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 Z2428 112),Z7362,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3677⟩,⟨⟨Z623,(R Z5315 u91 91),Z623,Z623⟩,⟨(R u32 Z1611 32),(R Z6332 u104 104),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2770,(R (R Z4043 u60 60) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5460 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1859 108),Z6770,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u126 (R u121 Z2997 121) 126),Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4874 u60 60) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5697 u63 63),Z1126,Z1126⟩,⟨(R (R Z2213 u35 35) u44 44),Z7087,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3455⟩,⟨⟨(R u65 Z431 65),Z5196,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,Z5968,Z1340,Z1340⟩,⟨(R u57 Z2518 57),Z7491,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩,⟨⟨(R Z673 u30 30),Z5359,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6448,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2850 u56 56) u63 63),Z4235⟩,⟨⟨Z909,(R (R Z5487 u63 63) u91 91),Z909,Z909⟩,⟨Z1919,(R Z6858 u104 104),Z1919,Z1919⟩,(R u126 (R u121 Z3155 121) 126),(R Z4716 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4783 u63 63) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R Z5541 u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z6900,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3261 u128 128)⟩,⟨⟨Z298,Z4940,Z298,Z298⟩,⟨(R u71 Z1171 71),(R Z5745 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R Z7166 u104 104),Z2310,Z2310⟩,Z3563⟩,⟨⟨(R Z492 u76 76),Z5250,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6100,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2611,Z7652,Z2611,Z2611⟩,Z3806⟩,⟨⟨Z703,Z5391,Z703,Z703⟩,⟨Z1755,(R Z6596 u116 116),Z1755,Z1755⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4811 u60 60) u76 76) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,Z5654,Z1067,Z1067⟩,⟨Z2083,Z6953,Z2083,Z2083⟩,Z3373⟩,⟨⟨Z334,Z4991,Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5782 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2382 126),(R Z7260 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3613⟩,⟨⟨Z552,(R Z5284 u63 63),Z552,Z552⟩,⟨(R u126 Z1536 126),Z6244,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2719,(R (R Z7761 u104 104) u116 116),Z2719,Z2719⟩,Z3866⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z5429 u60 60) u91 91),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6733,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u121 Z2955 121),(R Z4507 u60 60)⟩⟩,⟨⟨⟨Z156,(R (R Z4848 u63 63) u76 76),Z156,Z156⟩,⟨Z1104,Z5675,Z1104,Z1104⟩,⟨(R (R Z2160 u44 44) u58 58),Z7044,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3428⟩,⟨⟨(R Z386 u104 104),(R Z5028 u63 63),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5833 u60 60),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 Z2433 112),(R (R Z7390 u104 104) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3694⟩,⟨⟨Z635,(R (R Z5325 u60 60) u91 91),Z635,Z635⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6370,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u126 Z2806 126),Z4059⟩,⟨⟨(R Z885 u20 20),(R Z5465 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1888,Z6783,Z1888,Z1888⟩,(R u57 Z3033 57),(R Z4643 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4882 u63 63) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5707 u60 60) u63 63),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z7112,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,Z3488⟩,⟨⟨Z453,Z5204,Z453,Z453⟩,⟨Z1351,Z5992,Z1351,Z1351⟩,⟨(R u121 Z2542 121),Z7513,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5364,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,Z6472,Z1712,Z1712⟩,(R u120 Z2855 120),Z4267⟩,⟨⟨(R Z938 u20 20),(R Z5499 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1923,(R Z6875 u104 104),Z1923,Z1923⟩,(R u126 Z3198 126),(R Z4734 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4750 u63 63) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R (R (R Z5508 u60 60) u63 63) u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1937,Z6887,Z1937,Z1937⟩,(R u126 Z3207 126)⟩,⟨⟨Z269,(R (R Z4896 u60 60) u76 76),Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5715 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2234,Z7134,Z2234,Z2234⟩,Z3503⟩,⟨⟨Z473,(R Z5212 u91 91),Z473,Z473⟩,⟨(R u32 Z1395 32),Z6028,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 Z2551 121),Z7530,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨Z683,(R Z5372 u63 63),Z683,Z683⟩,⟨Z1729,Z6500,Z1729,Z1729⟩,(R u120 Z2860 120),Z4291⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4791 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5562,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6912 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326⟩,⟨⟨(R u7 Z314 7),(R Z4950 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5757,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2330,Z7193,Z2330,Z2330⟩,Z3570⟩,⟨⟨Z503,Z5262,Z503,Z503⟩,⟨Z1484,Z6148,Z1484,Z1484⟩,⟨(R u99 Z2651 99),Z7699,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3824⟩,⟨⟨(R u7 Z714 7),Z5404,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,(R Z6668 u116 116),Z1760,Z1760⟩,(R u57 Z2941 57),Z4383⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4822 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z5661 u60 60),Z1075,Z1075⟩,⟨(R u121 Z2115 121),Z6983,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3384⟩,⟨⟨(R u7 Z340 7),Z5008,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5794 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2391 126),(R Z7270 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3632⟩,⟨⟨Z563,Z5298,Z563,Z563⟩,⟨Z1553,Z6284,Z1553,Z1553⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7803 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5446 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z6743 u104 104),Z1818,Z1818⟩,(R u121 Z2960 121),(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4858 u63 63) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1114,Z5682,Z1114,Z1114⟩,⟨(R u108 Z2175 108),Z7073,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3443⟩,⟨⟨(R u65 Z418 65),(R Z5046 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,(R Z5858 u60 60),Z1326,Z1326⟩,⟨(R u112 (R u108 Z2481 108) 112),Z7453,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3712⟩,⟨⟨Z650,(R Z5339 u63 63),Z650,Z650⟩,⟨Z1659,Z6404,Z1659,Z1659⟩,(R u126 Z2815 126),Z4103⟩,⟨⟨(R u84 Z901 84),(R Z5477 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R Z6843 u104 104),Z1899,Z1899⟩,(R u121 Z3055 121),(R Z4688 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4774 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z5524,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1969,Z6891,Z1969,Z1969⟩,Z3254⟩,⟨⟨Z288,(R (R (R Z4903 u60 60) u63 63) u76 76),Z288,Z288⟩,⟨(R u7 Z1149 7),Z5727,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z7146,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3522⟩,⟨⟨Z485,(R (R Z5220 u60 60) u91 91),Z485,Z485⟩,⟨(R u84 Z1435 84),Z6054,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7591,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z692,Z5378,Z692,Z692⟩,⟨Z1741,Z6536,Z1741,Z1741⟩,Z2865,(R Z4308 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4797 u60 60) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5576 u63 63),Z1025,Z1025⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6937,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R Z4956 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),Z5764,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2339,Z7232,Z2339,Z2339⟩,Z3579⟩,⟨⟨(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),Z5268,(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91)⟩,⟨Z1495,Z6184,Z1495,Z1495⟩,⟨Z2657,(R Z7736 u104 104),Z2657,Z2657⟩,Z3835⟩,⟨⟨(R u7 Z722 7),(R Z5410 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,Z6708,Z1764,Z1764⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4408⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4839 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5666,Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z6996 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3390⟩,⟨⟨(R u7 Z344 7),Z5015,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u91 91),(R Z5809 u60 60),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2423 u48 48),Z7337,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3671⟩,⟨⟨Z609,(R Z5308 u60 60),Z609,Z609⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6304,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2766,(R (R Z7835 u104 104) u116 116),Z2766,Z2766⟩,(R Z4011 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5453 u63 63) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,Z6756,Z1837,Z1837⟩,(R u121 Z2964 121),(R Z4583 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,Z5693,Z1123,Z1123⟩,⟨Z2189,Z7083,Z2189,Z2189⟩,Z3449⟩,⟨⟨(R u65 Z427 65),(R Z5053 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R (R Z5868 u60 60) u63 63),Z1337,Z1337⟩,⟨Z2507,(R Z7463 u104 104),Z2507,Z2507⟩,Z3718⟩,⟨⟨Z654,Z5355,Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z6432 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2847 u56 56) u63 63),Z4191⟩,⟨⟨(R u84 Z905 84),(R Z5483 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1905,Z6853,Z1905,Z1905⟩,(R u108 Z3107 108),(R Z4704 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4779 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1004 84),(R Z5530 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1974 u104 104),(R Z6896 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z3258 u128 128)⟩,⟨⟨Z295,Z4933,Z295,Z295⟩,⟨(R u71 Z1165 71),(R Z5741 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z7161 u116 116),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3534⟩,⟨⟨(R Z489 u76 76),Z5247,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1464,(R Z6084 u104 104),Z1464,Z1464⟩,⟨(R Z2607 u116 116),Z7637,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3800⟩,⟨⟨Z700,Z5386,Z700,Z700⟩,⟨Z1751,Z6580,Z1751,Z1751⟩,(R u120 Z2908 120),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4805 u76 76) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R Z5583 u63 63),Z1053,Z1053⟩,⟨(R Z2053 u56 56),Z6949,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3357⟩,⟨⟨(R u71 Z326 71),(R (R Z4965 u63 63) u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5777 u60 60),Z1235,Z1235⟩,⟨Z2346,(R Z7252 u104 104),Z2346,Z2346⟩,Z3594⟩,⟨⟨Z548,(R Z5276 u63 63),Z548,Z548⟩,⟨Z1499,Z6212,Z1499,Z1499⟩,⟨Z2669,(R Z7743 u104 104),Z2669,Z2669⟩,Z3841⟩,⟨⟨(R u32 Z770 32),(R Z5419 u91 91),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u99 Z1803 99),Z6725,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u121 Z2952 121),Z4472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4844 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5671 u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2131,(R Z7007 u116 116),Z2131,Z2131⟩,Z3424⟩,⟨⟨(R u71 Z365 71),(R Z5020 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5826 u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u112 Z2429 112),Z7367,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3679⟩,⟨⟨Z625,(R Z5317 u91 91),Z625,Z625⟩,⟨(R u32 Z1612 32),Z6356,(R u32 Z1612 32),(R u32 Z1612 32)⟩,Z2771,(R (R Z4044 u60 60) u76 76)⟩,⟨⟨Z859,(R (R Z5462 u60 60) u91 91),Z859,Z859⟩,⟨Z1871,Z6771,Z1871,Z1871⟩,(R u126 (R u121 Z2998 121) 126),(R Z4615 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4877 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,Z5698,Z1127,Z1127⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z7090 u104 104),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3456⟩,⟨⟨Z436,Z5197,Z436,Z436⟩,⟨Z1346,Z5972,Z1346,Z1346⟩,⟨(R u121 Z2535 121),Z7502,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3735⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5361 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6456,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u120 Z2852 120),(R Z4247 u60 60)⟩,⟨⟨Z910,(R Z5495 u91 91),Z910,Z910⟩,⟨Z1920,Z6860,Z1920,Z1920⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4729 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4787 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1013 84),(R Z5549 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),Z6901,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318⟩,⟨⟨(R u7 Z302 7),Z4942,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),(R Z5748 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7176,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z493,Z5252,Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z6112,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z7654,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3808⟩,⟨⟨Z704,Z5392,Z704,Z704⟩,⟨Z1756,Z6600,Z1756,Z1756⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4812 u63 63) u76 76) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,Z5655,Z1070,Z1070⟩,⟨(R u57 Z2086 57),Z6973,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375⟩,⟨⟨(R u7 Z335 7),Z4992,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5784 u60 60),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2384 126),Z7262,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3615⟩,⟨⟨Z554,Z5287,Z554,Z554⟩,⟨(R u126 Z1544 126),Z6248,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2735,(R Z7771 u104 104),Z2735,Z2735⟩,Z3868⟩,⟨⟨Z811,(R (R Z5430 u63 63) u91 91),Z811,Z811⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6738,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2956 121),Z4524⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4849 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,Z5676,Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7048 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3433⟩,⟨⟨Z387,(R Z5034 u60 60),Z387,Z387⟩,⟨Z1317,(R Z5834 u63 63),Z1317,Z1317⟩,⟨(R u112 Z2435 112),Z7401,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3696⟩,⟨⟨Z644,(R (R Z5326 u63 63) u91 91),Z644,Z644⟩,⟨(R u32 Z1623 32),Z6380,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u126 Z2807 126),(R Z4063 u91 91)⟩,⟨⟨(R Z887 u20 20),(R Z5469 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,Z6784,Z1893,Z1893⟩,(R u57 Z3034 57),(R Z4644 u60 60)⟩⟩,⟨⟨⟨Z247,(R Z4890 u76 76),Z247,Z247⟩,⟨(R u7 Z1135 7),Z5708,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z7123 u104 104),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3489⟩,⟨⟨Z456,(R Z5206 u60 60),Z456,Z456⟩,⟨Z1358,Z5996,Z1358,Z1358⟩,⟨(R u121 Z2544 121),Z7522,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3741⟩,⟨⟨Z679,Z5365,Z679,Z679⟩,⟨Z1714,(R Z6476 u104 104),Z1714,Z1714⟩,(R u120 Z2856 120),Z4271⟩,⟨⟨(R Z940 u20 20),(R (R Z5501 u60 60) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,(R Z6881 u116 116),Z1924,Z1924⟩,(R u126 Z3199 126),(R Z4739 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4769 u76 76) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),Z5521,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6888,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3208 126)⟩,⟨⟨Z270,(R (R Z4897 u63 63) u76 76),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5716 u63 63),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7135 u116 116),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3505⟩,⟨⟨Z476,(R Z5214 u91 91),Z476,Z476⟩,⟨Z1397,Z6030,Z1397,Z1397⟩,⟨Z2556,Z7531,Z2556,Z2556⟩,Z3775⟩,⟨⟨Z684,Z5373,Z684,Z684⟩,⟨Z1735,Z6512,Z1735,Z1735⟩,Z2862,Z4299⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4793 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5564 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6920,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3331⟩,⟨⟨(R u7 Z315 7),(R Z4951 u63 63),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1209 84),(R Z5759 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2332,Z7196,Z2332,Z2332⟩,Z3572⟩,⟨⟨Z514,Z5263,Z514,Z514⟩,⟨Z1485,(R Z6152 u104 104),Z1485,Z1485⟩,⟨Z2652,Z7702,Z2652,Z2652⟩,Z3825⟩,⟨⟨(R u7 Z716 7),(R Z5406 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,Z6672,Z1761,Z1761⟩,(R u57 Z2945 57),Z4391⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4824 u60 60) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5662 u63 63),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6986,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3385⟩,⟨⟨(R u7 Z341 7),(R Z5010 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R Z5795 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2393 126),(R Z7278 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3633⟩,⟨⟨(R Z569 u44 44),(R Z5301 u60 60),(R Z569 u44 44),(R Z569 u44 44)⟩,⟨(R u32 Z1554 32),Z6292,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2757,(R Z7806 u116 116),Z2757,Z2757⟩,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5448 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z6749,Z1830,Z1830⟩,(R u121 Z2961 121),Z4555⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4860 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1115,Z5683,Z1115,Z1115⟩,⟨(R u108 Z2177 108),Z7074,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3445⟩,⟨⟨(R u65 Z421 65),Z5047,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z5859 u63 63),Z1328,Z1328⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z7456 u104 104),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3713⟩,⟨⟨(R Z651 u79 79),Z5352,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1680 u35 35),Z6412,(R Z1680 u35 35),(R Z1680 u35 35)⟩,(R u126 Z2816 126),(R Z4115 u60 60)⟩,⟨⟨(R u84 Z902 84),(R (R Z5479 u60 60) u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1900,Z6848,Z1900,Z1900⟩,(R u121 Z3056 121),(R Z4691 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4775 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z5526,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1971 u104 104),Z6892,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3255⟩,⟨⟨Z289,Z4925,Z289,Z289⟩,⟨(R u71 Z1158 71),(R Z5730 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2276 108),(R Z7147 u104 104),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3524⟩,⟨⟨Z486,(R (R Z5221 u63 63) u91 91),Z486,Z486⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z6056,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7597,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3783⟩,⟨⟨Z693,(R Z5380 u60 60),Z693,Z693⟩,⟨Z1743,Z6548,Z1743,Z1743⟩,Z2868,(R Z4311 u63 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4798 u63 63) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5579 u60 60),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6938,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3352⟩,⟨⟨(R u71 Z321 71),(R Z4958 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5766 u60 60),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2342,Z7248,Z2342,Z2342⟩,Z3589⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5269,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1496,Z6188,Z1496,Z1496⟩,⟨(R u99 Z2658 99),Z7738,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3837⟩,⟨⟨(R u7 Z723 7),(R Z5413 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1794 99),Z6713,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u121 Z2949 121),(R Z4415 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4840 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5667,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z7001,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3412⟩,⟨⟨(R u71 Z361 71),Z5016,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5812 u60 60),Z1288,Z1288⟩,⟨(R (R Z2425 u48 48) u63 63),Z7344,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3674⟩,⟨⟨Z620,(R Z5309 u63 63),Z620,Z620⟩,⟨(R (R Z1603 u79 79) u96 96),Z6316,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2767,(R (R Z7846 u104 104) u116 116),Z2767,Z2767⟩,(R Z4027 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5454 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6759 u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4584 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4866 u60 60) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,Z5694,Z1124,Z1124⟩,⟨(R (R Z2210 u35 35) u44 44),Z7084,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3451⟩,⟨⟨(R u65 Z428 65),(R (R Z5056 u60 60) u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R (R Z5871 u60 60) u63 63),Z1338,Z1338⟩,⟨(R u57 Z2509 57),Z7476,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨Z657,Z5357,Z657,Z657⟩,⟨(R u65 Z1695 65),Z6440,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2848 u56 56),(R Z4195 u91 91)⟩,⟨⟨(R u84 Z906 84),(R Z5484 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,(R Z6854 u116 116),Z1911,Z1911⟩,(R (R Z3119 u116 116) u128 128),(R Z4707 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4780 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R Z5531 u63 63),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1976 u104 104),Z6898,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z3259 u128 128)⟩,⟨⟨Z296,(R Z4935 u60 60),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5742 u63 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R Z2292 u76 76) 108),(R Z7164 u104 104),(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z3545⟩,⟨⟨(R Z490 u76 76),Z5248,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6092,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2608 u116 116),Z7646,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3801⟩,⟨⟨Z701,(R Z5388 u60 60),Z701,Z701⟩,⟨Z1753,(R Z6584 u104 104),Z1753,Z1753⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4807 u76 76) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1054,(R (R Z5586 u60 60) u63 63),Z1054,Z1054⟩,⟨(R (R Z2054 u48 48) u56 56),Z6950,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3359⟩,⟨⟨(R u71 Z332 71),Z4969,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5778 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z7257,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3595⟩,⟨⟨Z549,Z5277,Z549,Z549⟩,⟨(R u126 Z1533 126),Z6224,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7754 u104 104),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3854⟩,⟨⟨(R Z780 u48 48),(R Z5423 u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u99 Z1805 99),(R Z6726 u104 104),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u121 Z2953 121),Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4845 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5672,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7038,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u71 Z366 71),Z5021,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u58 58),Z5828,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u112 Z2430 112),(R Z7372 u104 104),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3689⟩,⟨⟨Z631,(R Z5319 u91 91),Z631,Z631⟩,⟨(R u32 Z1614 32),Z6362,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4045 u63 63) u76 76)⟩,⟨⟨Z864,(R (R Z5463 u63 63) u91 91),Z864,Z864⟩,⟨Z1879,(R Z6774 u104 104),Z1879,Z1879⟩,Z3018,(R Z4616 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4879 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R Z5700 u60 60),Z1128,Z1128⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z7102 u104 104),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3458⟩,⟨⟨Z440,Z5198,Z440,Z440⟩,⟨Z1347,Z5980,Z1347,Z1347⟩,⟨(R u121 Z2538 121),Z7503,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3737⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5362 u63 63),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 Z2853 120),(R Z4248 u60 60)⟩,⟨⟨Z915,(R (R Z5497 u60 60) u91 91),Z915,Z915⟩,⟨Z1921,(R Z6869 u104 104),Z1921,Z1921⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4731 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4788 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),(R Z5550 u63 63),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),Z6908,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321⟩,⟨⟨(R u7 Z304 7),Z4944,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z5749 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7179,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3566⟩,⟨⟨Z497,(R Z5256 u60 60),Z497,Z497⟩,⟨Z1474,Z6114,Z1474,Z1474⟩,⟨Z2613,(R Z7658 u116 116),Z2613,Z2613⟩,Z3809⟩,⟨⟨(R u7 Z707 7),Z5393,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6628,Z1757,Z1757⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4816 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,Z5657,Z1072,Z1072⟩,⟨(R u57 Z2089 57),Z6974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨(R u7 Z337 7),Z4993,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5785 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7263 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3619⟩,⟨⟨Z557,Z5288,Z557,Z557⟩,⟨(R u126 Z1545 126),Z6260,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7774 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R Z5443 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6739,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2957 121),Z4531⟩⟩,⟨⟨⟨Z163,(R Z4853 u76 76),Z163,Z163⟩,⟨Z1107,(R Z5678 u60 60),Z1107,Z1107⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7059,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3437⟩,⟨⟨(R u1 Z389 1),(R Z5035 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1319,(R (R Z5837 u60 60) u63 63),Z1319,Z1319⟩,⟨Z2439,Z7428,Z2439,Z2439⟩,Z3707⟩,⟨⟨(R Z646 u79 79),Z5328,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z6384 u104 104),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u126 (R u120 Z2809 120) 126),Z4083⟩,⟨⟨(R u84 Z892 84),(R (R Z5471 u60 60) u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1895,Z6796,Z1895,Z1895⟩,(R u121 Z3045 121),(R Z4648 u63 63)⟩⟩,⟨⟨⟨Z259,(R (R Z4892 u60 60) u76 76),Z259,Z259⟩,⟨(R u7 Z1137 7),Z5709,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 Z2230 99),Z7128,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3498⟩,⟨⟨Z459,(R Z5207 u63 63),Z459,Z459⟩,⟨Z1363,Z6008,Z1363,Z1363⟩,⟨(R u121 Z2547 121),Z7523,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩,⟨⟨Z680,Z5367,Z680,Z680⟩,⟨Z1723,Z6484,Z1723,Z1723⟩,(R u120 Z2857 120),Z4275⟩,⟨⟨(R Z942 u20 20),(R (R Z5502 u63 63) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,Z6884,Z1925,Z1925⟩,(R u126 Z3204 126),(R Z4743 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24712 ok24712)
