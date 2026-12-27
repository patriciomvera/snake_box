import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s23737 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 864785690750566444) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 15637815433) (lf 1008916276150272072) (lf 15637815433) (lf 15637815433)) (node (lf 1712335) (lf 1103492972534120516) (lf 1712335) (lf 1712335)) (lf 141303889002688)) (node (node (lf 1204243) (lf 8265006135112823734324) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 8412724223781565628506) (lf 12148170915) (lf 12148170915)) (node (lf 2040021) (lf 936849887629803542) (lf 2040021) (lf 2040021)) (lf 3408193)) (node (node (lf 1319049) (lf 112162400469046) (lf 1319049) (lf 1319049)) (node (lf 69823350956091) (lf 1130534357481406472) (lf 69823350956091) (lf 69823350956091)) (lf 15504007363) (lf 864785695783780396)) (node (node (lf 2617548835) (lf 1117015860944044090) (lf 2617548835) (lf 2617548835)) (node (lf 15503909065) (lf 1130511269347491872) (lf 15503909065) (lf 15503909065)) (lf 679987) (lf 981870486714007580))) (node (node (node (lf 2483134469) (lf 9150503889449974857772) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 8412724216084984234060) (lf 94569476931722) (lf 94569476931722)) (node (lf 123159329751244) (lf 828739306377019400) (lf 123159329751244) (lf 123159329751244)) (lf 3178773)) (node (node (lf 46731190509573) (lf 8265096207105371308084) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 1026943868799320160) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 936849888300892192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3539285)) (node (node (lf 1286173) (lf 9150611981338590085174) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 1130488178797658132) (lf 106115691389105) (lf 106115691389105)) (lf 1099005867796758692) (lf 100064887128118)) (node (node (lf 10773132750418740527108) (lf 8265042170506912530496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1477224663142137864) (lf 1130496976098770982) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 9224480056518695862450) (lf 9150449837458353291292))) (node (node (node (lf 1122437) (lf 9150611975841031946284) (lf 1122437) (lf 1122437)) (node (lf 103915460010125) (lf 8265123246295321624660) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734814781461) (lf 7674593206973476683784) (lf 46734814781461) (lf 46734814781461)) (lf 3178789)) (node (node (lf 14295408773) (lf 126455917625396) (lf 14295408773) (lf 14295408773)) (node (lf 106115288719541) (lf 16643981418) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364451415) (lf 999900284157935664) (lf 69825364451415) (lf 69825364451415)) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 1035933474257109050) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 1130507970141470742) (lf 15235326147) (lf 15235326147)) (lf 136904835916005) (lf 16644137080)) (node (node (lf 125905692565637) (lf 117660629778496) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1130511270018580522) (lf 58829979623499) (lf 58829979623499)) (lf 16712130775) (lf 954848891365916700))) (node (node (node (lf 1433739) (lf 100067638165556) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1117009264277127252) (lf 1450033) (lf 1450033)) (node (lf 1827031) (lf 936849886958714892) (lf 1827031) (lf 1827031)) (lf 3375413)) (node (node (lf 14429905047) (lf 100064014319670) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 1103475376321282056) (lf 16711688377) (lf 16711688377)) (node (lf 193520556703776) (lf 8781695121958818873412) (lf 193520556703776) (lf 193520556703776)) (lf 3473785)) (node (node (lf 1318945) (lf 1008922871206674490) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1130514567479771162) (lf 125908377182403) (lf 125908377182403)) (lf 876621) (lf 8264952078723155656732)) (node (node (lf 11208532105) (lf 1035933475868033088) (lf 11208532105) (lf 11208532105)) (node (lf 5167996997) (lf 1130534360165761072) (lf 5167996997) (lf 5167996997)) (lf 2056413) (lf 1026906485403975708)))) (node (node (node (node (lf 1597573) (lf 94565114003500) (lf 1597573) (lf 1597573)) (node (lf 1044931881714614408) (lf 126457259802696) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14966972619) (lf 1130534361507938372) (lf 14966972619) (lf 14966972619)) (lf 3252619)) (node (node (lf 5570256915) (lf 105565196386356) (lf 5570256915) (lf 5570256915)) (node (lf 819754100241744018) (lf 1008926171754922074) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1117015867253227720) (lf 828753601236353050) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3547567)) (node (node (lf 1269787) (lf 954863185017077814) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 1130491476795719692) (lf 106115691372719) (lf 106115691372719)) (lf 6778806309) (lf 94567328989228)) (node (node (lf 11208532131) (lf 15301640250) (lf 11208532131) (lf 11208532131)) (node (lf 15503909071) (lf 1103503965234642976) (lf 15503909071) (lf 15503909071)) (lf 2007267) (lf 10469457948))) (node (node (node (lf 10000343173) (lf 116559775957036) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 1008918475173527628) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 828744803935240200) (lf 5839167571) (lf 5839167571)) (lf 3211543)) (node (node (lf 10182981046450943836164) (lf 8412697181293080428596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 15033417824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 7231979450987862016036) (lf 14832853205) (lf 14832853205)) (lf 3359067)) (node (node (lf 18143888187405) (lf 1035927978309894198) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 138001058529300) (lf 141300197630113) (lf 141300197630113)) (lf 13208400238713586335782) (lf 1138746)) (node (node (lf 12148056227) (lf 8486421113790339317824) (lf 12148056227) (lf 12148056227)) (node (lf 13490495625) (lf 1130507971215212582) (lf 13490495625) (lf 13490495625)) (lf 2007221) (lf 900805695837372444))) (node (node (node (lf 1400971) (lf 1116987273641803820) (lf 1400971) (lf 1400971)) (node (lf 846771849111306380) (lf 123159530176596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531270608053633044) (lf 1044936277747367944) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309861)) (node (node (lf 117110136348821) (lf 12080627764) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 1130480481410842632) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 1071961177267748926) (lf 123710025195727) (lf 123710025195727)) (lf 3244399)) (node (node (lf 8117414157133615890572) (lf 105561572507706) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161633475) (lf 1130531059885998102) (lf 14161633475) (lf 14161633475)) (lf 15638257865) (lf 8412490002516081475612)) (node (node (lf 161631833481250) (lf 119859653066816) (lf 161631833481250) (lf 161631833481250)) (node (lf 1486246157188956235) (lf 1103509463463952426) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16577650871) (lf 119857237147676))) (node (node (node (lf 1695919) (lf 918833285130829876) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 8412724221582542372950) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761431) (lf 828747003763834900) (lf 1761431) (lf 1761431)) (lf 3522869)) (node (node (lf 1237141) (lf 8265006136212335362102) (lf 1237141) (lf 1237141)) (node (lf 1414164371814629418) (lf 134702523547656) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 17248821457) (lf 3219847)) (node (node (lf 6510092321) (lf 116556688949306) (lf 6510092321) (lf 6510092321)) (node (lf 125907571875973) (lf 1130531060154433562) (lf 125907571875973) (lf 125907571875973)) (lf 630829) (lf 9150395794262824747036)) (node (node (lf 15637815463) (lf 136352327729216) (lf 15637815463) (lf 15637815463)) (node (lf 44535388872717) (lf 138002266783818) (lf 44535388872717) (lf 44535388872717)) (lf 2105533) (lf 85770363551772)))) (node (node (node (node (lf 1335443) (lf 7822284272944942678060) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1130534361910591562) (lf 1712209) (lf 1712209)) (lf 3318163)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 14630600794) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 999900282681540634) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260747)) (node (node (lf 1270064576834265106) (lf 8265123229802647207990) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 105565935485086) (lf 1130500272888872972) (lf 105565935485086) (lf 105565935485086)) (lf 6778560549) (lf 954862086377865268)) (node (node (lf 11476983971) (lf 15435874362) (lf 11476983971) (lf 11476983971)) (node (lf 126458200178888) (lf 1130534359092019232) (lf 126458200178888) (lf 126458200178888)) (lf 2023651) (lf 7527136358968959959068))) (node (node (node (lf 11074117765) (lf 119858310889516) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 126457528238156) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 7674539163777948139528) (lf 14295916739) (lf 14295916739)) (lf 3326231)) (node (node (lf 14295408787) (lf 8412724202890844700724) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 1117018059967381604) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 936849888703545382) (lf 15101304989) (lf 15101304989)) (lf 3539291)) (node (node (lf 1279039888305586188) (lf 136351656640566) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9445602264933595480224) (lf 1103509461987557396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040911015) (lf 112159515033676)) (node (node (lf 12148121765) (lf 8043735284817523802176) (lf 12148121765) (lf 12148121765)) (node (lf 1908937) (lf 1130525563401519142) (lf 1908937) (lf 1908937)) (lf 8121147479) (lf 112160655638556))) (node (node (node (lf 95118293049477) (lf 1116987274044571692) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 8781505937789120135176) (lf 121510330671253) (lf 121510330671253)) (lf 3260711)) (node (node (lf 152835740327954) (lf 954863182198292534) (lf 152835740327954) (lf 152835740327954)) (node (lf 16711622839) (lf 1103466580228128776) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708973726) (lf 1044942878038360132) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391859)) (node (node (lf 14966595743) (lf 981896874993221690) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 1130494776270176282) (lf 46734412161093) (lf 46734412161093)) (lf 1117020816129425608) (lf 774704906270769180)) (node (node (lf 12282290339) (lf 8486511185782886891584) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 138001058758704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 206716307161192) (lf 1008892085552283676))) (node (node (node (lf 401421) (lf 1026919677798334516) (lf 401421) (lf 401421)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 882806691967041556) (lf 1761493) (lf 1761493)) (lf 3359035)) (node (node (lf 12416376969) (lf 105565330604086) (lf 12416376969) (lf 12416376969)) (node (lf 12953559221) (lf 1103492968507588616) (lf 12953559221) (lf 12953559221)) (lf 6913040483) (lf 3408255)) (node (node (lf 15100813471) (lf 14362001466) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 1130496975696117792) (lf 125908377182341) (lf 125908377182341)) (lf 16040902862) (lf 7822239228152575868956)) (node (node (lf 12416589989) (lf 9150503904843137646664) (lf 12416589989) (lf 12416589989)) (node (lf 121510062301325) (lf 138003608961118) (lf 121510062301325) (lf 121510062301325)) (lf 1153058959936684220) (lf 7527082324569524437036)))) (node (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (node (lf 1342130966965346338) (lf 117661435084876) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 123709085573325) (lf 1130531064717836382) (lf 123709085573325) (lf 123709085573325)) (lf 3383707)) (node (node (lf 14161240211) (lf 112162266251316) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 1117012562812010586) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066955) (lf 828755800662294560) (lf 122610245066955) (lf 122610245066955)) (lf 3391829)) (node (node (lf 711654513434574986) (lf 123157516910646) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 1130517865075179532) (lf 35738356162593) (lf 35738356162593)) (lf 1099005867797004484) (lf 12080734260)) (node (node (lf 15235113123) (lf 8456585274) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 1130507971080994852) (lf 44535120437257) (lf 44535120437257)) (lf 2056371) (lf 8412580074508629049372))) (node (node (node (lf 13221798021) (lf 1008900881645305900) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 136353133035596) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 828750301493461000) (lf 14430134419) (lf 14430134419)) (lf 3391773)) (node (node (lf 10537312389) (lf 1026919678201331764) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 15435907174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 7231979454286396899370) (lf 1826911) (lf 1826911)) (lf 3375457)) (node (node (lf 103914386186381) (lf 963875879145439290) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1130491477466808342) (lf 5033730115) (lf 5033730115)) (lf 66527500755045) (lf 15301959780)) (node (node (lf 15369412773) (lf 116561118134336) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 134702523826218) (lf 13490495625) (lf 13490495625)) (lf 8523800631) (lf 8265096193911231774748))) (node (node (node (lf 774704907278172292) (lf 7896026217641687826484) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040452267) (lf 14227947604) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 828753600296828940) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244331)) (node (node (lf 12282159251) (lf 1035927976698921014) (lf 12282159251) (lf 12282159251)) (node (lf 16711622837) (lf 1103472077786349576) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 1071971072872398928) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 12819095703) (lf 112157300195386) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342723) (lf 138001058578458) (lf 112713432342723) (lf 112713432342723)) (lf 7181262891) (lf 7379508363183486566428)) (node (node (lf 15503646887) (lf 125357211287616) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 1103496269726875696) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712016057) (lf 8486529180390187106332))) (node (node (node (lf 663561) (lf 7527136372163099492404) (lf 663561) (lf 663561)) (node (lf 3959873587) (lf 14362165334) (lf 3959873587) (lf 3959873587)) (node (lf 2040023) (lf 7674728321559367811092) (lf 2040023) (lf 2040023)) (lf 3522875)) (node (node (lf 1319061) (lf 900819989488533558) (lf 1319061) (lf 1319061)) (node (lf 12685058205) (lf 1103503963624030216) (lf 12685058205) (lf 12685058205)) (lf 6913024035) (lf 774704907143184412)) (node (node (lf 123708011454621) (lf 1117012562409111610) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 138001058627616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407076245678) (lf 819740902544556060)) (node (node (lf 15637880997) (lf 117661166649416) (lf 15637880997) (lf 15637880997)) (node (lf 990906280989769868) (lf 1130517868430622782) (lf 990906280989769868) (lf 990906280989769868)) (lf 1720444884563509310) (lf 810742499382820908))))) (node (node (node (node (node (lf 1138821) (lf 918828887084318764) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 8486529204579442917448) (lf 15637880969) (lf 15637880969)) (node (lf 14966989007) (lf 1103496271069052996) (lf 14966989007) (lf 14966989007)) (lf 3187075)) (node (node (lf 1543675923) (lf 8412580087702768582708) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1008926170412744794) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 1071957876451164182) (lf 1843401) (lf 1843401)) (lf 3440961)) (node (node (lf 1515681) (lf 918834387998048310) (lf 1515681) (lf 1515681)) (node (lf 69823350956087) (lf 1130484879725854732) (lf 69823350956087) (lf 69823350956087)) (lf 15504007331) (lf 918828891312324652)) (node (node (lf 2885984291) (lf 123153758814266) (lf 2885984291) (lf 2885984291)) (node (lf 14430101699) (lf 1130514567882424352) (lf 14430101699) (lf 14430101699)) (lf 1666396739890462770) (lf 1008892084880883740))) (node (node (node (lf 2483200005) (lf 918828890439909420) (lf 2483200005) (lf 2483200005)) (node (lf 95668988559498) (lf 1008918473831350348) (lf 95668988559498) (lf 95668988559498)) (node (lf 123159329751240) (lf 828743704423596040) (lf 123159329751240) (lf 123159329751240)) (lf 3195157)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239992635415) (lf 126458870415456) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 7674728328156437577760) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359063)) (node (node (lf 18143888236565) (lf 1026920779055136822) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 1130491477332590612) (lf 106115691389089) (lf 106115691389089)) (lf 1892455) (lf 112159514787898)) (node (node (lf 10773348923200854310916) (lf 109964048269376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101532530700077006856) (lf 1130500274633703462) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2040053) (lf 864776898818342940))) (node (node (node (lf 1646729) (lf 1026915281496997932) (lf 1646729) (lf 1646729)) (node (lf 846773498580123812) (lf 119860995244116) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 186922681647172) (lf 882806691161735176) (lf 186922681647172) (lf 186922681647172)) (lf 3195173)) (node (node (lf 14295670933) (lf 12080463924) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 1032298) (lf 12416639157) (lf 12416639157)) (node (lf 1576312652513886294) (lf 936853188446388286) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3506533)) (node (node (lf 8117414157133615939732) (lf 105560230330426) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 1130514567211335702) (lf 1663171) (lf 1663171)) (lf 128108608659657) (lf 7527046286976412385308)) (node (node (lf 125906229436549) (lf 8265123235300205346880) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 1130514568553513002) (lf 58829979607107) (lf 58829979607107)) (lf 16712130743) (lf 117658213859356))) (node (node (node (lf 1695883) (lf 9150404814656219037748) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 8412697199984778100822) (lf 4362477613) (lf 4362477613)) (node (lf 16577716439) (lf 999900281742016524) (lf 16577716439) (lf 16577716439)) (lf 3391797)) (node (node (lf 118209782145171) (lf 7527136373262611120182) (lf 118209782145171) (lf 118209782145171)) (node (lf 2039993) (lf 1130496974085505032) (lf 2039993) (lf 2039993)) (lf 15101321425) (lf 3506553)) (node (node (lf 4362346525) (lf 1026937269984591930) (lf 4362346525) (lf 4362346525)) (node (lf 117111747322053) (lf 1130517866014703642) (lf 117111747322053) (lf 117111747322053)) (lf 876589) (lf 8412526031313100505116)) (node (node (lf 15637733541) (lf 12885770304) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 134702926594110) (lf 42336231399437) (lf 42336231399437)) (lf 2056381) (lf 126454307012636)))) (node (node (node (node (lf 1204363) (lf 11543199788) (lf 1204363) (lf 1204363)) (node (lf 1044936279761125512) (lf 13422641224) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1827023) (lf 1130517869235929162) (lf 1827023) (lf 1827023)) (lf 3260675)) (node (node (lf 10134659219) (lf 9150449850652492824628) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 828755800259641370) (lf 1794139) (lf 1794139)) (lf 3457353)) (node (node (lf 50031738724379) (lf 8265105215404137693238) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372703) (lf 1130493675819008012) (lf 106115691372703) (lf 106115691372703)) (lf 7047258181) (lf 11543863340)) (node (node (lf 11476967587) (lf 1117018059967332410) (lf 11476967587) (lf 11476967587)) (node (lf 117661570236610) (lf 1130525562998865952) (lf 117661570236610) (lf 117661570236610)) (lf 2007251) (lf 1116978477548388380))) (node (node (node (lf 11074084997) (lf 954857687458938924) (lf 11074084997) (lf 11074084997)) (node (lf 3288703019) (lf 125358016593996) (lf 3288703019) (lf 3288703019)) (node (lf 6107603027) (lf 7674521149379438624776) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 10182981059645083369476) (lf 8486484157588052852788) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 1117015861346893920) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853197) (lf 8781505953182282924068) (lf 14832853197) (lf 14832853197)) (lf 3391835)) (node (node (lf 1279039888305635348) (lf 12214681654) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7121298999747529801888) (lf 1130507970007253012) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040927463) (lf 9329164346)) (node (node (lf 15369281699) (lf 918839884214009920) (lf 15369281699) (lf 15369281699)) (node (lf 1712329) (lf 1103489671985922086) (lf 1712329) (lf 1712329)) (lf 2023543) (lf 7896125283639350624284))) (node (node (node (lf 1663115) (lf 94566456573996) (lf 1663115) (lf 1663115)) (node (lf 846773498580074636) (lf 9150593983432754987092) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 186922681532436) (lf 1071957875511640072) (lf 186922681532436) (lf 186922681532436)) (lf 3162407)) (node (node (lf 117110136283269) (lf 1116991672091082804) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 1103463281693196296) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245099727) (lf 909834889216999492) (lf 122610245099727) (lf 122610245099727)) (lf 3285391)) (node (node (lf 10805829787) (lf 13422362682) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 1130534358420930582) (lf 15235375299) (lf 15235375299)) (lf 16712016101) (lf 8486276978811053899804)) (node (node (lf 161635054706722) (lf 9150566950839874437184) (lf 161635054706722) (lf 161635054706722)) (node (lf 120410416455883) (lf 1130531061228175402) (lf 120410416455883) (lf 120410416455883)) (lf 1117028512710705334) (lf 981870489130188828))) (node (node (node (lf 113261375897738) (lf 954862082686664756) (lf 113261375897738) (lf 113261375897738)) (node (lf 12953460911) (lf 123159664394326) (lf 12953460911) (lf 12953460911)) (node (lf 14967038103) (lf 828750302298767380) (lf 14967038103) (lf 14967038103)) (lf 3359031)) (node (node (lf 10805764233) (lf 8412580088802280210486) (lf 10805764233) (lf 10805764233)) (node (lf 1414164371814629402) (lf 138001058430984) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15101206689) (lf 3416479)) (node (node (lf 10805829789) (lf 981902372551442490) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 1130534358689366042) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 810733703289798684)) (node (node (lf 12416508041) (lf 12885934144) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 134704134553680) (lf 114912724082829) (lf 114912724082829)) (lf 2007261) (lf 136349911810076)))) (node (node (node (node (lf 1597587) (lf 8265006130714777223212) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 9150539935839179931724) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 1130525566220091472) (lf 53331750395977) (lf 53331750395977)) (lf 3449251)) (node (node (lf 12013723795) (lf 7896125296833490157620) (lf 12013723795) (lf 12013723795)) (node (lf 169328347742228) (lf 119855224012890) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275482) (lf 828752502127362080) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293515)) (node (node (lf 120407194837147) (lf 8486484158687564480566) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 138001058463756) (lf 864796144030826654) (lf 864796144030826654)) (lf 13134550210374361710628) (lf 981883684142137396)) (node (node (lf 12013854883) (lf 126452293746746) (lf 12013854883) (lf 12013854883)) (node (lf 126458200178882) (lf 1130496975964553252) (lf 126458200178882) (lf 126458200178882)) (lf 2023635) (lf 7822284264148849655836))) (node (node (node (lf 13221601413) (lf 9150566939844758159404) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 1035940072937799756) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 6051252706886319079432) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642841239) (lf 125352782151780) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804045) (lf 999900283486847014) (lf 14832804045) (lf 14832804045)) (lf 3244383)) (node (node (lf 88521223397517) (lf 12214845494) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933327044768) (lf 1130531059751780372) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16577781927) (lf 13691347020)) (node (node (lf 11611185285) (lf 8265096213702441074752) (lf 11611185285) (lf 11611185285)) (node (lf 1646729) (lf 1103509463195516966) (lf 1646729) (lf 1646729)) (lf 8121147447) (lf 9150503880653881835548))) (node (node (node (lf 112710479093893) (lf 819754092120686644) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 9150611997831264501844) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 828743704692031500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309863)) (node (node (lf 152837887811602) (lf 981884780365168694) (lf 152837887811602) (lf 152837887811602)) (node (lf 12953526453) (lf 1130488177992351752) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708908190) (lf 936859785516154954) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424627)) (node (node (lf 10671579287) (lf 1008918473160097850) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 1130496975293464602) (lf 55530505183301) (lf 55530505183301)) (lf 7449960523) (lf 6715425576528734748700)) (node (node (lf 15503515811) (lf 123158187999296) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 1130507971886301232) (lf 927853687049044106) (lf 927853687049044106)) (lf 25233924214) (lf 123155772080156))) (node (node (node (lf 663565) (lf 12080070708) (lf 663565) (lf 663565)) (node (lf 3691421747) (lf 1026938371241181270) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 936849887495585812) (lf 1843415) (lf 1843415)) (lf 3391803)) (node (node (lf 1237129) (lf 9150449851752004452406) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 1130514566271811592) (lf 12953559213) (lf 12953559213)) (lf 7181475939) (lf 3441023)) (node (node (lf 123708011454623) (lf 1008926169741606970) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167502018) (lf 1103478676466827296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040902830) (lf 8264961085922410414108)) (node (node (lf 11879620745) (lf 8265096218100487585864) (lf 11879620745) (lf 11879620745)) (node (lf 121509793800333) (lf 134705745166440) (lf 121509793800333) (lf 121509793800333)) (lf 69826438225983) (lf 8412526040109193527340)))) (node (node (node (node (lf 1409359877) (lf 109962706092076) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 8265123241897275113548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085556937) (lf 1130534363252768862) (lf 123709085556937) (lf 123709085556937)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 9150503893848021368884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1026943867457142880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 828759099197227040) (lf 120410684874907) (lf 120410684874907)) (lf 3424597)) (node (node (lf 981871590655615114) (lf 9150593966940080570422) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028272) (lf 1130525561656688652) (lf 175926223028272) (lf 175926223028272)) (lf 1099005867797004452) (lf 100064886734902)) (node (node (lf 8338730055520019054755) (lf 16643981370) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 1103489671851704356) (lf 57729259970569) (lf 57729259970569)) (lf 1859795) (lf 8486367050803601473564))) (node (node (node (lf 7231862348606289805445) (lf 123156845821996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 13691240524) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 7010483398720960593928) (lf 14698569923) (lf 14698569923)) (lf 3440925)) (node (node (lf 12147990677) (lf 125356405981236) (lf 12147990677) (lf 12147990677)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 7674701312056231444522) (lf 53332690034775) (lf 53332690034775)) (lf 3408225)) (node (node (lf 121506572230797) (lf 981890277923356730) (lf 121506572230797) (lf 121506572230797)) (node (lf 1614019) (lf 1130496975025029142) (lf 1614019) (lf 1614019)) (lf 57731273498697) (lf 15436177510)) (node (node (lf 15369281669) (lf 9150539929242110165056) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 138001058709546) (lf 14027399305) (lf 14027399305)) (lf 7986798679) (lf 8486457122796149047324))) (node (node (node (lf 918820095354028164) (lf 8043600170231632674868) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12819226791) (lf 116556689129556) (lf 12819226791) (lf 12819226791)) (node (lf 1540295949585891350) (lf 7674638245168773726220) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3260715)) (node (node (lf 14429642899) (lf 100062672142390) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 1130493675550572552) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 1071978769453793374) (lf 53332689952801) (lf 53332689952801)) (lf 3408249)) (node (node (lf 14966579351) (lf 13690830906) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 1130507970409906202) (lf 125907571876035) (lf 125907571876035)) (lf 61030076801067) (lf 7527082315773431414812)) (node (node (lf 1035927981531652258) (lf 9150611986836148224064) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 1130517867491098672) (lf 1679437) (lf 1679437)) (lf 9445854497302812360888) (lf 1026906484061798428))) (node (node (node (lf 401441) (lf 7822284277342989189172) (lf 401441) (lf 401441)) (node (lf 3959840803) (lf 136353804124246) (lf 3959840803) (lf 3959840803)) (node (lf 15101239497) (lf 8560226080294565445652) (lf 15101239497) (lf 15101239497)) (lf 3244351)) (node (node (lf 1220745) (lf 8043699250522946633782) (lf 1220745) (lf 1220745)) (node (lf 12684992669) (lf 1130525561388253192) (lf 12684992669) (lf 12684992669)) (lf 15504023779) (lf 810733704162213916)) (node (node (lf 15101075617) (lf 119855223881786) (lf 15101075617) (lf 15101075617)) (node (lf 8412670172896167501956) (lf 1103486373048336416) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 974931) (lf 864776894657544220)) (node (node (lf 15637717129) (lf 119860189937736) (lf 15637717129) (lf 15637717129)) (node (lf 990904631520952460) (lf 1130525565012131902) (lf 990904631520952460) (lf 990904631520952460)) (lf 17249018081) (lf 8264961094718503436332))))) (node (node (node (node (node (lf 1204357) (lf 954857684640153644) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 125357748158536) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040730831) (lf 1103509465208782916) (lf 16040730831) (lf 16040730831)) (lf 3195139)) (node (node (lf 1812111379) (lf 8486367063997741006900) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 123159932829786) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 828750302701420570) (lf 2040033) (lf 2040033)) (lf 3506497)) (node (node (lf 1515657) (lf 8265096208204882935862) (lf 1515657) (lf 1515657)) (node (lf 69823216705591) (lf 1130485979237498892) (lf 69823216705591) (lf 69823216705591)) (lf 1876069) (lf 981879286095626284)) (node (node (lf 6644080675) (lf 1035953265466703930) (lf 6644080675) (lf 6644080675)) (node (lf 15503843523) (lf 1103496268653133856) (lf 15503843523) (lf 15503843523)) (lf 2023669) (lf 1026906483658801180))) (node (node (node (lf 4630814725) (lf 8412670155297269645356) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 123159329734856) (lf 7674512142180183867400) (lf 123159329734856) (lf 123159329734856)) (lf 3277077)) (node (node (lf 46732801122309) (lf 954862085505450036) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 15033253984) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 936849888569327652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424599)) (node (node (lf 18143888236557) (lf 1035927976967716918) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 1130500273425743892) (lf 106115691323553) (lf 106115691323553)) (lf 61029942616103) (lf 119856096297018)) (node (node (lf 10773348927599370608644) (lf 7822338327135587500096) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14027399365) (lf 134702523793446) (lf 14027399365) (lf 14027399365)) (lf 2007269) (lf 8265042150715703230492))) (node (node (node (lf 1155211) (lf 126455380754476) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 9150566961834990714964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647124) (lf 936849886690279432) (lf 186922681647124) (lf 186922681647124)) (lf 3227941)) (node (node (lf 99516339626117) (lf 98964503085108) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 136347898544234) (lf 12416639157) (lf 12416639157)) (node (lf 1576329145188302934) (lf 999903583229689918) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3539301)) (node (node (lf 8117414157133615939724) (lf 12885426234) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 1130517865746268182) (lf 1728707) (lf 1728707)) (lf 15638257893) (lf 8043555121041219354652)) (node (node (lf 8412526040113556504708) (lf 8412697187890150195264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486237360156401730) (lf 1130517867088445482) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 16577781975) (lf 8265123215508996046876))) (node (node (node (lf 1433759) (lf 819754096684089396) (lf 1433759) (lf 1433759)) (node (lf 167130062790700) (lf 119861129461846) (lf 167130062790700) (lf 167130062790700)) (node (lf 14967038103) (lf 1044936278015803404) (lf 14967038103) (lf 14967038103)) (lf 3424565)) (node (node (lf 963870386419851410) (lf 7822284278442500816950) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 34638576115755) (lf 1103478674856214536) (lf 34638576115755) (lf 34638576115755)) (lf 123710025113761) (lf 3539321)) (node (node (lf 6509830173) (lf 14227767354) (lf 6509830173) (lf 6509830173)) (node (lf 125907840344261) (lf 1130525562596212762) (lf 125907840344261) (lf 125907840344261)) (lf 827469) (lf 8486313007608072929308)) (node (node (lf 12416589991) (lf 1116998268758081600) (lf 12416589991) (lf 12416589991)) (node (lf 5167996941) (lf 138001461477438) (lf 5167996941) (lf 5167996941)) (lf 2105589) (lf 1035913684658733084)))) (node (node (node (node (lf 1335435) (lf 94566456180780) (lf 1335435) (lf 1335435)) (node (lf 1044936280432230536) (lf 136352864600136) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1958095) (lf 1130525565817438282) (lf 1958095) (lf 1958095)) (lf 3285391)) (node (node (lf 10403094675) (lf 864790092957876276) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 1026940570264436826) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909905947) (lf 882806692369694746) (lf 52232909905947) (lf 52232909905947)) (lf 3490121)) (node (node (lf 1270046982634954770) (lf 117659958689846) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 105565935550638) (lf 1130494775330652172) (lf 105565935550638) (lf 105565935550638)) (lf 7047258149) (lf 94567329153068)) (node (node (lf 12013838499) (lf 125352782102586) (lf 12013838499) (lf 12013838499)) (node (lf 126457663258818) (lf 1103509462792863776) (lf 126457663258818) (lf 126457663258818)) (lf 2007219) (lf 85770363158556))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 9150611993433217990732) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 5903651732698609958920) (lf 6107619411) (lf 6107619411)) (lf 3277079)) (node (node (lf 10537312403) (lf 119858847760436) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 126459138850916) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 882806693175001126) (lf 14832853149) (lf 14832853149)) (lf 3440987)) (node (node (lf 1279039888305635340) (lf 1116992771199942710) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9445602264933595545776) (lf 1103489670777962516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15638257831) (lf 13422911560)) (node (node (lf 125905692565667) (lf 112163071557696) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 1130514568285077542) (lf 15638077641) (lf 15638077641)) (lf 8523817079) (lf 8265060165114212745244))) (node (node (node (lf 1155085) (lf 136350985551916) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 1008922873220038740) (lf 11879702699) (lf 11879702699)) (node (lf 14295916693) (lf 7231979435594699227144) (lf 14295916693) (lf 14295916693)) (lf 3211559)) (node (node (lf 7822230220957683957892) (lf 864791188308705334) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515703) (lf 1103464381204840456) (lf 1515703) (lf 1515703)) (node (lf 122610245099679) (lf 936856486981271620) (lf 122610245099679) (lf 122610245099679)) (lf 3482023)) (node (node (lf 10805829783) (lf 954875276826345530) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 1130491477735243802) (lf 1613893) (lf 1613893)) (lf 15638241481) (lf 774704904928591900)) (node (node (lf 161635054829607) (lf 981890280339488832) (lf 161635054829607) (lf 161635054829607)) (node (lf 120410282221763) (lf 1130534359763107882) (lf 120410282221763) (lf 120410282221763)) (lf 2039929) (lf 8412724189696705167388))) (node (node (node (lf 106505) (lf 981883680853540916) (lf 106505) (lf 106505)) (node (lf 12953460909) (lf 9150593984532266614870) (lf 12953460909) (lf 12953460909)) (node (lf 14430150857) (lf 828753600833699860) (lf 14430150857) (lf 14430150857)) (lf 3424567)) (node (node (lf 12416458903) (lf 8486367065097252634678) (lf 12416458903) (lf 12416458903)) (node (lf 1414164371814563866) (lf 1130507969201946632) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9445746397716005126304) (lf 3359103)) (node (node (lf 106113677910173) (lf 1026938369496236090) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 1130493677161185312) (lf 117111747289221) (lf 117111747289221)) (lf 69826438324327) (lf 819740897981153308)) (node (node (lf 15637880999) (lf 1116998269160849472) (lf 15637880999) (lf 15637880999)) (node (lf 112713566560397) (lf 138002669437008) (lf 112713566560397) (lf 112713566560397)) (lf 2007229) (lf 10470015004)))) (node (node (node (node (lf 1597603) (lf 8412580083304722071596) (lf 1597603) (lf 1597603)) (node (lf 1342104577746755618) (lf 954875279644983372) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6510223433) (lf 1103509466014089296) (lf 6510223433) (lf 6510223433)) (lf 3514795)) (node (node (lf 14161207443) (lf 8265060178308352278580) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 136354072559706) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 828753601639006240) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342667)) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015575691422) (lf 1130507969470382092) (lf 105015575691422) (lf 105015575691422)) (lf 128108474425541) (lf 1008905281906409524)) (node (node (lf 15235080355) (lf 868410) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1130500274499485732) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 8043645193033766928412))) (node (node (node (lf 11074183301) (lf 981879285223211052) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 13691076684) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698602707) (lf 6125039683181291503624) (lf 14698602707) (lf 14698602707)) (lf 3277083)) (node (node (lf 117108525670547) (lf 9150593965840568942644) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 136354743648356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 7231979452087373643814) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 103914654638235) (lf 1116992771602710582) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602263833815416992) (lf 1130534358286712852) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 9076870068535266394278) (lf 119856096428122)) (node (node (lf 15369347237) (lf 8412670166292385923136) (lf 15369347237) (lf 15369347237)) (node (lf 14027399365) (lf 1130534359494672422) (lf 14027399365) (lf 14027399365)) (lf 8523800679) (lf 918820094346887196))) (node (node (node (lf 112711552835717) (lf 7084369478396991160372) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 1026937271729553492) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 828747003226963980) (lf 1761367) (lf 1761367)) (lf 3162411)) (node (node (lf 1252047979033059346) (lf 1008906378532044854) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953526453) (lf 1103469878763061256) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926440472734) (lf 999913478834339920) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3506547)) (node (node (lf 12819095707) (lf 1026932871938015290) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1130500273828397082) (lf 55531042054213) (lf 55531042054213)) (lf 7449960491) (lf 810733698726395932)) (node (node (lf 12282355879) (lf 9150593972437638709312) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300426) (lf 1130511270421233712) (lf 981897982156300426) (lf 981897982156300426)) (lf 25233924200) (lf 9150593952646429409308))) (node (node (node (lf 270345) (lf 1116991671687921716) (lf 270345) (lf 270345)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (node (lf 16711868617) (lf 1044936278552674324) (lf 16711868617) (lf 16711868617)) (lf 3440955)) (node (node (lf 1515671) (lf 864791192469504054) (lf 1515671) (lf 1515671)) (node (lf 12953559197) (lf 1103496267042521096) (lf 12953559197) (lf 12953559197)) (lf 7181492323) (lf 3506559)) (node (node (lf 12953329821) (lf 119853881704506) (lf 12953329821) (lf 12953329821)) (node (lf 7822338331541218279556) (lf 1130500274231050272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040706222) (lf 8412535038512355262492)) (node (node (lf 15637815461) (lf 116561655005256) (lf 15637815461) (lf 15637815461)) (node (lf 990906280989769924) (lf 138004682702958) (lf 990906280989769924) (lf 990906280989769924)) (lf 1720444884563640414) (lf 810742498040643628)))) (node (node (node (node (lf 2483101701) (lf 8265060173910305767468) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 119860458373196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322191048) (lf 1103512766159634536) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 1220629) (lf 918833288486420532) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 125359358771296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675210) (lf 855785095008075808) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473749)) (node (node (lf 981870491076804746) (lf 1026920777712959542) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926223028256) (lf 1103509461450686476) (lf 175926223028256) (lf 175926223028256)) (lf 9003056068993060733092) (lf 918834388870463542)) (node (node (lf 1351717) (lf 136347898544186) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 1103509463061299236) (lf 57729796874249) (lf 57729796874249)) (lf 1859763) (lf 864776897476165660))) (node (node (node (lf 1122313) (lf 1008900882987483180) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1117004866230616140) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 828752500516749320) (lf 14698569875) (lf 14698569875)) (lf 3490077)) (node (node (lf 14295474325) (lf 9150611980239078457396) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 15436071014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 8781505956480817807402) (lf 69825498701915) (lf 69825498701915)) (lf 3440993)) (node (node (lf 103914654638221) (lf 1008911876090232890) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 1130500273559961622) (lf 13624713411) (lf 13624713411)) (lf 66527500755017) (lf 1138794)) (node (node (lf 99517413499013) (lf 954868682575216704) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1130507971483648042) (lf 1663051) (lf 1663051)) (lf 7986798647) (lf 116558702215196))) (node (node (node (lf 918828891447050372) (lf 8264961099116549947444) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (node (lf 14967038163) (lf 882806691430170636) (lf 14967038163) (lf 14967038163)) (lf 3309867)) (node (node (lf 12282224791) (lf 12214288438) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 1103473177297993736) (lf 1581241) (lf 1581241)) (node (lf 193520556818512) (lf 8781532989073698357310) (lf 193520556818512) (lf 193520556818512)) (lf 3424633)) (node (node (lf 14966841503) (lf 1117004865827602490) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1103489671180615706) (lf 117111747289283) (lf 117111747289283)) (lf 61030076604459) (lf 7822230220953321111580)) (node (node (lf 11879637157) (lf 1026926276613275712) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 1130525564072607792) (lf 44535388921925) (lf 44535388921925)) (lf 2056411) (lf 125354795368476))) (node (node (node (lf 663585) (lf 7896071253637961613364) (lf 663585) (lf 663585)) (node (lf 3959840787) (lf 14362329174) (lf 3959840787) (lf 3959840787)) (node (lf 1843413) (lf 828747003898052630) (lf 1843413) (lf 1843413)) (lf 3350935)) (node (node (lf 1515669) (lf 8412634131997808754742) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 1103509461182251016) (lf 1564735) (lf 1564735)) (lf 15369789635) (lf 918820095219302428)) (node (node (lf 1008911880453079196) (lf 123152416636986) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15503794371) (lf 1130507970812559392) (lf 15503794371) (lf 15503794371)) (lf 974899) (lf 918820090991296540)) (node (node (lf 12416589961) (lf 981894678385999944) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989720716) (lf 1130531062570352702) (lf 990906280989720716) (lf 990906280989720716)) (lf 17249018049) (lf 819749697295401004))))) (node (node (node (node (node (lf 1335429) (lf 981879282807029804) (lf 1335429) (lf 1335429)) (node (lf 1044936280432230564) (lf 9150611991234194735176) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1695947) (lf 1103512763743715396) (lf 1695947) (lf 1695947)) (lf 3219847)) (node (node (lf 1812127763) (lf 864790091615698996) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 9150593986731289870426) (lf 12282388627) (lf 12282388627)) (node (lf 2040009) (lf 828752501724708890) (lf 2040009) (lf 2040009)) (lf 3522881)) (node (node (lf 828750302433935496) (lf 116560447045686) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1432213955031851062) (lf 1130488178260787212) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 7047258211) (lf 1008900883859898412)) (node (node (lf 2886000675) (lf 125351439925306) (lf 2886000675) (lf 2886000675)) (node (lf 15503909059) (lf 1130517866417356832) (lf 15503909059) (lf 15503909059)) (lf 2056437) (lf 85769020981276))) (node (node (node (lf 9463472261) (lf 954857686116761644) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 9150593979034708475980) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503578662) (lf 136354475212896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 1071957877390688292) (lf 15101305051) (lf 15101305051)) (lf 3490135)) (node (node (lf 15944730714125) (lf 126456051843126) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288670369) (lf 134702523645972) (lf 106115288670369) (lf 106115288670369)) (lf 13208400242012188368994) (lf 9329000506)) (node (node (lf 11611185315) (lf 8265060184905422045248) (lf 11611185315) (lf 11611185315)) (node (lf 1646789) (lf 138001058676774) (lf 1646789) (lf 1646789)) (lf 2007253) (lf 109961632350236))) (node (node (node (lf 1269899) (lf 11543593004) (lf 1269899) (lf 1269899)) (node (lf 846773498580123788) (lf 981901275455766612) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531270608053633044) (lf 999900281473581064) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260709)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 16644030584) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195735) (lf 1044939579503476798) (lf 123710025195735) (lf 123710025195735)) (lf 3457383)) (node (node (lf 8117414155484147122316) (lf 1116998268757737530) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1859779) (lf 1130525562327777302) (lf 1859779) (lf 1859779)) (lf 16712016103) (lf 8264916049926136627228)) (node (node (lf 1368103) (lf 981890278997311552) (lf 1368103) (lf 1368103)) (node (lf 1486246156249423938) (lf 1130525563669954602) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 16577781943) (lf 981870487788011548))) (node (node (node (lf 1695903) (lf 864790088797077556) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 9150566962934502342742) (lf 11879702701) (lf 11879702701)) (node (lf 2023639) (lf 7231979437793722482700) (lf 2023639) (lf 2023639)) (lf 3506485)) (node (node (lf 10134659209) (lf 8043645207327418089526) (lf 10134659209) (lf 10134659209)) (node (lf 34638576050203) (lf 1130500272620437512) (lf 34638576050203) (lf 34638576050203)) (lf 15101305041) (lf 3187075)) (node (node (lf 53330676293661) (lf 1117009263874179130) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377215173) (lf 1103509462390210586) (lf 125908377215173) (lf 125908377215173)) (lf 827437) (lf 98966515908636)) (node (node (lf 11879637129) (lf 105561572851776) (lf 11879637129) (lf 11879637129)) (node (lf 5436448837) (lf 134703329247300) (lf 5436448837) (lf 5436448837)) (lf 2105565) (lf 10469851164)))) (node (node (node (node (lf 1597579) (lf 7527136367765052981292) (lf 1597579) (lf 1597579)) (node (lf 1044936280432214152) (lf 13422805064) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16040845519) (lf 1130531063375659082) (lf 16040845519) (lf 16040845519)) (lf 3293443)) (node (node (lf 14161191059) (lf 8043681235024925491252) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856916) (lf 126458467762266) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 936849887898239002) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 1270064574820999186) (lf 963870384271835190) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 105565935550622) (lf 1130496974353940492) (lf 105565935550622) (lf 105565935550622)) (lf 57731139018789) (lf 864790093830291508)) (node (node (lf 15235063971) (lf 126450951569466) (lf 15235063971) (lf 15235063971)) (node (lf 126458200129730) (lf 1130531060557086752) (lf 126458200129730) (lf 126458200129730)) (lf 2056439) (lf 7379562406379015110684))) (node (node (node (lf 10000375941) (lf 981879283881033772) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 1026932873683042380) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 828747002958528520) (lf 14698586323) (lf 14698586323)) (lf 3293463)) (node (node (lf 12147925139) (lf 981883683269722164) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 15301689444) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 909828290939273254) (lf 15101305037) (lf 15101305037)) (lf 3490139)) (node (node (lf 1279038238836817932) (lf 100064014712886) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9445602264933595545760) (lf 1130517865612050452) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15504007335) (lf 981896878281670732)) (node (node (lf 125906229436579) (lf 9150503900445091135552) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399305) (lf 1130517866820010022) (lf 14027399305) (lf 14027399305)) (lf 8121147495) (lf 918820093004709916))) (node (node (node (lf 3020005381) (lf 11543756844) (lf 3020005381) (lf 3020005381)) (node (lf 11879702695) (lf 1026937270387376212) (lf 11879702695) (lf 11879702695)) (node (lf 14295802005) (lf 7674701293364533772296) (lf 14295802005) (lf 14295802005)) (lf 3227943)) (node (node (lf 1237015) (lf 918834384642457654) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 1130485978969063432) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708973774) (lf 999906881764573252) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359091)) (node (node (lf 12819112095) (lf 963882476215304250) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 1130493676758532122) (lf 46734143692867) (lf 46734143692867)) (lf 16712016073) (lf 94568469331996)) (node (node (lf 1324114369164140578) (lf 8412724209487914467392) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 120410416439491) (lf 134702523875376) (lf 120410416439491) (lf 120410416439491)) (lf 206716307161192) (lf 8486511165991677591580))) (node (node (node (lf 270349) (lf 1008905279020417076) (lf 270349) (lf 270349)) (node (lf 105564995961004) (lf 8486529212276024311894) (lf 105564995961004) (lf 105564995961004)) (node (lf 16711868629) (lf 828759098391920660) (lf 16711868629) (lf 16711868629)) (lf 3522871)) (node (node (lf 1319063) (lf 864791191127326774) (lf 1319063) (lf 1319063)) (node (lf 1414162721943142426) (lf 1103489669972656136) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1859683) (lf 3383707)) (node (node (lf 12953329823) (lf 117654858416186) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311429) (lf 1130494776672829472) (lf 125907840311429) (lf 125907840311429)) (lf 201218077835366) (lf 7084369465202851627036)) (node (node (lf 15637733513) (lf 112163608428616) (lf 15637733513) (lf 15637733513)) (node (lf 114912724033677) (lf 134705074077790) (lf 114912724033677) (lf 114912724033677)) (lf 1810621) (lf 1116978477951549468)))) (node (node (node (node (lf 873787397950750852) (lf 864785693569187884) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1342130966025822242) (lf 8412679180088710447180) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 114912858317001) (lf 1130534362313244752) (lf 114912858317001) (lf 114912858317001)) (lf 3547567)) (node (node (lf 12013756563) (lf 918833287144243252) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 14630764634) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1558295504352788506) (lf 7674593220167616217120) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375445)) (node (node (lf 120407194820755) (lf 981884782781349942) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581121) (lf 1130514566540247052) (lf 1581121) (lf 1581121)) (lf 128108474179749) (lf 1026919680415924276)) (node (node (lf 12013887651) (lf 136347495776314) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 138001058660388) (lf 57729796874309) (lf 57729796874309)) (lf 2056419) (lf 8265006121918684200988))) (node (node (node (lf 13221666949) (lf 8412724198492798189612) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 1117004865827848268) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 6272613635771236352008) (lf 14430134467) (lf 14430134467)) (lf 3326235)) (node (node (lf 117110136283283) (lf 1008905281033994292) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 15301853284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 8781505954281794551846) (lf 14832738461) (lf 14832738461)) (lf 3342687)) (node (node (lf 86322065875085) (lf 954868679756480570) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1130488178931875862) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 1026943869671735392)) (node (node (lf 12148056197) (lf 954868681233039424) (lf 12148056197) (lf 12148056197)) (node (lf 15638012101) (lf 1130500274902138922) (lf 15638012101) (lf 15638012101)) (lf 8523800663) (lf 8043735265026314502172))) (node (node (node (lf 112711552966797) (lf 7822239241346715402292) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (node (lf 1540295950055694418) (lf 828750301761896460) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3195179)) (node (node (lf 1252047979033059346) (lf 1026920777309962294) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1515701) (lf 1130491476527284232) (lf 1515701) (lf 1515701)) (node (lf 1004422578034032798) (lf 1044949475108126800) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3252619)) (node (node (lf 14966579355) (lf 1035940071326974010) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 134702523695130) (lf 55531042086981) (lf 55531042086981)) (lf 7181459499) (lf 7084360458003596869660)) (node (node (lf 15503581351) (lf 1026926275271098432) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 1130514568956166192) (lf 981896882577490058) (lf 981896882577490058)) (lf 17249018089) (lf 1008892086894460956))) (node (node (node (lf 401417) (lf 98964502691892) (lf 401417) (lf 401417)) (node (lf 3557187619) (lf 1035945570495938646) (lf 3557187619) (lf 3557187619)) (node (lf 1761481) (lf 1071957876316946452) (lf 1761481) (lf 1761481)) (lf 3506491)) (node (node (lf 10805747849) (lf 109963377180726) (lf 10805747849) (lf 10805747849)) (node (lf 12685058221) (lf 1130517864806744072) (lf 12685058221) (lf 12685058221)) (lf 6913024067) (lf 3539327)) (node (node (lf 15100813469) (lf 14630469690) (lf 15100813469) (lf 15100813469)) (node (lf 8412670170696942895236) (lf 134702523744288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407076245678) (lf 100066027552796)) (node (node (lf 12416491657) (lf 9150539933640156676168) (lf 12416491657) (lf 12416491657)) (node (lf 936861435992506508) (lf 1130514569895690302) (lf 936861435992506508) (lf 936861435992506508)) (lf 1720444884563640382) (lf 98967589650476)))) (node (node (node (node (lf 4630585349) (lf 112161729380396) (lf 4630585349) (lf 4630585349)) (node (lf 95669055742090) (lf 981896877409255500) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912791199944) (lf 1130534363923857512) (lf 114912791199944) (lf 114912791199944)) (lf 3260681)) (node (node (lf 46732801122323) (lf 8043735278220454035508) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 9150612004428334268512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675162) (lf 882806692772347936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490133)) (node (node (lf 981871590588432522) (lf 125356540198966) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 1130534357749841932) (lf 175926222913568) (lf 175926222913568)) (lf 1099004218327990436) (lf 981884783653765174)) (node (node (lf 55528894341157) (lf 8043681241621995257920) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477237857751474244) (lf 1130534359360454692) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 1728691) (lf 105563585773596))) (node (node (node (lf 145140366778372) (lf 125355869110316) (lf 145140366778372) (lf 145140366778372)) (node (lf 103915728511117) (lf 117661971955796) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 828753600028393480) (lf 1744981) (lf 1744981)) (lf 3522845)) (node (node (lf 12147925125) (lf 1026919679543509044) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 1117019159881777254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 936849889374634032) (lf 69825498701911) (lf 69825498701911)) (lf 3490145)) (node (node (lf 6936696433977169445004) (lf 1026926274868150330) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 138001058545686) (lf 14161584323) (lf 14161584323)) (lf 66527500738633) (lf 9329164394)) (node (node (lf 125906229502117) (lf 8265105220901695832128) (lf 125906229502117) (lf 125906229502117)) (node (lf 50032947060803) (lf 1103489672254357546) (lf 50032947060803) (lf 50032947060803)) (lf 16712130791) (lf 9150539909450900865052))) (node (node (node (lf 1302667) (lf 819754095341912116) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 14228111444) (lf 16040583343) (lf 16040583343)) (node (lf 1761491) (lf 909828289194442764) (lf 1761491) (lf 1761491)) (lf 3178801)) (node (node (lf 14429708439) (lf 1116992771199549494) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 1130494775062216712) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 8781695118660283990078) (lf 193520556818464) (lf 193520556818464)) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 112158642372666) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 1130511268944838682) (lf 125907840311491) (lf 125907840311491)) (lf 876645) (lf 8043591149838238384156)) (node (node (lf 12416508069) (lf 126456722931776) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 1130531061630828592) (lf 44535388921869) (lf 44535388921869)) (lf 2105595) (lf 9150611967044938924060))) (node (node (node (lf 663601) (lf 8043645206227906461748) (lf 663601) (lf 663601)) (node (lf 12282405043) (lf 1117010363788755030) (lf 12282405043) (lf 12282405043)) (node (lf 1745097) (lf 828750302432985110) (lf 1745097) (lf 1745097)) (lf 3375425)) (node (node (lf 12416458889) (lf 8486421108292781178934) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244535) (lf 1103512759717183496) (lf 35738356244535) (lf 35738356244535)) (lf 15369789603) (lf 1026906486276390940)) (node (node (lf 1335331) (lf 15033172026) (lf 1335331) (lf 1335331)) (node (lf 15503843529) (lf 1103489671583268896) (lf 15503843529) (lf 15503843529)) (lf 811059) (lf 954848888547131420)) (node (node (lf 15637881009) (lf 123158724870216) (lf 15637881009) (lf 15637881009)) (node (lf 14027448523) (lf 1130534361105285182) (lf 14027448523) (lf 14027448523)) (lf 17248821441) (lf 100067101294636))))))
set_option maxRecDepth 524288 in
private def p23737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d45734d858aba2fa26bec8dd0ffe084c49544f389e6077c27981e11afa2f426c1c6d70c5536064f589e30ada277a6bec07715d535de68980d09ae301fc03b8af689e7096c02284f3062a0ab40358bd100fe10045f644f3829e13cc5ca807b16d913ce0a784f316ea01d457381eb17a113ce187825b008a35fc6b8814f02aa057403385e30486089c02285dd00f601fc2798b8707aa2e0a6b8c14f105f2edc03d8b7089e717742ae882f00f62d342478b8a861f178c1878d71008a13cc6bb825b1afa090c6bfc191044535f66bb8bf51af70c846bcc2ad061935de1878d7717c20c945c88075160235ec0ac8d7d1af20c326bec5990b1e07f415d4d7b84a209b41884d7789e60c3c2f182610486095c03d8b910e0a2fd2279cd71061e08f45f08d7709e520d612d82ba826704cc41a4d7783ee2fd2325c6e70c9535c658f830f1ade0c940378b909adf178c123824b0092095c4284c1f849621460c58222864b053c128832506210c3e1878bf4906b1774419c047023520362f185df061a1c3618a825106690c3e1878705172235dc5f081fd00ea2c02382c14f06460c42306c1551ad90c3e59a8bcd061e09445f082270c1a2e7a37cc1c90c4718b436586508c1b07dc279c07716010f5e3748622861f0f5c30684f3061a0c3c2ee83d7106a1834279831104b60c3459a8bcd0b32163c17e8b4b057635bc16785b7106617dc67a8cf08c1b1774382815d02b205540a78c1b16962dac043860d183d13ce6bd825117c201ec5c8807702022c021ebc3d70e1a09445f0807b17220c8c5fa43d7861a0c3c59a8bcd0df235c4188825b061a212c40683d7107e16642c78b4b057635bc16782c3085a21443fc85b119e209d427986d90dde1b3a386c6f90e1a35e61908bf48e1b2f84386814f1aef01ec5c8470d97c201fc60b870d181310040354b3580922cd237ccc091aee35c42ee8d79183635fc18a82af1afa0c945c886f900d6100c03e8c168df32e442f185e1008a011c58f814516d6049437c4d79981235dc6b88d79062a0abc6be8325172201bc03e8b1f182e0114348806b16d60ffc2478c109afb178c2ef8be1066a01dc0758b009af31774030806904a21a445f08b6b091e01fc0388d7918210f561f583d4981330246bb4d7987aa305c1f58b1e9aef35c42ee8b4b1af2306c6be831100d2095c26b8bcd08aa35be6bb8081010e35ba6becd79183617746be8d7f84a22f8403d807f1722139460b4d7d9ae235ea6bccb4b1ae217742608d75091e2dac023811f166a02045e68d771af235ee18a82c717e935e602385dd023609445f0807b172201c40998b1e9aef0c3418882a104b6035c5da862f030e0724308c6110ca535d62ee8c1e9ae317740ae815518362dac2478c1e98130c3c18646918bba1a4259ac257043d1d161578323061918d602386908a33061c0e443d787ae0c3428c806104a218d45f046918122047a31ac07b172201c403b8b1f160235c40ba80588a330f5c18685e30bbe17742cb8587062a017c033815d02b205540a78c1b16962dac043860d18220f6419e85190a3e07e40fa83348c1b2dac5c88b350bc617842ee848f0e8a043c0a281430c6a00bc02e860d07b61a441e2833900fa30241f78c16966b04840918125166a2c7c0178058983f346460843d787ae177c2c785870a960b3c2ed43d787ae307c4264d73866a0c426b8c5970b0e00ac016851e983f0bf429b8cf9109d0f5e2cb85870a32213460f85dd10361c2c423883106ca0d6c1eb881e983f307c29e88450b2e163c0ec85349adf35b45b543d787ae0f046084d6d8bba34d6023811e99f316b467c430f855e2fd2186c30f00ca0c32337c0670621185e30b866e832b0a3c69a86708327064c0ca85a09ad711146b4c69f0ba6185630a86e29acf16b46ac86198c321bb26b2c2eb0b02124a6b1c0e1057535861a683fc9abf16bc29e85ce9abb042c0954d5b8d3e09d430a8667051d35662d685f89a5f34bc3384d57851e355636d86638dd6198a6a9c6db0ba535362d48d4c8c271b7430986830635186630c86d90ba5354621484449a9f16ec22b4d4d84fe0a626a5c09d051d352637686190cc20a3a6a3c581051d35162d685d29a87063400b4d4182ce137a69fc6190cfd34f634d84449a7710ac2494d398b7217e2335c6ef0cd51996332831d0c261a0a69bc6ed1a6b1bbc3304d3384e60a3a369c6d30b051a6e36f869a9a631a5c354c6ef0d5134be37786d89a5b184c33682a89a57115c34b86a38dde1a8a694c6df0cc9349e17a85f0843b095410e4d2589660dac1fa4d238b9e348626e8d1f8dba1b7c35e4d1d8b4a146268dc42908853466025840706860f6268bc5a905a60bc414b4d1585e617c2689c6cb0c59063e0318016831b06340c785a09a23101c1c54d0f895e0fe2686c4030845342e032817c87a3012c20383d09a132bcc2478afa9a0f16a40dc85209a0b10041d284d186760e32267c4d100ce133a272c15109ca100c2694d0388020ebc1c64d01838606bc00b4cff896e0bec2f8421b8322086a67ec4af0be133ee2cf8593059a076415d44f389e6160a67cc5d119ef17dc67ac6d919e71bbc3764cf18b62174a677c5b30ba533b62188433002d33ae67585630372230a675c1b503721fda674c27905fe0ba2673c19104aa076a672c4bb085a1242671c413073d) (q (ReplayFast.packedGroup 6 0x178c2c385dd0b32163c2ef82b911de217c19782990296023408f43c78b32163c1e38d9d1a2e0ae442f43c78bc6161c2cc888711de0b0c14b4231844a17745a980490442087c003801503160644034824d07b22d3c5a88b5516c208c40e48b070ca6017435a83db0d260f1c19c8b5f07de01fc5b141ed83da35f456183011b4a2d6431381f115a6369e03b8b549b4b2d3c1138b5516b236862c3859703fe146c4eb88ef123a067c6ce49d7858e0b0c443819f13ad35f60f6830505fe279c16e8b5883db07b4562c30515850b960ce82df05a62b14462828d0cd21a243728cee83db1a4417282fd0b32163c373830103da06746be81df057e23bc6ce82df125a0a342d68d9e9afb1a4411285990b1e35f20f6c691044a16642c781ed1afb0ae46be41ed8b3207b41618d1711dd07b634886e70bc6161c2cb85df03da217c47782df125a16b46d08227033e08b448e851b03fe0cc45888da3829604ca6d0c28d1b3f19a434486e50ba507b62c385990b2e163c15f82c703da146c2b389d68dcf161c2cc85970b1e24bc15c82bf03be07b428d8567156509f617582ed04fa09e413a86219b3e18841e48ad316b2189e0fe81f716aa089c5a74621844a2d6c5768da3162a1a445a0813716560344313862d0dce1b2c31086511b4214640118ba903c22e626d1c22d04522e640f98bd29b3f367c5ad807516fa052c099806d16291a460a986909b43011c2ee81371656029c090811d000a016209bc0470bba023409b811c9b3f366c1e48d9f0622053c03a8b4c9b3f2d646cec2c705a6217a1e4cd9b0bc617842ee804702aa2c8408d8d570cae0c441e4804d02920c945e84d9b84be094411c43c99642178c2c3859907920c8414c88c2879305542f185df07922c4412f81330cae0cd26abc1550d2216642c782610472097c32b83151aae0aea6ccc279060a0baa6cbc4050ae91bb637786ed1ab136565a9855d16c134266848ad29b27103c2ba4d8f84be362e20685749b1310140354d5783b215ca590c08d0c192c0e6ab8b211606048c5834b21825204945904d5796462d340938b08971f019c2ba4705971e1c145874bd58bba34645e14baf80ee01c45644b8f846208a45c942398bba3464234823917d12c2e37786708caf0c4416383148c0f019c18a46038bba3462191c07b00ee2b5a11cc3c909e60c3c3018b0b0472157403d80770c0e0c8c5c7820315ad181e3018239030e0c3c2ae83c9061a0a8428c864d0c0e195c115821688d30b742344b8f8b2e163c29a8baf171d20366aa85d084732c2c1e48239166a01ec03b8b7101fe2b8a11ccb0b0792178c11c824303ee01dc57142399ade01145858603061e08e41e484f30bba165c2c7825704460994008860d00f601dc5a68ad7040614d45c78525151e203455c83c100ae28c25d7c52515712c2e27982391b2e0f2403b810115d51c161138b0a8c0713cc5d384f30c062dbc19184688cbf355c2e8460380f60f22234c2cd061909962cc858f029e1c1415d8314847313cc11c8264855f34645d6426584ca2f541e44265855e0564348830f0bba1574132846b16ca2a4456184c108d229e2132c30f055e15740ac84f304ca180c2358bb08cab177403d807f16de13945d746038bba3652132c30f055e0f2411581870aba085c32a86570c06181c32f864d0a320a84186831704c90abe15783c89ae700c402c42af80f601dc5b880eb15c508e60ac804904ae087c1118239062a069c157820702b2178c2ef81fb0406090c07582571ae52f562ee8d1900f601dc5c180eb15e51f660bc833488d7102c23542398092095c10f82391add1d96022802700b11d2e3a58765033e1f62406c5dd151e264408587e28e8b178c2f080eb01ce050a347c5e30bc2009c014814687ab0ffc1ea4239808a056412b821f062a08e415782048c1305fc111456f830e072a1e4c4f3061e2e8c6c4860902b2364c5db868f0ade0f245ed807d01d62dd21e4c027030e05643488b55008a1d14326860707922f74201846a8e8b05646c782a101d62032347cba302b2364c5db81870d222d5402285dd15ce01d403c8b7517b61d142728205041a2f7401883c90c0e19346c781cb0542148c18a8069075a11a41c843c9808a195c347840107aa2f5c2ae848f042e0f2411283db00b90f5602285dd07a918266c484f317462cf45ea8d93176e061c3048ae700ea2dd40998d8b16aa07246c3c0870d9335dc328460989e60c3c6c48bd51b262f442b7cba3176e061c2f185970b1e080c0fb853517be090c29281cb0c9e182436488450ade084c4c84bd5967a362418784f31746165c2c7806502aa053c5aa8b75010e01f403a8bdb15ce365c6c381f70a6a2f7c2928bd49b2f178c2ef85990b1e0aec19a830c97ab009c02285e3172a06040e5864d0c0e18146818015066e088c0008243004a01741f78bd49b2b123c548446b8bba11aa6c9c0450bc6177c2cc858f04ae087c11c8311062a0b1c15d833501d608126c8c0110445361e1018d869b1f072428c817f176e095c1114d8b8542362c1864d8d82662dd2235c46b09ad36266c4830d162201bc5ba8d8b86462f426c4c4f3162216642c7806f16ea2c4c588806d01d62b9a348c0470d212c4e16682ba89e713cc12d8d890e0a2c4a6c4cd8916272f440388b129b1307ac6c38071161201d45644d8796ea) (ReplayFast.packedGroup 6 0xabc03a80cf0d9216642c782fd057e09f44e68b651b4236cc6dac07717b936ce152806700ca36c44708db30d6a194c0e685230ada15e460d4db38c5e265a6d8c06505ce2f1c5a7806d163536860a885dd08c2133c2718079170d2d965b281511699273615282fd019e1b2425c815f139a1b24033807916c62ea62758b518756108a4e6c2fd019e1b2425c815f1b422354180810b02d61de246ac8e1097a05c446a42af80ea033c36480650bba16642c78b5116de09940a882bf17522ec44e68daf091e0aba6d7c5dd1b420bfc181897a939b01940338db11b5d239e2ee88e7139a0c1449d4db180ea2dbc0a88bb100ca033c1328ba90d922d442f98db117420b9c0b789489b6301d45b78151176201940678265175217cc3648b5100ce017c2ee8223002a0f645d6848f139a2e9c1938077174536be2ba8bb49b5b0e9c1c541f980ca017c0bf818703f136ae19d838a9b5303f40a14b0d961204dc591473f9a323032364c6c90e7e2c326cecd1917ed1cfe39f814b0bba01d46ce473f84aa042408d814b0e7e157403a8b708e7f052c03380650e7e01d45c8473f8a6215e2364c14b0d22360c0a5803d0d9201d41918b748c13019402f8519039218245b846c98e7e052c032807500da2c2409b8b4f16462dc404186c90a3136962ba8b909b43177448b830111a5367668c8b828e7f1cfc0a586911b0701d459c4d7f8aea2d2a6becb4f16091cfe0a58155054a1cfa6b9cbd3054a2cf26b7c2510c4d355e04382e7054a04344cb8d3f9b0618ca5fec27d12852e660ac82b690a32e545db804910a12d7e0348422969f011411b821e9657094c2ba4b0d80ea01b45b78da316192b165db82e717a50956024825493cf205c18f49e5924e0c1455e43c78b2e163c1e34997810e03424c7c4bb1541261e0aa892f84a20c42477c301063523161268222910f1a442cc858f020e2c8415c46738dd619ca42fc045047a35ca425c32516a9205e234868284ab064412a82228cbb197400088098d6a183a30ac6150d3d1b7668f84de8d5716b42e846998de219fe37586aa88d31b7c36e43c9864a35ba172c6a70d821bd2114c6eb0d3107b613a828e823707b41e482290cfe046c5e982e500f62df2172c11b17a6052c0998071162907e61118bbc82371a4447785e30bba165c2c785df08d2202444389d7065a0cc416f82d30296047c08d8133002205e4123824b0446077c0fc81b500d2096429a84d3102e212c462892f04ea0b92425c817060a24aa40bc5dd133225d44cb897d130e263c25e85391831202647785e30b32163c15f82b903aa35fc0ef82c704862022234c8ef0bc616642c78317101209f415f82b903aa35fc234467f84522d6c33f881704fb0c5c42f827d1331205e2ef85e3079208a45ad867f125a275a33fc67f045216642c781d50ce12026404884b0602205a33fc229079207b44f2867f16a127965ad88ef0bc6177c6bf89e713ca20244258301102e0b1c19649e58bc627924f3cb5b0bc6221c4f2c24303be2d624ebc85f1285221e44388088cff0f2411485e30bbe071c33f892d85ba0cb2477c5e30092011412387088cff08a45ad867f1332250c18188db059a2d6233fc22916b616642c7885f0ce30b3415b46218a3207243048b5284530f24114446983be090a1e4c1ed0792366c23481550c420c42234c1ed079211a4186832116b111a60f6862103da0f246cd85990b1e0c440ac867108d20aea338c325169a079c03a8ad2879326541e48b5b0cfe0c0456143c9932a16642c786910792079415f867110be09b4443c84b060a1ff242fc85f05fe0c144f3485f925e0c0447746718b2e161c1e481f103fe146c34885990b1e079415f8b9917fa19fc338850d123919c64ca826104f219c4175467f8c42278a338c31b1a7e19c2310c26d108d0f2634889950b32163c15c83c904da212c31087fc879316642c782b9132a0f2447789e70c430c145f243c98b32163c15c899517ca0c0417f892e878f362c29a427d8606236a13dcd55051907b60f68994845308a413d423182b20aea114cd9b02aa355c32b8bd083db16642c7827d0ce21bbc33081ed1b3608a41e386910d260aec0ec82310ae608e2118c5870b2e07740f4851b07921b9c0cf8aae845b16dc25f85f8845311a40f6c22d03da09f433886ef0cfe08a45e9823103e22e6418d8da0846307b45f24229845a07b45ad8691168208941188bbd04fa19c43778661044e08a458a81371656020c31086e784ea0a32116c1ed078e0a84349822504622ef45f286e7044e08b45e98b1503fa2bb442f814b0e7d217e099873f80ea2df2118c04704611b9e5f28b9903ee07c4576807717a51a4e6cd862782aa0c521e3c1ed16b609ee2348b5883db2b140f642318442087c00880651ad907b60f682fd04fa19c437786d90cc208942f185990b1e177c13d869306020f1c11880470d220ae4477832d04d6087c5dd4231844a2d4c11880490c4d1a4e0f682fd044a1cfc373869116a608c4313c17f04410f1e2c38597078e0b1c16782c313ce279444385ad0ba20a3429b819d0a36275a1e3c5870b2e24bc4778d9d05be0a34496819d033e16b42e8891d0a6e146a13dc1ed05fa16642c7827b078d09f62cc858f04fa0bf40f682ef04f609e41e3c27504621a443738301078e189c0ef8d9d057e23ba313c691008e))) (q (ReplayFast.packedGroup 6 0x2c7a58cc04700d52a4e1298d8a93fb05b4088807500da01e45c38b1902662d8a4e6c405165524b60b681110bba2d6c5de80471b22047a0b6c11100ee01e40b6892d0cf62f6c022823904be3622496c16d00ea2f2a0b6c9fd02da01dc0368079125a27342ee8a93162a0c3c1ea8bfa952727f4108816d00ee01b403c892d139a01d42ee82e712ea3464549897b0aba05cc2728b829527177468c816d13fa0b9c49689750ab230424fec16d00ee01e449680750bba27f45498bd317fe2f824fec06d169e01b403a807913fa24b44e3811102da17745b28b6b1751302e0ff853496cb05b403b806d00f224b420089cd8bba2f6c5fc8c17139a0b9c4ba855d181524b66bf8405165601dc0b68bd30bc6177c49681111afe101459580770cf60114035825d00ea2dd42cc858f16ca0afa6bfc07900da01dc0888bdb1632094c0228d7d881a01aa6bdc319127524b649688e79b5e239a605cd19181535d617382a511a52ffe5b58bdc97f72fdc2ae8a9097ab177454b8a910ada2a3a5e0c40b081a2f545fd8bc102e625ee2ee82e70be625ea5fdc40d0802305a5eac401178905ce2ee8bc718363464173817318191cbe1ef872e97970444128831106420c945bc47358bba01246df8734978310045fc4ba997022f1a310c1250c412e06024824d00d52dae2f98a9696cb03b415b4b4f962a0efc5de4403880601aa4afc5dd07b3012c1ec495792b2257c2b68956968f0a945a0c55d11b52cde127806a952717745ba84e517b527f62ee89cd09ca2dc41df8b08939b2c641df8bc4938f2f341df8b1e92870c644a14999881e1cfa0b6c16d0222260e2ee896b88161aca47ac4e309a51cfe12e85748e57103c359c46109ad05b62ee8d1902d919762b6899482db19740b68c1b181a01d403b806d17162f7458d832517f60efc5e384c58aba0b9c4ca43bf849a2d3a0b6c5dd1a3205b2187c30f17fd05b6247816d0e7e123c1df8bc30cba1aca1dfc16d091e0934262416d8cba123c608811111ea05b43958bf700ea01dc1df8b828e572f0c17385f30e5601aa0b6c40102d923d6247807700da2f5c5a78b168e7f366c5fb416d891e05b2364cc0b0bc2177c2768b8309b6260a359c2651821197632e86b304a636d2359cd970cba01e4609465d9b16123c2ee8d190cb919ee03b806d1621197612984c580ee2f5a1dfc32517ad07e612f857482db01e4605411180ca019c364806d00f204445838b6307aa15d433d411180ce01942ee81f9029e054430183bf0aea05b40888bfb181a306c1738172822305b41df860303f2053c2ee84c512ea25ec08885f30e7d04461df85dd098a25ec032806700f215d40fc8c17022225ac25f84eb12e504461df81f9029a053c0b6806500ce15d408886330dae18ac5a5808708aa034a262c1f9029e019c03c816d05ce2ea45fc416d80ca019c0b680790aea0efc0fc8151029e09542ee8bbd178e2f345e285f3098a0eac4fe838b07220cec2968bc107362f2a262c06500ce05b42ba8255179a07e40a78bbd02a22f1c2f9814d1676021c1df8455098a1acc36b862b01a50efe0fc806700f2180c1df8ba918150efe0fc848f00f20544609806717510866275842283f301dc03a816d16ea07e46bd8b7883f301d40368b0900f22e1c1ea8b8302da09545b88da5172215742ee8b7d03f20b9c19c897517020efc1f7895883f301d40368b0900f22e1c1ea8b8302da09545b88da51722157403b8b7516fa07e41738b8b02b62ce4043821903ba2db210cc01d0306197410c411196962ffc04382e7022123565a3848f1685233660d848f1ae921462ee8bfb1a32123c5fb480197aa123c5e3473f8aba2fda33dc16d04aa1b24327c11b1b2a2daa310c5dd0be6123c3e545798bba1cfa183c31905ce20020b6c06700ca15d40b642af80ca017c0bf81871b7909962f982e70aaa26620fcc5dd03f22df20b9c55d12e905b60b6814d02b205cc36480650bba01d403b806d00f22d345be8b8b17222dd45848b87169e0f545b881f997060b9c2ae848f12e905b60b6806503f22cec03b806d1afa2cf20fcc16d00ce01946bf816d02e62d1c3648b3700ca17743018b43091e157454985f3168209946c1417382da056c0a88d8282db16642c780cf00ea0abc4e681f905fa0a9415f862100ee01b46d082a505fa033c364815f119a021c152806700ca017c46a82e702e607340e4852302fe06042bc822310a22e4c5e68b0f0be6217c0b688f482e71774329864f0d6a1b5c317867b01ae0c1c25f84c111ce05cc48848cd85fa1b240af8bf117ba0c9c6d888cc8c431b24033806500be2d94310864f0dae19ec18385f30aea2daa46ac5dd11aa234a0fcc6c91b0e2d6c03a8b7d055e033c2cc858f057e01946dd8db3139a07e45f28db9138e36945ff49c78d922d6c06780650bba01dc6b9860300da2fdc58a848f169e271c6dfc55d177936e619380771ae5369603380650ae9361e03280cf00ea1b241328b4d1b0e019c0328b79064236e46d24dbd84462dc26dcc56b0471273603a80cf0d9201944e68db916b609945a64dbb82a205745be4db980ea273418b8d8716fa36de0818be48da31bac368858283f307e404385dd0392194c35a862f01ae34645fb848f122e01e425f8bf909d624426c3c2af00ea033c0328265061a0a846c386089b672fec1328b8a939b) (q (ReplayFast.packedGroup 6 0x3c413281010bba139400c81110cf6342407680d684cb1774272811104ca2b8a078c04f080a177447a80f08c4301c458440f18bbe178c00c833100e6180c078848f00f62e2a078c5df0bc60cc42cc858f01e1180e2cc858f17ba0ece24780f181ae239c07882be80e704442ee8ae315ce2b5c68482e71af5013e00c804f020201ca132cbc7029b123c07f80d78bc616642c785df056e0cb44734073803201cc5ed807b170d01ce03f807d16e9013e0888af700fe2b9a00cc1110032013c56980730c9e0efc583806f02022d32039c0671655013e132804f02222bcc0fe8be8809f189400c806500be165c2c7804f02a2035c1df8223002a01cc301811115ae04360378ac880e70064032805f01ae088c00a83bf0b1e1894033859700e6080429a83b30719035e00c804f0b32163c0a682bf0c4a019c2cb80d7021a0ebc100853508c20e422bcc55d17f904362bc82e716b62ed45a582a511b9013e2cc858f029a0afc312801900ca017c2cb815f021a08441df8223002a013c1e38603840214d468143c78222177456f8acf1602342457d82a50e3d013e2cb858f00e6080429a804e821b0f1c173810d0c050f1e5e68ba116760a94390414d8c4a00640a6815b078e135c1d780670b2e163c06f82010a6a0e42301c5dd11b6234c2ae88cc89af04442f185e11602342457d8ad712f62b8c1df81450c422b221e3c01902b6053431285e30bc2177c315862d09ae0efc1fc814503fa0cbc1e3860289af135c5a9848f12f62d3a316c5990b1e221a315c5df0bc213b408885dd1602342457d8af715ae17cc26d8a888c4b369400c460391ce0c3c08581ce8af305445e2807d16e1135e2ef85e109da17745e28b7110022f1c26d891115120c144b943218bbe178427681110bba342457d8af715ae136c4b9430f8bba236c46983c1119d0996088871c842b0c84473417385ce2d0206bc11115c60b9c397401980320444301401982e6044400c8aed061e260c312885117a900660b98019009209341df82110b32163c4c18c0900e6099415f86250402013c6078bad182215e429285f31579013e2f083f901ae135c10a804f17a9085610a892b0ada24ca26bcbb5054a135a312c5970b1e1c8a26bc5dd182e271c46683df11f5099600c8983077e178c2f085990b1e177c0fe82b701ce03ac0a3832f16060f1c0e742158bba244c49283c111fd073e3bc876d06021dba0b9c019081a09342ba40d78bc20fe42ee88d5168a2c141ef8951143e0c1447d407382222bdc0398ac88033044413286250c9e1c9c38e85990b1e0afc2ee82e700322eb45a18c11030e021c15288e111b617cc2b68c0d039e102c26b865308aa1ad431780d680330b9c2cc858f057e177400c8173042a25d458c855d054a2ed210ac0190bba1acc02741738b32163c15f840b0d920436027817311ce25ec1938bf4809f123c46a82a51761006617385dd0e36234c46d848f163215741e18087176a306c205818709ae115406b862d0c561b2c36b860b0cb618cc0008215021a006402782250242016458f471d8e3a2bb2397c11115be2b3c5a38b008e4f189432785990b1e099415f81110bba2b8c5de8ba116762f3404382a50e42102c26b845501ae18b4365865103e62e4c392c18103911c8e10085348e4317745e388010e3f17cc48b46258c4a27f45b0462584ca18942068983139a094c2cc858f057e17842ee806b008a0fe438f8bf710a22fe43978b148e3f1774173871b0e4a1c9c39188d507820a945d6471d83fa2f9233dc5990b1e0afc08885dd15be2b3c5768d091ae918964e682530b32163c15f85e10bba2ef45e18ba116760a94206806b008a1c8438f83f907821c72132c67b1526193c49680eb0cf62a4c3278a8308d624b42ee826517ee2df4428830f0e6a157403587450c4a1f1c0928b1484cb11ac3278b65163609942bc4b1b85ce11ac2ee855d12ea1c9c247806b171601bc3128b1a96cb0b9c23585dd17222334392806b0e8a18943c08125163d2d3e60d85e10bbe2d3a5b1c26b00d52d3e2768b4f182d2a0e549867b125a03ac5414b5b8aba2652541c67b152611ac364c40115062fdc6068c1105ce17cc3644a838bbe17842768a8316a72e2c03e8c12950717742478bc1169e2df418784db0aba2a0a5a7c5dd05ce25ec4b984db172124b608885dd15da2bcc58082e70aba25d42358d08910f07f415b484b82222b5c03e8af68cf7044457181fd177518963a282670ec9180e56981fd16b10f1e150811111ce34240fe8be90643123c5f842ad878e15ca0b6c6cb0c490446301892d02da044412d8315055a095419084f31b1e24b2190c321022224b418a803d064a221a190cd8b16c505b649685990b1e05b4348867b130e35bc19082ba82db01dc03a892d02da212c5a6492d925a19ec0b68da696332d6c5a54b0f97ae2edc2ae8be093fb2d4c2ac811a8cf7044403a80771b1a19ea496c16d0236177454989fd061e24b42ae8d9c925b27f4496824d177927f6549811113fa2c3c12a824f16322d8c0258b36961f177468c8a9313fa04442ee85990b1e2d943488b19057e1acc1268691169e2c3c2bc8bad168617cc1528932961f04440b6811b0aba01d40368b7102662c3a5a7c111169d2d960888b8116c52d3e03a806d169d2d8e0b6864e93fb10044fe4b5b8aba2cea5a7cb910266) (ReplayFast.packedGroup 6 0x178c19886910b32163c15f81090236239c1e1821f0102047c5ba8b6f16da0a9415786090ca61ad43078071161a020c027411f8d22053409b827c8103087c02385dd023e020404682ad16de2db459182a50302008c0e480011012194a156c5dd008e047c046869104fb01ec5d18b25172a35cc0c082658df2034210fc691167201ec59e421582222b9c1918151829604cc0888baf15cd034604180d08053044401481e503ce2baa086c04702ae100a027c023000100a600c8691022216642c782bf00521c7402385dd0296047c00888c50266042408d8691009e0404039404f864e07f4027407382222baa027c8e70222178456f8af3159e2b8c15283c10aba013c58089cd07f100a6088871d0032011c2f185e10bba00a403983bf049a088c008811d01f60522039c5df00321a442cc858f057e00a40fe810d0bc60cbc0a88072839f36145fa41518b2e163c01482010a6a07cc0fe8be9039e1a44084811b008e178c2f085dd02a2087c0a4805704de019410a811e843f011c2ee811d042b004c68141cf8bc604dc04682491ada05ce032826e82a3239c58c83c1009e0a945d0855d1769043600c802904a6080415640738bc6177c19780190d2216642c782bf17d2239c3488109023617841e08bbb167e01cc02783f9026e2e9c28c86530d6a18bc0688083164601f45974073854a2e9a027c30f11c500a6084811b02222bcc56b80291602157457183bf021900a64e6884a8033044400c802915a607ac5ac4029803204440278029003209542f185990b1e177c0398173039e07ac0f0832d04862fa410a899902a20ae410f415182a211aa10ac2e70bba2f445f8848f100e089c5cb41cf82e60b9c039801904aa044410a8265039e077c57541cf82222b9c2f185dd15b6090c0e7426582222664684421582222bcc1e38b0082e7006412a811115c607ac5dd40738032079c03940ed802a0de2039c11103ca2baa014c02900320444027caed03d62f92014c5df0bc6013c198801904aa00a45eb8b8317860c6432d40298bbe178c0278331003209542cc858f00e603b40148173075e10040f581e10486107c10a87650e8a0ae43198525172209945cf421584aa178410a83fb0a4a07646824265844e0c1a12ec0d9013508562f1824717c22e44382830682e70954417402981da006402785df0bc60cc403982550b0e165c10a82e7005207bc0f082430a3605cc2f185e1008a01743b283f502860ea419d80bd06ed05ce0278172843f14945fa4215976e2f345b883190aa6278a0b9c14d0c422dd20a6c07b00de2c42014c5e10bba00a4013868f005a2c0c1fd87810f0e0f043be40ed8032097402785df0bc60cc4039873f081e15cc0ec81eb042901ce12a811115ce01cc4cc862a809f0064088814d00320444076804f0032079c0888b01022209541d9404f8032093c6c980190222013c0a6c1e715d9013e00c8111009e03b60f38af2809f006402781e709ad013e00c8255139a079c0888ae305ce0c8200cc019009e044456980ff16b10066027801916aa01ec5a6404f809e36dc027801901af2df403d8bd2809f04440b98265009e00640b980d70b32163c0a6821f01da0adc262855304f913164a289eb060a23c2076c173022203b407f8ade81db006402781730bba035c272814d043e13142bc80ff022216642c780ed057e2b3c15288dd060224ca2bcc5970b1e35c410185351b0113162628bd0861f0c3c18089028a4b0b9c2bc421f843e2fd20a6c5df0bba13942f185970b1e0cb40a684c51ae2080c29a86550b2e161c0fb82030a36054416f82c70a4a2b1c55b8abd126614e4152846b1691149629283050cba2642292c9270ada24aa262c1110b0e165c2c78ae7174607dc1018b950a6a146c5ef85250a1a2ab21e3c11107671314571414d8bba13945f0807f182d035e027811101ae2bcc6088c0d0be618946088bad0b2e163c1e340d7876605cc02780190222053406b8afb0c06080c5f846039762165c2c78535183214946c0899106022af206bc5990b1e123c06b88e701da0afa0a6c1111602053460d43b3809e006408885e30b2e163c2ef832d07662bcc5d68c11181a17cc10183c78a6a303c2928abc8767177c00c85e3065a05cc02781110b2e163c10f83c715be2ec4101853507650f1e10f85970b1e0f1c10182c70a6a0ecc60c852513ca26421e3c2c701da0f1a1d9c48f17a9087e08880ff1601073e113880682e7006407883b300ca017c2ef85e300320cc402785990b1e180c0ad82bf11ce05cc10f862d0cf62dbc5c88b39054a193c13e83c1039d19ee03d85990b1e0afc5d18be11ae6193c13e8561039f2374473810b0602073c02b890282e716642c782bf0bbe178c198863300f62dbc5b88b9116720a940b94633961e2b145fe46038bbe178c00c8331022218cc3018ae6876700641d980f08cb70b9c4a243b380320ecc4c186328c9f154c4eb4633809e01ec2ee8b911716123c5b543b38bbe178c19881110bba2b9c1d9896b17b918b602485e3183e087a1d9c5990b1e0eca315c11116022b8c56b855d05ce250a312c20317d103c65eb807b1705013e0278259171e012412c8d7c809f369400c804f01e20444132caf301fe2fa2078cbc305ce2f5c2f185dd0bbe0cc45c183190e56177449d8949181a130425e893908e624f2027c019009e)))) (q (q (ReplayFast.packedGroup 6 0xc0437644e789ce18c2187c187061d2cee68e8b398b360542318c4e90be1130e27d8d1c8667130c1998630965f084c6744b258c2a17521d9c3b3073d2c8e30a8442963f059c27046ed8dda1aaa58dc5b3101a34ca58ccd9f03d92c5e36d86631a652c56114844a9623173c19086d8961f13ec15743b387661b8a586c66305252c2630a8d1a8c430fcc3104b078b5a17d2582c05707f91b7636e85d496070c046ac47098e121752393c161020d0b2e2e182cb13f9147e139851e8d731c9c35c4b0186362bee24e86f68e570bec3954af78cc60a3a579c1bf15db1b3409f44d78b76135c6a74aeb895a0522573c18f07190d2e1a585a08437093c11b821a8c5712ac1e5862a95c7021c09184e48cbb19742ea4adf8ac2240256dca350ad2211a518c561146128462b08a108cef15843d843c38cee0f0c2494ad78b921682569c5ff1a292b3e23b8ac4928715ec2be8942959312c4276472f858a1cba562c4350daa09f2549c2df13f9150e27d85428d9f0abc68e80390d9d2a2614180b705392a0e17d8057048d0d6e1ad8369002d287e181831c941316fc4fec5fd026d27964f2891293d7011402481bf04912796022804904da06c412249d7836205024e6c6a308b1150e2a18d1c938f0bc409f48f580c6012c02288f4933305ec19a432386460efc22147378ace1cda4c1c4b707f11cc62b48730824b31ac634812518a51c2636d866303d91c0e384870292f7367c14747098ac21c224b5c2f5008a011c4b54975860a33e24b9c6db0cc61b9a4b5c4b102f205124a8c537055d1cc62b18730929310ac22249258096011c2548924928b199c1df8d509287111449cc28f125b114c3504925885e0a5a48bc04500920922481c2f71205244e39e85630e15244613682468e731ce42af873c920706c412448fb8b6623ea47fcd2d0de5185e30b82a891f70aa42e986178c2e1b92353c5a90d4d23d621183f891cf12f424948e3886a0a5a470c175065d23760228047096205dc0a244c5898a1bca38dc2f30e35236e019805c8467198c1198292832f065c0cc85a091ab19fc35d84de91a7017417d805a919f06040d048cd817e0502462c5b50bed221e0a7806a90a310341c8484b8802107a417c53f1411202629e853914091bb637686d8900f197467746998d32124a1e2c48f078920062fd85f08f8f025c69a47878a021d162e385a08123054c04880e48e7f118439ac40b07211b5620386d48e5f09fc17c814c8d0734a4341472b896e015c0a442db85b60532393ccf30be91c76214871c8e4712fc116872189be1c7e1e386f48e3b08b4222869b0de51c6e13683348e0b02ec0a646f9836204fa377c0c305aa0532375c5fd0be11ba621a829e8dbf023408c46d7869a110a36ac34307191b4e02b824a86f7152c157437386e600241bd46cf867a0dd2366c59d03d51b2e25e84de8d9310a411484428d8f10bc0a846c1837e0a7235fc2d502811ade2e482b88d6b12fc26f46b385e206e40a046af84e60c0c15446a785e217c2352c27f05351a7e1b581ea8d2b19d469481ec8d1f172407082b88d1b12e414f468b82f20cba344c4ff002d1a1e2158d3d0d5919f612b83108cf71aec35e822908d211142bd85d28cf313fc27e80168cdb1114221809d069a05241fe816108221382334c5a50be1197640b831c8cb7032414e4659814604ba32bc27505dd1956136832c8ca7059c096464f88d2174a324c42b092d189e12b86268c8b12dc17a806b008a0512321c4ab052d18fe19d8dac8c7b00cc02d463980f201b403b8c5a8c6712c40a4462d804e016a315c4cb086a09f2312c15301220462310c23f0be1183e25a85f08c1709441374609868e0d142d0460585f204fa06bc2a50df2035a301c1a1065618ba19fc33f06e917ce200838c8bb70eac1c845878b2204da2c1c27f027d15e6129826e880712cc2f842bd84a2057420142178306085c15e81a28aef00e41ba41cd8c460732292c27505d11486200838a8a3f0a34331868106351076200841c8a3b09042f8451b86760dd228cc25f0aed13960698d3f021d135e1e08322893f0cec1bb433f86820cfc2d042bd893e196215ac2b50b2a0af2262c6df0da5129636f86a489471b7c33644a18dd618e224fc6d70c891276344868688d71a2433c44538d1219a21e9c6890c7d0f1e36086be87871b0435743c18d821a9a1dfc6c10d3d0ece360868c875f1b0431e43a98d9a1b1a1bcc6cd0d150c863778320866719f435b432b8d6a1922187c6e9061d0c9e374864286471b542c143218d9e160a000c60f00010c663058000861f181400043079b36195a10ec04904390176022805c855f169428d429b8b520a6a14ec5a905390ab602583d284470124111421b8092086a110c04904410a7e2ee849e8533177425042978bba128a13ec5dd0939016e022805a80b3011402c421f8b4a148210ac5a50a3907ae2d2851e82a3169c229414d8b520a620a0c5a9053d04fe2d48296826f168c2ed4119808e046208ec047023904ce2ee84a4823f0d0c688411182222b4a07fc1410bde04fa078c2f70485035e15289968103134c26a84350945013e19985e9065500a633e869480330064014804f02020542027c04f00522f4403d8b78809f00a400c804f17ae02040a5813300e22c5a040c019005203c4027c21503d607dc07f80d70bbe) (q (ReplayFast.packedGroup 6 0x29da709c2fb00ae06d41244e118b8a14d2707c5ad0b6229f2706c5ad0b6624ca705c091028538260e882ba9c0f0cec1c74e058a762aea701cdd70b9d3806215842914c91a9e2ff86a69bff37f409f49f186060c6a1abc35713e11a66426819f118d17d62db84c1085a1a642fa49f186aa27c220cc41900d5208e2b2882295e712f46b345038b8a1684280c50115e51166281801686bb0d740a842e585ca116264dc22d19361bca4e6c9cd0db137f60d481b7002d379e2e48de6908321042b18ab0908f159c2af88469093159c2af88489aa716cc6a94837906e2a6a029c05316892f5e5eb8aa89bf704240a147218e4217e26d7c2df1b5d367e6cf85630abe20fa35cc6b909bd37e625e84bf14c937de1aa8b40882f105c0354df58976137a67bccf70ba537ce16a87049be306e410a4437886e16826f7c033028d37b617181369b530d6c68e4a938a962a4a081c1031b5137ae20482ac9bd310d46da4de7859a358a6b4c2c90d1d34862d98d691681225e69085d28fe31fc444b4d9d800e00541ba47458b4a13ec3a248e78856239a40ec81d1b3937960dd821e9bc709c45f44de186be07aa6efca590ac620a26eec175009d376e25b800900a60dbc1fe4dd984e616cc1534dd78b5a16cc2d789289bab13fc0d581ea9ba70cbc0f883309ba3053c0a14dcf808e01140a34dcd817a05421fec3fd07f5372e1ff83d89b9306ec10a484f9586158c4274dc78af6125a6e2c36b15b72b6c2b08563103d370e5488563106137065608a378ac62132410c821146d36fe2b187fe9b7b05840274dbb8b8e076427d85450a69352e21385811a9535ce2e38d729b7312d42cd84ff09fa34540a84db789822c1a40ec5630ac220726dac5351b6710341c54b01981a0c0c5804d4b9a9605426d8c547026d36be2a38a089b5b29645ef8bf49b4f0cf41e84da1955e14fc5054d9f955e159c4234d099a120a4a6ceca230ad220e2531c4bd14c53656181822c8a07171c28185a09b2700bc02c4a6d898212f45364d9184e625ea6c7c41309b9363604e8bd0978f059c5e34d8b898229a26c4c4ff03560aba519c5ad0b5e28ca47ec56111f9361e69086aa8a3f0c0c28f4d7b84c235ea672cce50b9d36161aa84429b0700e41bb4d818ada16d42fa4d5384e61b446a94be582ce2f9249cc939089535fe25f85f49afb09cc2de8320949f13d42b685268d13087c157836f0d11209e4138d7d0ace293a6bec563104f20942af88269ae30f042db8429097e115a45cc5c705751d3645c855f0e9922e645c87da84f709ec677474d8ace1d3245cc5630e9120de2b188368feb35c43fa8567117135ee0b0831e9aeb0b3c09b4d7383b219c26b8c55f0ac61fca6b7c27305190d2e1a4834a904315842b188208fe3158c2b087f09adb02745fa4a37909215a451b48978fea15a444b4d5581462fd26a3c03100b51b161398d468d871b0c3628453077e35541484d6b84c2090a5fac94317e92f961818be49a9f353c54d8565144535562c084489a9f15842af8a209a8f06741464d3f8b22347269ec3ff055934b66a384489a3f06d4121427b84e609ea672c6db0cfe33925d8c2f317612f465e885d29a2b02d400b4d1197a633e2684cd550ba9341629f87a687fb0f641ff83fc9a07137c68f85ce94c712fc5314cc18cea326e2d6864e98d3282c2af8a04975b2eb45604c5b82ce314e17f8806983f059c5fcc303100d0196032806717f1306e0aa83109833042432b4c178856304e02b82fb0cda1752608c55f156d20062d18800981f10dc00b49e793ce174a606c5b9060617da5ffc16b00d519b625b86db0dc608a41e3866c962313d42d78b1097fb0c043558d2f0a492fee0f68d550d5506660cc818b055d2fe6111801507b12fde1b2854297eb174c5b0c6db0cc608a45b04be984f617525f2c6651a652f862a58b92898715042614b8f84da2e3a5efc7e7014629625eeccbf1936136c6604bdb82de0b841974bd78ada2a8a5eac56d14ad2f4e2b688c097a32c3436d468381461a0a5e6c4390b412f2e21586491a62110a341c1671a661a0c18f4bc7863e205c2e84ba988522ea25e2cd6908951bae2d186ea97870c044b84bc1894a115a5dec0a31aa12ede1aa8d1a976b0efc37186aa976309b41254ba981462ea25d7c545055d2eb62af8ab4975316c46b54b17962e33ba5d1c36f038207aa5d0c7eb014629725cfc14b00d52e5e0da81ea972b0b2415a4b93836a087a5c8c1b5055d2e3e0da824a9717059c0954b8796ea278a5c1c55f14e12df60b389e896f32dbc3f34b758abe27625b8c14b02f92dbe2af87dc96db157c54e4b6b8abe29425b2c8c10ada23225b0cd4708892d6e45d855f11852afe2d88abe919f0074467482f8a7220ba382c2f90e092c1625b8b048ddf0bc43774b55860634e2359c2d30d652d4e2ee811d002620cc03383d902aa00624f5c2f713d51cbe05d872e969f102c230863e959305e45644b4d96962abc2b28a34969715842af8a2a957f10a422d4a038b7616c42db8abe9013281c4048a02969310bc14f4af38a06005a10ec33b0a4106460c8821c8ae70bdc57941898312076a2b8c57100d215ca5a3c03300b12d1625b8148968712cc0a84b418856110a30cc6190be9193632681ca8c27184c2ea4b3f89ce108a59ec5a515a52c8e2ea842b16450cae19581a28c63) (ReplayFast.packedGroup 6 0xd861b0837108a238a2721c5a91ccd382e6cd83108cb70be432d4dcd896a3732584c34d1611369e0ce869e94ef382c08344d582ba13520dec1bd01960a724eec5e700b20fea4c9c59d0b220ada443c1b50c990fb612f8886854b0fb46d341cd854a0734068433185ea0cc246dc5e71c8520be0aa8a76901320244178a0c8a670fb446d452f8a5e14cc2d0498d88e6108a49fc197044503960ac80e4869310241a446958d2a39f2411c567104504960938124925326d4180896291db23b44c982ff125123ae49189dd05fe263246cc8d911d60c1449f48d986060c0446b446791da0c0c18088d888bf119c22f85a0831306241074e399c3638e24ddc9bb0f42028c4454ec99c5e1ada763c4b707e9191e0938c6a82db05b43234ebb806e033206bc18101ad39be0198e6e9cdb134c040806a9b9f025c08c4909921225a417f89bc899f121423c84ce8e7b001c00a83768e77059c6ae47338192373a396c739122614dc39681b5043e0d9439e85610e651cb63968ebb0a6e14f4736873a9b9f0be425a8dce9d8b02ec6e74ec3858a1a92760c1b90c9934be6778d2f19d1240e022804912053afe259836b1cc13af60ce864c943f287c5aa4ebb9d761d02040c5dd00c6017c025804701013aee031800f090e11e41c54eb9808a01242f482489d6f0b74022804705ea05d40a285e7066a09b44894eb580c2017c1884eb391ea0d947304eb180c209ba488c3b9043d1ca6022804912260bcc488465585e61952385c70b0e7a084c394454f8a9e35d274cc1b11c3d2ce6259836b16721a7a321c0130876190c74c827c9d5f0f2c264827c9d5b016c1244eab89fe06b434f4e8186023a0471a4ea983de041a753cb370a6920362d9880d1add27ce4f980a30f493a961f7863c9d4713c46be4ea1805a127a737c5a50b4e127a6b5c0a31175183e13a821305dd126617f8ce9063608446b544618b4e0bec30743d988c2047a1a4c34909320f625e6cbcd002d35d62e18d74943712dc25884ad1435348e2d385dd1cdd2c1e25e8b068bf316c425d8d2285cb16dc17285f8848f17bc1234d2b804e017262acd1b085234aa094c30504f20ba2093c129024e31524f0c4b502a125061618582825304a462a48ed93c2250418288ec84b309641114e9f88020e4262bc2c715f707641034a1f95f6287a5e1c9c1178629f262acc5702463152093c1271909034e04380d29d3b0bd40a2411196a604421d2c3a504393a6e033841e85d709e41754e9982ae04625d7c4fb0a820aba1c9c40706860e4a326c4fb175d0c3e187864c81db030c0a04039807203b40e24e97870e38bc6b1458785b206e474a813f0bd2161c1574e958b3a0aba1a0c2d706813a4e7198017015e05325dac429176a11121a0c1b91b12341c157829b068200dc0578016898b13142fc47878b521e1a748c2f11d2137762b387469a9b0b246ee42c185823532748c2c10b053a3e01c8e3c9c4f17a42f380bd08e2389a746c3eb08412c265848d4491ff16e447f8d388297052c08c410f810a043a740ce810d012d262548b489d1725140f64e898ce61a0471a4e8795f638d2742c2ff1cf93a0e16682b49d0319cc73e4e7f814634ca73ec27505d539ee21484569cf304246cc4e778ce60ba273ac0a3089539ce0ce8d089ce316742c882ba864309d41904e6f895217c2724cb3903d52e3e1798b8e97b717f45ed4e1780ae385a70fc2f91c3d2b262ff8ac8875b0eb44254d43894e3922015c02b1a8539b60da8b0e8df30bdc37c4e6b9a3a36241ad4e69814607b2733c2f70be13726143828509f60df41ad8dc91c5d39965608561147109a6125824904d2088a731c4bd1a713986022804b07f5397e023804b052d397636a85f307e90afe07182ba83bf0ae40ef82be979b38bc5e64e5b81b20aea332c3010cc939661b58d1c9caf171c0ec8db49cab13f41b08d1c86eb087c15784fd06e9394e2ce85910571394615d82b903aa0c42319c2f502f218ca727c15d0621393627f81ad055d06660cc82229c97052c69a4a6d822a02b40a34a6794da299c5434e399c7227b253bc14f01fd10de2e484369407280c53b478784fe1e1a724c4c70dd1203e2b0880e9c8f089c18d4e4586c210c40a84e438bd2052271ec04b1c792b5e2ee8ad69c830c041754ad79c5e2b5a6f4c5931bd12b5e21a8ad68103020414c4e3f828a0524023860d011a2c8401b80191c7b0cf400b43d187a213f419e81ea9c77020c069495f84ae088a306c0150022177469a860d00ce257c00c46658cca0a32246c6730da2123417546af8b721aba71cc99d05fe24d271bcd35028538d6180831c855b0f341fa418f895a10f408a818f1bd60a5a0c7c4ad1c2a0a7c1568115031d185e2d686171a8938b62e38e2f0b41386e70d8e2c88bb0cec7194095857602542d0418d88ba118c0c64bcd8b922f32059c0b3002d38ce1408283002d38be1428e2e81b7036c08380df1a69036e06d81069c6310d470a4e2f850e005a67bc5ad19ed18662d686189c5b251c18288f29c57104c2704a67897e299a713c4cf1c4e1352714ca89053a0a0400b4e27822605ac0a14e258b9210e414385a09ac717246b14e2380ae260a710c0e10569387e05d81409c3b24dc18288e49c370c0c18088de900312c44004e19829e0c4270bc4b707f53856256827c92e725cc3554a778b5e))) (q (ReplayFast.packedGroup 6 0xbcc00281c11e2e0dec2ce8e511bd617641b7821e874f122c2f78195074e0ec44438ac4880f35543c843a7886a17bc13e83431cbe178c1d38745161e070471743a7886a17bc13e840706860e341d38b92891711dc251819505f617bc374862509160ad40ec8ac48d5f33044c544a3832a0bec23882f709451a16458876302ce220a33ac92914a9128e1678b5b1e36157c6d68ac08917065417d85ef0dd218942e482f31836055412d8dcf16250cce2af8994832b11c417d82f705e61e0c0ca876906660bfc18087791212028c5fa88d508ea23e4228834d06aa2f8446c433388e61a140ca82f305ee0bec23887830666122c25189050ede11e452544a385f611c40ca86850666122c17982f70f06059c3b884790ede1efa245ca4d02ce1f02199c6850ed2065417982f705f611c43c1848b08aa0ccc23c84a30146059c5fa8aaa894709d43f7877917ea23ec6778ae31e090cce3428769032a0bcc17b82fb08e21e0c2f7816904ea122c22a87730dee12e437481091d0a19d469484a3051e0ccc35747738ee6028c5fa847912351a1617982f705f611c43c1876904ea065421a848b08aa17bc18e86810d0a198c33983c7051e39f40848d43053e12e426f87a301461f5c37b87728f47293437b89048ed3065417982f705f611c43c1876910ca1d4c239885d02ce11e478488628f1710d45b8817d099a0a7a3b4c19505e60bdc17d84710f060bfc3b488070ede1dac0b38473116d1da617b876908f2232a3b4c19505e60bdc17d84710f0609e42f7847908e622d43b48167143e12e437481091d1239020cac2f305ee06543c5847911151e2e17b82f3032a215444682fb08e21e0c3b7c5b9060a17bc6b385d309721b6c37486731cf1065617982f705f611c43c1827508f21dbc4f688f31376386c0ca84b91a910656179847105f60bdc4dd88f304ea17bc3748109032a0baa3b7c2f305ee0bec23887830bde10d43c5876f1aaa23923c5c5b30ba62c6436d86d90f4619cc67983051b321a3469c47838f0624dc433877b014611e45fa89468f0711cc3c188770eaa21bc429830302ce201c23c88748f0711e446f878b01461e0a3c5cbf513021e2c4ce48df983e23423c1c77f0f061db23c5c8df04e616e45f2897b0f15237e4688bf511bd307e4b489670efe307c4b0478381461e343c1878b02d22fe25aac9650f12028c43946f785fe09e437b8b549a93352469c4f2792c639fc3c24c1198222b0a792c91f0abe24aa33ec67d04aa0ad2791c2671cd93c7e2388f1e96fb2a9c5be87ea9e3f11e478f4f21824638d278fcf1f1e42158417d8dac9e431584560492d869a1142148c92d05213c7e2b082f711853c761808d66936b1e6405189b49e371f7445d8a511aaa2ad278cc4650c4a1ba2475ca551aaa1f8246cc8d911d51a36084868c93170c0473e462390e2258c3c28d5513150ba62ca858d0b32167c49f40e59a0a1f72069c2eb05d2034c311856e8127024c07241978b3a16542cc859f032e095412c85349e2f046414b4f15812e0472789c42d0982115a788c4bf1b1d3c3e182822c9e1b0c1469c4b83970629e2487c5b30b5a243a54cca6715313abe05880c1002d35fe2db8d7e8c870f34321418f8022063a21dc59b08753a662c48f0c837b0bdc0de435d89660d72746c4a71d5d38fe16b8e989bd317f475a4b37808a2cda501c3ff1d19043e091810e8c6b1734501415382a618d22c3c54b0b0d346620685dd1a3207e400c4095850e0252134c2f304d1063e002818e887710ec6f44e3b8bc638fa156c4ab0559280e2d68a0286670ccc71d421d823e08741fc418983120832786c5910b3a165c49a4f0b895e106c1b283f49e1338d440b8d44892313742488411077a3b1a336c4290cd93c1e25182a68e3f12fc6ca871f1a813c1636d867305d5238617a88e0943f059c50f4de58a9a37924e6c9cd0b9d37ee04e8dfa9e0713ec34f4f0186ca3bfe2a68b929dfb15346b24efb8b4a33f277cc2ff05d6048c4034ef7835639aa77ac10b0602356268fc2f304da347a095c0a302553bce54b810b0fd93bc655d856d15813bbe25583cd06be0fea3d1c9bd01461e8a776c1c704c2081a567c54b05950c3e12d81da830f061c18746d184f21b4247fc4ab159d1bde47f86f10dee198c339849d03da38d45718e409cef155473b4993932614d2775c30104592b5e2d28ba315ad35961b2821e9ab3356437886730cfe359208cc119023a055c13e4ee9802200546ce868906ed3b9e2a38d7491c30b24470402f828a00bc0a14ee580be05f2607c1d11ac5023e0478c0e9dc70b340ea83091c411e1e68e84fd07f9116613f878708b12ace2b2856115653b8633c81bf03d524d6304838e8d9b158451d4361837e17bc1b086cd0539235670d89348d7312f435c4493897a23542494e0594ce2aaa404c8091c0a14fc29e8aac9c0b381455a4edf808615241074221802a088276ec2d71c3d39ae33c82149bcb39ac6c4867906b6379269bcd6f1a6e303276dc2f71c660a7235fc2f10d7d0b061788e91006a0b02162c27f058a02fc14d4ed984fe0b143474ed7859a388276ac2fb02853b4e13f82c51ac53b462d68a968d830bdc3604ecf85ee06c44a04ecd897a29aa765c4bb14f9399e5428df9152d38a655184bd1579356e2c9859f05711a2e2ff82f50d1511460518d5b0895) (q (ReplayFast.packedGroup 6 0x25ea072c0e1059a1ada06ac0a10036029c0f686611616262c33383af0d5202ac239812f009a280423680d507ca192452640d58142006c05381ed0cc22c2c13a898b0d52065417d846d0a3a17bc1b2878707f614dc1de8dc70cbd02ae05080a7003611cc0ca82fb05e602ac4e787cd1502042c0f686611616262c55040ab8abe11cc55240a788e625fc05584710036028417d8bf5014e1dfa055c4710142006c17984ca814f059c053831f13ce1a042be8af6814f059c05585d30afa0a3c33383af014d02ae36d84a1014f01c409840a1803611cc0ca82f705e60284053886f10ce21b4055847110d502ae0b3867b0d9621da053c2f708e622cc050819505ee0bcc053887f02ce1762053c0a108e6065417b82f30036042c0538167015611c443d89491a6234ea055c167097a2232053cd5d0c761a6c4a480a708e221ea053c4710929028617b82fb0ecd006e2388473032a0bdc17d837b05e619942f7801b0e5a1c5438987110df6042c1f0401b8926038417b837b08ee065417d86650c46115417982cd0d1e02840b08101014e04b40d2810b18fa30bc072808301aa006c31d86291a261a6c1eb861f015600fc1cd8b40834b223c29f853d1152221c455412d8baa1b6c25080e50216176443f40e5985e01b409640a786f60bdc239819505f6199417987570ec21d7c3bd876a81430bec0ca8493059a1a3c070837b05ee11dc2388623013a115408380410142029c3ae87590ebe10ac3d180e50ec617540da86db04522d041a6876d03d5029e1128127024608ec1208c7d1916321c04180d50046060c30140a18926038404e82cd020e0bec0ca868f05ee11c41bd82f30cca188c22a822518fe321404180d50c520f5c19380a705fa0b9c085812710fe227c44782410cba028429f81a519250b9e1bd82f705e60bec3ab875901ca1972053cc7f0106321404e8c9d056a0b9c0f08c99192608ec0118647014d1a3e78a883302aa1a3a2eccf09115d0f862ea86db094208a433f8b410c92239c1a683e1077a223444e8653009a0fea24ac8a506021e342ec449386f6188c17b82fb0ea611c442b819510b60bcc239885510ba059c332810b0856124c432437b88e20dea177c2ef0f1e1e0424a437b85e60dec36b89b88f1f15644db4781897a26f236bc2f3032a0bec1bd80a30f2a10ac3c7866504ea1b5c0ce87810a6e175436d822916820d340f584fb0f3a2c443cd4781843e2c3c157834d0f3613bc2d783228daf0bcc0ca82fb06f6028c3ca878f0a0a19942e686e70cce114c1df86e5168217542e9834d0f0216bc36b879a8f1f0dec0ca82fb05e61ecc21f80a3136a1e5421587a308ee1e3a3d9c47105e60dec4dc47a986021df23aaca1114b10dee23b837a8daf150c3cc437b8cca09d40ca82fb08e21b5c3aa80a306f605a4784437b8f521f2c21587a30fc20dec29e88870fc90dee21585d517d21b6c0ce822916820d340f584fb06f62c443f247a38a7e2c946c2476d8eda19e23ccc2fb05ee3c6a3c0c0e505f61e9a072c2fb0a7a1f8c44380e48eab1b5c2388665032a0bec3aa87b70f821dee25e8f1c8eab199436b847102ce3c2452f46d788e21994239819505f61b5c3aa8a4102161ee23aac47308e20bec4f981950cca09d405187c508561d542ea86db04522d045f4834d033a14443e681eb0fa213ec58887ce8eab14fc29e87cd110e1f3a36bc47305f6199435786d701461f5a36bc66508e611c43578a4c8ccb11c417b82fb16a9188e3cc843f05e60bdc17d86d70ef611cc31180a30cca21ba311c43f032a0bec2e682f70f021d54690842b04f60d342888d53033a188c27781ea8f330bec36b879908e21dfa3ccc2f305ee0bec36b877b08e611c44b0866582ce2fe4332477b8ef6219c0518471126d1b5e0ca82f305f61e8c2d982f70f661ed43ca8757085609ec6a985d3033a142427786db0f3208a436b81ea8f6b028c44447b385e61e8c23889b88f470bfc67788070dca12743c8c07b06351e3645084bd113d034e06982a68f07097c188477d863a205c35547798ac222623b9c9950ee315844ad476f80260024066476d8b3a166c3b4c0e301351bde33282928d9f11d44cf43c3821610ac1e182ea8bb3042c6ac406180c238bc2ec467d90a61db405188d08ccb21dc3c680a312d118c60d381b3002d17662e488351d91132e5fa89368947219c6cc885489170bfc1754451934e0d444d0440782ce38d21d3c59d050e36a20cac47703290dee3f48d5514b509161aa8450832b0dec2f782fb1e320e9c26684cb098e06542e484351cbe0bcc1668e511e462d3417982fb0bde190c717867d00aa06cc122437b832a0b3423883a706f617bc17d8f19099a12e40ca85c91e3e10d472f82f705e639442ce8dcf050a0a1c471848b069a0cf475d8e8f1c7a2b5c157802d0a6e041c0b084a3080e25743d984511425101e20385d9129a35543be4407880e26922eccf090a3b1ed46aa8a14891716741d384c709720bec0ca8f1f086a17bc72f82f705e617b42f185e903d6067428e81c11c5e347477785370916128e43c8869113a18c444d448b84e2378c51e8a2712ba1ecc4d781670cc90dee2f782fb08e210d41bd801309fa190c78b854b0d9d0dee17d83a70bde3c6426681950b9210d472f82f306f638bc1678e5086f717bc17d8f19074e13340ca85c9086a) (ReplayFast.packedGroup 6 0x11dc40440a7814e14fc634847705cd10ee2af8a58823b023408e43d78a7e31a2173c0a70a720b9c2e6880914ea14e467886db04520f5c23f8a5685cf029c29f82e718d10f5e2858d1a879f157c53c42e78b8e076416683ed0e5a0df429b80430ec2082a053c0a708e6173417383d6816f02dc00b42e7879e029c16489890a6e171c53882e70fba2adc24181d907da047c21d8a8b0216131426485f48877129c21d8f16879f276453882e70fba2adc1e78a8b09823bd44c443cf94e20f3c0ec82e70fba029c39685370bba10ec22c88bb175211f452844c98ad604b222cc5c703b20b341f685a90eba1162262c4c1085a0adc15d82fd019e0b921f6c2871cb50b9e17385cd07af20241e7c483014d0c663958b4c85cf2adc53885b1014e1cb429b81d90e5e22ec1e782f5058e17fc0bc8319065e262417e8309061609d403582e7151610b426084c509de0e1472b43cf94e2029c2418cf10db233cc1eb83cf15150f5e6798ab709820f5a1e7c72f1176076405384b10a6e10ec4ec8ab713120f5c34686ae86330bd40bc82c70bfe0cbc185830906fe01aa173c4b10876132413e8e8d15920f3c69e40a7953a029c3978318822b04541734319917617341f68809155a0c6423b8a70863316bc2e986d90d461b6c33182a113122c64373802308fe2944214809f064213e427b8abf1aee0c621f6c0a703b21cb429b82cd0c3229c43b68e211ac604b420683ec8c330b340ec8537156e171c25f86191ace15ac17e89928edb076439680e11d2e02e402081068ec318c46cf40a7814e2dbc3ed40a78b9a029c40487610ed9029e0538989153a27640b38f09156d1db623f85028ec33b3c6cf40a78a6e262455b8d451b3e1b6c767826d0cc622ec0538c568ebf0c2c03542918852028c14884448ebb06dc1624759897e1862281c7dd14a2355445d408f811e02bc281475785ba1c4238ac2fb0e27015c25b814485d70c146798b0b1a7212e4175810916910cc62ff817906611c462ff89988df733bc62986e5093a1bbe03d88ee8daf12bc721460385ba19521f4c0c30c050f7e133806a87bb1b5c1f483df07ba31721f4cccb07d2317a36bcc6119a60f8c66646d3833a1af2367cd6f1a660674363c09d0d7b1cac6bd863a8d4f0bec35346b983f629da35bc1551ba1193e6fa86bd0b62193a191c4290b7613c419146a985e609b41bd80f906691a9e02b82488d37157c505435793ee0d5c503467b85ba013a059c0c5016519de0088e4a8ccf0b5417885ff02f60cba332c1bf0495197625786a68cb717fc17a87d88cb3032432d859f13c1191e2148322895312a4363463d85fe391c674463b85f61b4a314c2ff0639188e01b8dee8c071bbc35f89e50506180c6fe461f907e15a451546038dde167c1ae8b4c8bb304bc66f425784ae0ba22bec0c30af70b541bd455986d612cc59d451d8b220852072c28701c913362f481428997095412144979b422b0224ac047173d124e2f285ed066911d6026824a88df39d4051829088a316c4487415199da054221bc437179911260bb84b11da910f633b87e6880716d435c43e58a9635d21f0c3f30c790f4e1e989a285630ac42d043d7931227645818ab687a72834507889117fa252a1d7ca9d14e212fc55b437b85ee275a177cbd7154906460c88b35056d0b9e21e809a848b05546e7424180ce108a11dcd8b154106962d38402832b33bc67a8c0c822f045c26686e882a703fc5758152825f3bc4563412d8b2a167429a40d580ae0ff2055c8491081029e0ce86e681430a1c12e404d88f20bec00d87eb08e6006c0ca8479009a02ac06a898101422a1c08580a31cd219843338b0b075e029a06ac0d5003611e40ca8a9481ab035400d84790216266a095c0a31291035605580d5014601340b3801b032a11e4095863b1a521a6c4a48e6912f1035602681670036065423c8471148a259c085801b08f201344b380ab1d022982026c0ab003611cc0ca82fb05e617bc06a893d13861e5c4ea810b08de26cc23a8e69014610ac33086670d520ebc1df86490cb211241de804d069a0fec22840d5832a0bcc17d80ab003603544e58795127611bc4d8812d138a0914367412d81aa065417982fb0036272c23789b112761e54055892d17c1035600d82f313d20bcc06a846f13710356055801b05f60bdc17980d508f2251c08587a081ab11e421f87a11376252435083d302ca04aa055c47905ee006c46340a793162e2c55540a188e2292a00dc0d501560284053801b0e1214f429f812d05e6277a096c2f3110e276206ac2fb032a006c05080a701aa04b40f6866116161aa42398b190af63b440858657092e1564552412d83da114c3728667075e35147798b8a81ab028400d80a703da114c37280ab0b9a0bec2388bf50baa357c29f87bb110e1e62055c4710142006c05380d503da199c1d780ab032a0bec097873b025904be00d80a105f62fd43de412d97ea07b433186810f6e101c52340d5832a0bcc17d80ab0142029c00d847117ea07b43308b0b0d5209d44d8879302160bba055c0ab08e60bcc4e940ab8142029c13a801b032a0354055810b025902ae050801b014e07b433383bf015611cc0ca82fb0f4a1f1423687b9085611241a68efe81ab028400d80a703da1984585847305f6262c09780d50fad04be050801b014e09d40ca812d9da2))))) (q (q (q (ReplayFast.packedGroup 6 0x132e26584678036143423345c59c02110a29ecd550eed143678083748997006c5a683671dfd119e00d8b4d076a3bfa20dca190ac229e21d3c41b16990dd605385cd16b63c6c1a0c50d0abe09ec495423b94c608ea19fc4cb04110be623388ec822f1d344138d550fe9034e12281550dbe0532062c27b110102ce06281b7035202ca062c2f90c0a05040628e3281670be40598e33029902de16e8ede8037173439685370036034c40481170f0616cc3d18e4d1722341c2ce84fd069a1b0404e80b7178a27d208bc01b0b9a202406980a70e5a14dc29e89270f4239345c88d070b3a13f41a686c119de027405b86db162a295a069c01b0a6e034c08b8c69067e06d4338821e867f0cfc08bc01b0a7a14fc55680d30a6e1e840da821f06d60da2069c01b0a6e1e8c0698c69068227d40da821f069a0e9c3d3837504c209b44d1801b18d206d429b821f069a0e9c3d387830b66279c58b8161013a1cac08b437585f60dd21d3c78304e61e3a069c7a30036029c29b853f0a7a2ab4460892714ae16940da8b9104e6087c2cb834d01a61e3c3f184b1074e277c2e28abc8f1f028c49c40d3814e249c551878f01a62af21bac63b049601441ba47a3867e1e8629e801b0f0d1e0e05388f680371e0c443801b18d110ce0d78cec82d310cc680401b803611f40b4479b923e171455b478395b614dc00d8d9f09f639620b4c169110e14dc0b4801b09f6396456d46c583723b72153c1b901d905a629f80a7123e2a746cf82a713b205a44c4457d8d7a2d322b5ccef0dc60f1c0b3841509c105a60b48c52854f006c29f826d014e247c2d9857d1176174c13986db0db2198c33586c505ba14dc1078207038e0a9c17e8101009d034e2d985d30db219ac67986db0ce609cc1828f0f01a623ea00dc01b110e15ac0ce801b014e33ac37dc27b0c2f36fc495456b8f06006a249cb411159116605189448037006c0538c690a7e2adc5388a51123e367c24982f304da11643ab8a9c87af084c697402b84e616cc6778d5504f625ec37287dd033a027424e86bd1695006e01583d70036367c053891f036233bc36c866b014e247c2d68537131209e41828cf7054e15ac0e3812d1a2e1bec4ec45c599de1b9424e8114898b0d44515401b803600ae2628ab68037367c1eb801b0056124e6a286e5093a276408acbf900f627c2015c0a7123d006e00d85c5014e1cb429b82dd04da1c4454e88bb123e29441398d450db23554679866b0fba05d40278493066a0bf42ef8cf71bb2185c731856b038e033c5458387025a08341038115086a00aa3ccc5010a691e3e4c8853d12951dfe17d86688eb313ec19d8db48ce30dac08bc3690a7a045a1b4ca3115710d06448853d11810b9677f8ada822f1e6c50540a7822e11fc05341f988661e52053c1f9014e14f45078a0b0ada27e408b875908fa27fa053c799022e029c55c82e506d628c2172c799014e1e3c0da878683f311c408bc0a705ca045c338853d06821dfc05382e506d20d943bd872d0a6e06e40fc477f814e0b9408b86710a7a0d0477f877f05ca1e7646187978ac61fda3bfc72d0a6e06e43ae8ec3015e39aa1a0c72d0a6e0d0444846718e5a14dc1a088c083f33b0c15780af0cf104560568114822f029c08b8dbb0a6e171c0ec840d03f21cb46e48670822f029c29b84fb022e1dfc72b441789620e9a172c799022e029c172841714ae14f44fa879d0ea9105e20b8abd0a7a120c50744178f2e120c20b479d87263c2a20bc53d13f2105c505479b8ac227ba20bc0a70a6e158c20b881a8f2f29d405385370f0e105e0da8b09043d0e9e2ff8d2685cb1e6408b82e51492297c52c8bd50f2d0b963cc80a705ca2af4561853d141e213c2b08f0114750b9616681170f32383c053872d0a6e1e6c3ce8043074e2b6c6f280d905ca2e4417e8e5285cb105c53c82e51549105e2b68cf6874f0b3470780a70e5a14dc6b28f0106ca36241d38de5033a06ec68e80d90b3616440ef82bb03aa1e8420b81551b1a026a3d0c3931d8e01641fb479d8a7a27fc4fc8a0b0ada1d623cdc1171c1e029c29b8a75154612fc3c381b5043e0d3462a4799814e1cb46dd8da5081a01ac12985370b8e076427d872d059a0fb4103877f0f291e5e3ac8a3e8f2706e44a0477b8ef6226208bc477014e045c0da87930f0e14f419fca0b0ac6206a08bc477059a03840538537055e394c17e879308e613f42ce8597043e36242e485a50e5a1e5c19f8017022e1e6429e89ff141e2bcc4fd4799957a2a3c7148d66822f029c29b82af0b3a379c0ea872d095618ac08b806a8f2f14dc10f8041006e083c19281068f27169427d8dbb070e346471287928f2b06ec0d580168f271cb429b864d1b1206ec00b478f8a6e087a3c6c4fd09fe02da3c3cab90ac62112366c6cd15851e0e27d895082e305c408347818cf234723bfc33b1a390d0613f83408ef71584461476d82aa1e0a3b0c35f1a391a2610f835f0d111c9e25f8d408e431cb429b8e5506d6156468e84ff1d5d1c762f983f682fb019c0be46f1908615a451742e5897e10a4172871d0e4202740678726894f129c2f846af897e225a30cc7f31aaa209211dc23b150117d62d38ced1c59142e36486f089f32acc51740cb809a092205bc0cb016d13de5ff80b9020d13262d684bd112d131629f8a0e88b335146b886e285cf) (q (ReplayFast.packedGroup 6 0x32406181bd0ac6158440e874318b6200a064c0c3037a37140644115805612446cf4087810a061a015c1150f2e00ac08a8087110e006c0d188a2822b045401580870172006c406819d02da377c3268d55032905b60b68d55110e06562d985d10db21a8c37083a90f860a8c3f1416d910e065208ac0b902da16cc00d85d10dca127408a88c8834716cc2e886d90d461b841d488a7054623020b6c16d010e16cc05c801b0ba21b9424e86db0cc61b3c2d9801b0ba21b6c33985631bbe1d5c40584291a5e155c6a9416d810e05b43bc85610eaa35543d8416d95b60bec01585b30172006c2e886e5093a1b6c33981b5022f12643b8408788fa021c01585b30172006c2e886e3078e1b6c250877909660dac08b87671166229c6a084bb115a10bc254809d0151045e3bc836b1d7e02f46e68b3906ba07e2054cd410d1a2e2a043c47d0b6602e400d85d10db6198c699809d005620340ce8b39010e006c2d985d10dc60f1c2b087b1144a2f1c0b3807f09c1021e2d980b90036174436d86631a660274015880d033a2ce421f850502421dc440685b30ba21b6c3318d33004609cc36c866b0ce60f5c17f848b1a5e0aa40438183034605b4054402b8afa111c2af802b022d15f65ad85b30172006c2e886e5093a1b6c331880d1a66067404e857d1b3d111e23e8d9f16b602e400d844708fe31a45b6856b16dd111e2d985d10db6198c372849d0d9e2d2a1b0cd51069a027433f81ea81731e3c4e08b87017216cc00d85cf0db60d8411489b91aa20274223467f8b3a1b021b0c0c306c10dc61b584a886c306f42b187a30e0205a61b5873306ba05a45a141bd86c227ac0df81bd0d8239141b88e328923030c223c2d706f502e605c801b16ea109c44485b30b9e1b6c3318d331ade02740ce8b390865109e44485b30ba21b6c331879f1cfe26e205ccb750d8a02e2062c35f1c6502e60628b750036109c05c878f02ee1cac21940b98b66173c36c86a30dc20ea436d82290cc6027405c80ad1a6621f438784290cf2111c1a682a31a3a1514442442788fa26e2062c0c50b66006c2e786db0cc62dd421389b3137e10a449e86d109ea27443d086c51101109e00d80c5137210cc4e0842918261e3a062cb75017a109c219836b167203240ce80c4884f006c2d985cf0dc60f1c36d867f017a10cc1b58b391b9a0324254819d084e09ec43f887d097612423dbc55f11f91ed60d681ea8f1b09cc3c642ad86be0ab23d9c19d013a2ce2063cb390d3e02d606380b50cf11e965828e3d1c451e8e2b1880e8f433af46b7419594be065452b46df8dbe3034464478f8ac620623c6c27910cd1e266738204854710a42d982a28f0715340dc8d64849f093c0ed42a389ea2c4429482a3157d1d8625a81eb1c92375427e80c71a291d5e4168b2f12e11cce34f8ebf0f1a2ce20dec2f715120fa40f5859d03790d6e2a6835a8d7b16dc78941978b1a065a2e9c00d0ba50a9e17882a681931ccc06446438956190a218c5e11c750ace27e876081270acc049435d88620d722e9c0071dd10d864f5836087d327ac77042a785a60a9c1f4446788ce174c07bc2d70df20dec0d8826d01e2095412b820501ee013a2e9c4671d9e221c2e2ce0d0036173c372849d18222e1c08a8f248ab30e1c71945398496132c124450d8d4e18ec265c2670445075e0eb8267040d119e7608d9e868306dc01b8140831f0b5c719878280572abc4ec8a51005622ea00dc0a7031e3c94053818f1256006c2b0856312023c043ff418f8682063c6cf8e3f16b6367c5a680570b66174c13d8d910dca067404e849d17621af45c3418f80360d042d98537031e35940ce827b19d5063e00d872d1bca004c23f850d0eaa063c2e9834d0db608a423b85c486eb09b456d43418eae15641a0875705ae006c021846706ea132c2d985370f1214e40b389e704c2083c0d88d9e8f131d5c1a0801b008614dc19f47839d2600446ff433f85e2367c0d8826d067d1d5e29b872d00360d6c1a046598bd2090a219c56113590d6e0dc835b05ae0a6c0578de48193032432c89e1038610ca0cac56d03291b7e5b288c286b71674140828306b637c235fc23d00b914e64ec853913bd1abe5b58a588ce31ddc3f3874f0f3e2cbc3c44559803615641a04617836e02fc35f455985ae1cb46cf86f906f60a0414180bf06fa005a236ca1d0ac22a421bac48300350d8e4438ada8683006c1a0837506c615642368bf7072634922acc37500360d8c1b3850d85ca006a1b1c375003614dc1b1850d19d63592286c77b06c70dd400d850d1e020d8a29ecd1b0f8514360538507162e1d54051843c8a0f24042b0892a89972a7429c8aa286eb006c23f837488cf1f8c29c87dc86c7029c265434186c6006c23385371aca0d0405385070ab2027430b8b1719d5141e1b1801b08ce14dc6b28341014e33ac265cdad0996158c3a744cb9bbe158c0518b170ffd119e1a08ada874f14f448343639b3e0d0600d834108ce0d8a1a0c01b074e0d0223dc2f304da1d5a1a0c36300360d04233ceff1d4a2e3a1a0c34108fe006a1a0c34108ee006a1a0c411014e140c22883411166229c35788c88683029c1a043638036119c23d801b09963c0423384cb0822029c00d846d08a20d8c2598b5b170e029c2e986db0dc6198c1e38d4b0a1a157c2838d531255143654e8b1f0fb9) (ReplayFast.packedGroup 6 0x82c14081af061d0c6e06981b9067d06be2338dc0832b12240698587067d034e16982f101a6279430b818f032a11ec0d7836115b506be18d832c81a70c5c14580d303720c6c0d7432d8516034c18b81ae837f112c6ef40d381a606fc154c2d505e20aa416a85cd05e207cc1d341bf85aa034c178832d138e160c14081bf08ce083c105826b03b50e9e388848886c30d7c57641bf81a60c6c16a832d138e16641b085ff0cba06fc56d43618b9a1222196c1b901a60cfc18dc5cd08ce154218ac401084502fe0a080bf0172016c3324093829a024c08342ff841a0c3c19642d985e207ec154c0fb02810a762058daa82db05b414e839d072e310a14ecc4907323342115ca7b152a1304563417b84560a72069c195090a199c17882d50e2205ec3f580d301f601cc2af8ab50bfe28dc0dfc2d505e215cc0df80b90cd20f846ce8268832b065424442a3897e1fb214eca6b15521304733422b9bf23b2c733421780d2181a0fcc15d09aa01a418a41af918606bc4f141bd9b8202e473240d38282034c42f8124835f2b040cac58705aa17f43548d9e82db335c622839b199905a62df82d91b61045e2ee84ad0cd1045675f836b1b7103160628b388193293c4d440c59d7e0dac2598e4507fa00c40a88eab00b102a63218e2e8113262c79081ec805700ac49580c5011203242e2802b003636fc17b8adf022e114405780bf0ba20fa436d834d0452241c68d890c811300ac06480890eee241c4868ba910c102260548089019200ac0bb801b1b7e1cac04e890712662ed448640c988fa02a2062c473015102c675f8b390d3e02c4060867881730bdc08b89eb037e15cc09f80bf018902a6015801b011202a42e28dbf02d20bdc08b809d015e02fc1f4834d0baa1b6c114844b120d02a60158919019200ac430801b0056022405488f1074e1754372849d0db6198c48380b910c103260158dbe8173304c5fa8581013a1b4c14640a9805602242e28ebf06d612cc00d8563015221743fd8eab0172027405880c11a1219e46d340a9805617146df801b0056175437183c70db612840448ebf06d611c42598eab0192045405c809d01620304054867910b239cc34f40b981723922054c5b11d7e12cc04e80b10182113433c869f033a2f443a981670152193c42d4115805623c2064c36b096602f470b8b051c8a12a46e5408995be00ae01580c9022a06540d7808903f206f40b484730b66006c2e886db045219cc6ef87e7132a05b453c41f981922b6a0cac0c9005606f42d9801b0112174436d86e50ce612740fc897d032a20e20fcc7e702ce314c4ca41699d7e030c0b441bd835e1b1408a41af8056230c00d81150a0a278c4ca85b30ba21b6c3318d6f0dca1274339863d0379065617f8ce904560c6a08acd9f019316cc01580c905ee022400d85d10dca127436d8673132a06c424c40c98192045401585b30036230c1398195035e2f7c32f41bd8b66174436d8673101a09cc32f8023042e33a20d7c2730b66006c32f87b304f5065601588c304e604542d9801b13c6197c5ef847f0fce11f4634856b1549032601585b30112006c2e886db032a2d3433982f70dca12740df80c8832b16cc00d85d10db6198c01588c3035e11f400d802b118616cc2e886db0cc606540d7c1af1cfe1d520d7c02b022a1f9a0cac0890056045423f8a350fce2a942d9801b0ba21b8c1e381671c56282a08ace3f005602242d9801b0ba21b6c372849d0ce60bec461880d033a032624c8994817307040a8408993c600ae0158473011202e42d980c900361744372849d0db619cc2b186711016045441d4089805611c405c80c908aa377c09085b30036174436c866b0db6158c044880a817302e4015804d035e065400d802b019206bc23881bd0b66174436c8cf3053a07e444386de83f316cc2e886e5093a1b6c3318e7f03f21fb214ec5b30ba21b9424e8a5f03f30c0c4f8807b0ef906f60d7802b009a02e40de80bb022d06f606480b9005606bc23881bd08e6013425b85dd0cd2070e2e68600837b16cc00d85d10dca127436d86630d9e08a40de81770e5602744518949115906f62d985d10dca127436d86630d9e228c4598c17115906be2d980c90036174436c8cf30db619cc2af8c11035e262208ac1670c51022617f86730b6609e424581150552022421584e4835f33a42aa8c0c81931e3c01580b9019201345ba819593d6045c05f80af07d20d7c0c74117837e0a7408b859d1bc1045e0df89eb053a3b6c2ce8ba281931e3c015801b08e2109c01580b90036032402b84b7009a05dc0a28109168a02742d985d10db619cc3c6865f09462232064c5cd005602e45ba8471003626e406484b7009a177430086688193274c60b89c881732b6c2198cef0dca127436d86730056013405c8b4b037e045a05cc779003600ac219804d19de1b9424e86db0ce620340ce8116805700ac0ca80c90b6602e400d85d10db608a433985631bbe20b43a78d511df2202a0b6cef91aa100ae064802b017206bc2d9801b02d906be05c855f0f3505b62e886e5093a1b6c114867305ee06fc24c896512e206fc0b641158b6604520cac02b0d8a06520d1c283050207ac1af836f002d06560158e3f1b3d05b61b08d1a822b34bc2ab86d0819311f401580c3022a03243998ebf09660dac0d781c302a1032605c802b022a))) (q (ReplayFast.packedGroup 6 0x2402062c3710189022e25b80d48043022c0108ecf032902fe20c8d0e81170084767808b01560b5c04581bc8177078415a40af85a60d5a045c0f701163b3c015408b88ce367c0dc80f7054e0b0c3c9827f0d4a18142f78adb015e07ac730859b0b2213f407680bb03aa02fc15c808b058a19e2057cd9f03722b6c39982a70f26178c16186a501e202bc76981d101b503c61a6809d014e18d42e786db045206fa076cd9307f9039e07482b481b709fc07b85a90eba3b6475a8437068e005a05dc27f05762e6405d40c390461bc205fcc1b1c9e0a7a05dc27f056e03dc352892f0576039c10240b98b6216bc537402185ae0082047c06903b5008607b802105ee023c2438294816720dc2b3883a81230ee4127408f811e1214048408f80420bdc12d80210bde023c47a80b3053616740d180ba816702cc06180b90177008417b8d9e8173161c24440b388f2024607b802105ee0a52047c02105ee083407b802105ee00ac41040218122161c160808f004202442cc8800812302442b880f700560c340a9409180421c1407b830d011e03b405f80210962167c14180db0d8a38fc05d8e1f11ba05dc05981430122041c02181e118d204b411080b9067600ac6d28e391a6a38542718cc7092e266c426821319720e5c65d40ed8bf605a206dc0bf0042023c25880bb1c3e05dc35c40bf88e6023e010808f01663b1425b80be811f0054010808f01e2036c1598d9e81b7023c010801501e2036c3c18d9e81b70084047801501e203b40ca80da823b297c5ea8a5881e306c428640ed86fa023c01084b701720cec18a83f481b71b142a840bf92060b6a05cc04b068602ca047c0211c7e1b14047405b8b7217dc78386f280430aa401081b7036202e475686f90502132c05f402185521be401080db036e2d3414081b1090a0bc407680f708f2133c138805b061a053206dc1b705522d34481818f06f61be414081b100421214178811d01ee0c342a3819701f203ec07484cf01e20924105815f070a2cda02dc8d905fe0be4278817b1786380426b4021855206c407682590df2166401086d7036e3ae40c780f70c8600ac71c84730456036a010c25909060aa41bd809d036203b407b830d06e631a4187802b05a600842a88809025e15c467040218df20a040d881b70516148c16a8ca9044a099c02d822318ce32e4010818303421904325856f00da32d40f38c4c85ab092c31682d484b306dc1548b4d1206063c37c82810362089407b830d05160c6c1ca804306b200ac12c8e3906fa04bc6558cdd18a2009416c431b85521be407b81b71206063c0d880ed06f602741868c69061e00ac2448281036209641c385511012176212cc57104b2090c13383850ae90c3e46c8e3905fe14fc1aa844b077e1b8c70685ce85b300fc30e83270342233c0c18cb719ce32f2169c2d305b2294a17fc9091c3a0c0418188d0836f06dc46642a9832a0aa2127c20f049e082a178c0810c86002c74942db8e621c0a16cc35106aa28b2169c35306aa284a154cdc1054f03dc015429580563702123c55d092d08362c3808e8353177425341539c7204bc664414d82f63312040c6430956020400b40f781ee00c44f2835b1b3d04fe4c78a8c81b7297449887eb152a0f0c4cd40938bce0ca474e408f8c3e15942b3881e806b299c7028a99097629fa018c035006203ec35940359b3e00c407d857a806300c471f8034806300d46f9808f122600d4169809305e205d405d8e1f020e0cd446d84650bce00c40a18e3301b638c41e6805c811f023c6f98034811f244c09f808e82831314528413f852a0a0c01a82d301260bc413581b702ea041c06f815300d61afc31584b71c6d023e1698e1f006b00d42398092806b0b4c039809308f200d4767803505e21e4c6cf4035854e00d416982f1011e083409f86d5062a06a40a0814d05520fdc01882f105a6053414086b30af6154412341a98daa0b4c17882d9037206c40d481b70aa2127c123c9dd05fd04fe01a808f027e083602480451226091c47a408f854e00d416982f1062a08340478141029a217c14182a907ee0d0c6fe408f806a0a9c18a820d027e023a106c003008a012c48983f713d6127a047c6d504d609b46c9808f037206dc24f83f704823022047c6d505a60bc44e3808f05521c7209fc09305a60bc416d813f035206dc10642db81260e1c30b8e3285831be46cf425b8372367a047c2d305e2050416c836104d615440474035806a0b4c13f80930b9216a430482c11d220bc40d4825b15ce002c106425b812607647694035806a11e4049420d8b52117c1a38e92806b0dd401a408f938e082c14081da806b109416982a7006a023c3598c6906e606262a8816c811f0b4c16c81b90aa20624106825b011d0b6616989c7040a0a04187808f81f2013a01ac9e505a6024c1788035028205340db8558806b279404985a905b200d414a81a9011d0b6616982d5841e14b410242a9868211720d7c4e70849034e00983768127024c0d782d30126034c154865b03e6387a049c0d305aa17f404942d581a60aa42ff809285530a9c244409382ea02ec04940d3854e034a01bc03706ed024e16a82f101260cba069c0d3035e0b6423d82a91b810b660698489035f0b5417882d913fa03ec2ca82da832b161c6cf40d381a60b4c0ca84850cce11ec18d8e911a2e) (q (ReplayFast.packedGroup 6 0x55c16e815d065e179c0a180fb05ba05d4025840916c605740ab815b0d160bd4197809314060c3c090818b1852035c03e8c2c81af01f461d80d71869062e6208c4f1856035c618412182ea0b74025840916c6056c136815d02ae1a2c17a832f0bce00bc04985331406050c056830f188a062c0fa8781024230a20c5c07d18650486090818b00fa30ec61a8c2d1aae30da187c1e7187201f462242f9808e018c322842085e3005c7178e08847706747764227844e0bc400d8a0c844f283c6348227134600c444882f1141a1aac36d86630476067417c423b844e268c018889104761e9c17a82f1141a1aac36d867301b212dc4a58bfb013a05d43958143103604243078a0a844f0bc450686ab0db6198c63480211122089c17cc6e71295089e18b82f1141a1aac372849d04761e9c0ce80d912960f4c4778211044e1a9c40d423b84760bc450682f9033227bc2b28569140a06d440d42f985e2283418789f5029a0bc4506830f014e0be447b430f85e2283400d81210d3628141788a0d018a0274684819d01610be64fa80a305e22c5c50642f185e20be417e847913f20c3c4d180310bfa238424088910f4e27d40518e8b12950c3e50782f90602252a17cc479141e12144ff89f9045a1bcc25284bf0b6e120473d89f485e3283c47b894b060a11e44fc8a0f0b72120424289f513fe10a425f82f104590afe2df82be85ef3a1c775423b804222420e0c2290cc606a2044c49d08a611ac04441ad838206b400b40d393b21f740b38a9c806b00d412c80d3047629ca0c5c18b00420712178cbc10de50bb608f8e9f1c0e0fd209fc52b10a1034e11d813e800b001406940519dfa0142172c05105b70dac10f42d99672014216bc011000a071216ac0a719f10afe2a0813684d3001c0e0805504d10a1e27f87b480c306d477e8887009a018429c80550cf2378400b41fb836a09b45c78055057e0a1c10282850cf207ea15fcd1f03a2075411142b3958e2a5455d8b7d08050a1e2e482be82e30a1c0b841fb8082005c159835f03f607aa106c0a30d0e0832169c0b101b1038e74c8e071a3902d628a80b480c3001400980e300c23b22162c78f13c502562e18541026e130c58785df09f6168c0ec809506761e52161c41314550b063f088bf0146295215fc287057d02ae13680aa8553142c6bf421d823e08741fd42a783b222e2142c285181d0a6e5e988c282e310e43b4406180c20c44033838c8077010401d40dd81ba05c2060c505170d00ee02a80c106da00ea14ac24304aa0812016c02d06ed014e1bb803700a50a46331867304550a2e1c98ec6850709640154281820203ec3954249989201b463240db897e036a119c26d0466092213fc70d065d097603f825b80ee311212cc1b902ea06e4110884700ae12dc74e82590c4e09b45414259908e0926136867a8467189c54141a185ea0b740d0422b83da37ec73e42218a0a2d32109c5671009083608588e6837300ac00d81b883b7067c1398290837306e40dfc505182106f62828b791aaa29620dcc55f0042211c35586db0cc6141446187e703723c9473f8a590b5a2a94238826d05ba29e425f8c9b1a060bf46de41b988f6211a05bc2dd008609b41798243016e1e220dbc2fd0c2506a605182930a2234b2098c2330261066606c8b4c832f03dc45d41698ede0e3a08bc007022d057e7058067061a076428c84f303ce35e4039413b800613da08bc00d1ded03de2b2889881b30d8c02840c98b220fb433c405181b2032407b85cd0c02014456d82fb122e045c2278760822f12d417d8461022e0f4400c8d9b0d6e0c42028c5cd01b203dc00d80210192180456d82fb022e175436d8229122e065c3bd875517ea05a404e834d03d601442cd85970b3a13fc12e877f027614e206cc47d01922b6c17d819702ee23740af81eb043e01442ce8591059a02b406c8ea90575014617d805082bf11cc31a801b0ba21b6c114834d033101460f584ff0cf2014429c40c9835203241b382e4819306f401080f7003606a40af81b7147628cc2ea86e5093a1b8c1e386d919e61b841d486db0ce6198c06441b78b9a18042ea86d919e62b6c1b4804d1a4628ec51a856d144a2c1c50e415f837a006c2ea86e3078e06a4238856102be106c5058f11154903260df80c9036e06e40ed8eeb01121eb20edc95312ae35fa0dfc9ab0f5e288c2038958836f06dc3d58089112503262b080c8837b11f40d4c021003606a20dcc8950e4e1d6a0dbc94f0ac225ba0d8c42d064106a63aa877b029a10f20d1c0690cdd06860ba8334816b166c05a89e083331d5468d841a81ef03dc0cb83750a9a0b1c488820e81ef0dd407b4195820e038424440f7832e03dc0d0854515f503de0cb801b032a066417a84b515b6090c10880490ec20d34163865b08e202f46a6817502860bf408486350b9e1b841bc86db0ce60bb407b4195832e066417a8adb04863534184819483430b1c0cb4199832e2b6c17982430496095431682c7040903ae164804f01d62e520cbc50700362b6c0158d1f042216cc2e886db0ce61dcc09486cc832b0664111854d1b3a37520c7c4630b95060e136823882d31d545a0846c82bf158456141538926228a0a6c0a312862d842e74149876e122207bc95b12fe338c4a540f18be205240bb860081db17fc0d440db8b62273206ac7ff0ad2) (ReplayFast.packedGroup 6 0xb4a08ac0d91bb60454097420980362eb206ac27b01a906b610781ad056107de02b86328137027404d41df804205920e9c15d1cd90746184875e83971b6c33181af852605920d6c2090556083a0c9c28d02c902ee0fb80ba831f2eb473280651b81023e5938b290be100561c78391002a023a0c6c6f50459062e29d822683071b9c4bf417f89621dfa028c64d00a105ae1668284822f004408b41658152231a0b1cda30792166434885e30c1a14e42c781de82bf029c2ea415b8dce07b40abc19d013a193416c4061836a018406c4153829a29220a4cf0912fd0256167809482772b1c18089e882730b345f9412f8d3e0362090cbb10c01044e0858167021f194c038831e81531e7446480a902260d3409040a99192006c35586d919e602a44568b071b6e043c45941139192006c35586db0452230c5ad80f7114602a414d85431122054c1a8889900ca154c0894121815203dc6a2861502a50236032808c822723242d68873015222b407b88a30ece042c32486ad0d6211a423585d11b320482087c473114d02a65ad80a9021e0362054c8730152218413c801b1186232435583050db639dc67c40a9919204bc45988c310e6006c2ea81130ece1e5c372849d0dc60f1c5ad8719080e222413480a902720bf40b286b51ad2229a09cc01b0baa1b6467988c30bba2d6c1168d11114e10d43a2412f918621cc00d81130ece1e5c2558b5b0bba169456988891192058c3d4410f836a1fc207bc10f0fe203dc45d810f011903de07b810f96b6044c23e80c51186043c459801b0e3216c42e786e30ac60f1c3fb8eab025e22b446484bf09ba10441568eae825f16c400d85f919ca10441de8d248243029c430411391862d6c0328796821f11c4453410d85e605d425b80570466051204dc4b705f6015c04d86a681af005400481c48197042c6cc40c9895e0662014c2531d4d009e0138029187e0eac06440c788020862013c0c71962032c01382191929032e0148c3f0802032603c8cb0818f031c014c02702023252013c0d70756044c01380cb174a2e9c200898d0a420d14009840110960fc459f81390231009e0658caf004e32b419c810d019231b4644848f021e18dc01483c507b60f8c62c8075187e18b469584490839009e0908395174a2e9c037807518b230fc01383ef11a606ba090c3b500de31641f7812113f211cc212410d9966035c20584e316a1032e0658c95021a044e0378c58821b04341f58cb1019601f464a410d8196325406b80cb02263252065c0cb18b204341ff83eb025d043665880790219032e08080ca825f13ac210412188aa0e92089c3ff00ea30fc1dd841e821b040461f40d780fa32c2065c06d187d032607d80f9187e01d464a40c780f230fa05fcb33166217c204dc14704223062049c2750baa1c245f480930dc902360da80d880c306d4030821f110e3c0405f81b500c2087c2d2808b0be20fcc04d84ab122e3bec046836f172216440648ded018d032600d802b059a03240f38248811b0bcc136809a80c302340658887011a145427e8f0100c212ac72e4061910e023428a84fd1e0201842f78e5c80c301840458efb0a96031e4438065025e0acc5534061811a13fc0da80c7009a245c065802b059a0182065c4ff1a3e257c30140c7910e3c0404684fd071d02360da81eb0b4a022c046809b1e02221c05fc04d1c0d02b65d088c6813717c41f9824a811b06d40f5869f0a96022c2d28267011a026c0318067015a18840a480cb05d2117a056c08b0b4a02fc11f8cfc813706d40f5835f1e02221c1c6408d9e02221c36a408b8b2e17742f18887036a2e442b881eb01160064152824b040207fc039408b8b32163c0c182391c160c340af81ff046101962d280570116019467f859708622e5a032ce13015a177c045872b05f61c4c046804700ae169404d81ad06be3bbc70b834b00ca1f1a04dc08b0e560bec389808d013618ec12682fb01161c4c023872b011a1a2406380ad0bbe015c2d28113044624fc1438435093602fc2a58148815b022c17d8713008e164c70981b50c760934056811301ae0f2c1ef40d7896e388c086827c815b384c17d808b0e261cac046809b9a6a019c0328e2309d2026a045c16b011603e40da82fb096e015c0a389830d4e18ec5c083cb0cee14e2045c08b00ae0bec72681b50a71022e0bb84b71d6602b40b5808b0d4e18ec1268c088117015c25b82fb0a2e06b4536808a815b0d7c27e8b968137388c70b83650845024e0ce849d0d8d017e71c828311b100fe2cd859d013500be0ba82dd04d600bc01f868b0756343201fc15d057a25ac17c402f82ea00bc205803f008e011402f896b1d3a12b4269402f808607cc1008041005e0b74136826b0816024c0ae8eb716c5024e205817505ea1a2c19785e71cda389c02f81570126050c02e80ad0d12127c763403f805e05d416e82f504da09ac2058b6302ba055c0ad832f0276024c02e8b4f1d8d00be01783b107b100be025840916c6055c0ae826d05ba05d434582f517b60cbc71385df0bca179c017809300ba14cc50180d7028602b43c0803f069204840bf81d1031e064a0bfc04b0686005a090c02103b2074c144852e807f00f4010820b038a05fc0c6848905160e542918079007e072c03a8c96807f192c30d8075007e007c65140d782ea0bd4025840916c6)))) (q (q (ReplayFast.packedGroup 6 0x2a540dc8a8a806b009454a8035122a1f2400d8157045900d601088ac804b00844568479003e299448a82330f91007e2408a42803b00d400e802517e5007600f801d04062f3c080807b16ed00d6082801e8053097c0e9401f803a00a4572801f00f22f62014c077003e01fc57a40258b461694104401f8756007c063801d00ee01d45b9401f818e0074572807b15a900762f585a50b5200a401a82270092007400f825300be14dc02c840d1b6636ac01b8aef011e302474d821d004a082c11e80d6804b00d4014801d006e089c02f801f081a36ac57785eb011e094c0248c091d36087402c8add1b660cdc428852303e203f416e80f515b22b2c2bc8acd004a08dc041818715c100de05581fd17d600d4014801f03fa10346d5805f006e089a02cc01d00b1017e00e806c80b3079c0f28ae8803f007c01a85a50b46202402c81fd04022fca02cc059003a006c57481ff15f9016600f8035005217ac1768058803f007403485890b0a007c29a4059803a00d42d285a30b4e016200fc029006a00742f585a50b46169c0f381dd15fe2bf456c801b003e087402cc373015e2bba00fc01b003a00a401a811f15e216942d18e6f04362bbc570850f0aba2ac200ec035005217ac2c4858500b20bb400e801f03ca302a00fc0350bd600a402c821d1cde047c00f8e170b5209b402483f508020f7c29080130b4e00240668315007a16942d180dd061a017a00ec035044e02141cd8029023e17ac02c821d1cde0fd429080130b16007c70b8237023208f400e85a7001216a4066833705da148c2f685e5027e14c45d980bf16ce021c5e44085806a00a408f85eb00b2087473783f50a42004c2c5801f1c2e08dc08c823d003a169c00485a9019a0cdc176852301be2efc5968b5d0a6202140c38baa803f00d4014811f0bd6016410e8e6f003e0fd206fc0350bd600a402c821d1cde047c60085a50b46301c06f81e9043630141238bbe81bf00d42f5802900b2087473782ed0b12161429a81ff17cd016601a85a50b4e0dcc02c81ff17ce00d41138059075a07fc1cc8bea80b316942d3803506e600f4113884b00b20e740478c0280b301e460a401f806a00a41d282270b46169c00f848909d601641cd8075171901662d38029006a168c24484eb00ea2dfa00fc029006a148400485eb03fe07a41d68315043a016403a801f02f22dda00fc5850b1a168c137860b049a0adc71c817716f5007600f801d173502ae0f38201006a00a42c4858508023a7c5958534811f0e6c1cb8af480db01a457e81fd17e501260148063006a003c1c540358bda00d4396806d00920ba448b404980da00d4024870b177101b601a872d008a07f40ff8afd00da2c7201ac3b1006901a60ff820115d100d601a80690056006c09c40698b4a168c5d64035808617b42f282dd00d22d8c0b7832f0616120c01a406989060b74014837f0bd6162c1c9840b04fa05ec5f7403585ba00a42f585ed0bca162c5b1816f065e13540aa829f006a2e2403a8af8806b16942d18034805302ac1c4802900d21ca45b1406981560e04047802905ba11cc120806917d5023e01480ab03fa08041c08bf307121cb45b182270b4a169c23980410482127c5f58037872e2f9a014c2e50b4a168c01b802903fe182c02f406980f22ba2014c03701563ac40b9826f0b1216140348028806f02ac16c85e505ca099c0ae8381044e0e1c06f8155029e17ac2d285ed0b4e11cc18a82e70206048c5f5808f072e00da091c15d02aa053c2f585a50bda168c04e86b717de2ddc5ab812317d5040e11385eb0b4a17b42d181fd020603f417c8ad115ea2b5457c8acb0247136c09187d51a0a1f3217cc39d00ea2e12173cb8d17e607f403a8afc81bf0b6405582e504ce053c0ff85490402089c2d285a708e6090406f810717d60e1c5748399006f00dc5f3426784ce0c4a16cc2e7015616240ff81e503e2384416c83891b4a0f7a174c1f517e50b9e1728be30b4600ac71c42e5815616340ec8de6849b16142c6825105c902ae05585a30b4a0ec42a840ab8b4a168c12680ab08e6168c2d282e70b46169c12682610b4a16a45f982e914a222f454f89db059a248434187df0b46063a174cbf303fa2bf417485a30b4e093413085a914ba059434c8aa713d2159451c806d059a2c7449880570d061faa126c5a5003615c460e82f9049a0c3c188828317e60b1c0fe8afd00da2c7411b826e86232abc2b68ab6861f1694556855f15710be600d8571183a006c5e485550b4a2abc00d8bf3059a0a0a174cb9d03e22fca172c2b700550b662f689171d61017e02f8be2859f0c0c340879082af20340ab8b1a84571ea40b08301045505fe2ff808b02fd0af600d8021029a02a2159c8b302a61f32158cf270cf9035606a87f084d709ac405400186560002155c021015109ee1018201009d06863ee80a9029a29420cbc19d032d00be01781a0832f065c13d82aa855b006c0cc819d101a0aae3db891c854b067401082888517158c3f342898b9a1bec0b2428782be380a0c1c18311650a1605884888227057c372849d0db6198c2508a97050a22cc446887702261daa142c6e70ded09e617280b5025d09d617e822a84d7158c4ca424b895e022c59e42138426258a11cc7370e0d08ce22c8e7e84631f24116cd551485088e2af8a90843306d4028420f836a) (q (ReplayFast.packedGroup 6 0x67406480af0ce6198c17a817904ea1a2a01ac84f00361aac162803504d502be145874e80db0144036408997ea0aaa03bc21900ed02060ad816480ab14f43de403988fe019200ec6b5142d005e08a80d91e06249413c400b82be1b6435186e10752029c150852904ca116a001c22105560a0c0af86db0ce6198c423855f0006026c4ca4003800614145bc40038abe0aac141815f0db6000c23881c114b1000e2af8a7900060a0c0af86db055619cc33188470a0a157c4ca809b16f1000e141815f0db608a40018227176e0aac331855f14b2002c04e81ed1329002e14180a7055606fc0af800b09520d342af8003044e1b8c1e386e5108e265404480c105e6031c55286b500fa0eca005c2ab0506057c36d86630db2007c19986e7002e14240054017802e11c41e740178506057c36d801f0452000c1138df70875004e2598e6102a1000e2af800308fe06f415540038506211c2e684b705f6015c001872b028e05d40b180c48007211c23f82ab0506057c36d805705f61b9424e82290a0a173404e8b0d033a18ec130800301e202bc2418120800705840bb817500060c7c4e08d511371003613e801e801716c40d8400381fa057c36d866301c2173400182cd054e07641388e21064a04040ec8021040a06740c94003804a002c07e802108e2057c37183c70db6198c0b08003003e00340ce81830d96044a006c00b01fa00946858e19001a0384166817d08ee040411384d1002607a4211816c8027172415c85991ab6394c2e685510039000e012800b1a16003470c817d000600e407e80a700260664255878a8027039407082cd0c6202ec0ee81e308ee190c6248d47083e18e2006c00b004a342c70c8ed701f9002e07e816b0072002c0d9826d0332015423a400b81fa0b24001847101c21724012800b00260fb476481d108ee089c1bb810101f205c4347862b0332078c2f9816c801703f4001801702de3b8c1c1806a80070034001800b001e11dc573403981fa0084238802500720034001800b047207140cc80d70102007c08284bd022100e623880fd02be1b6c250802502c200e406b84b911fe007c0828103022212f44598a490f9a028c098411191d622fa082c15f0db608a42b38105097a1d443fc812b105504162b3815f0db608a433188b3149206a43a340d782c2009407e847101ad040e30c874881af029c36e88b302a63774159403988e203f407085c9033200e416682d701ae0bc40208477044e03f416685cd0be60622012c02501fb11dc018402581fa1cbc0bb88b312fe11c4524802502be1b6c11486730cc6029c0ba8161020a159c2b2811102062d0404d8a1b134e08ac51441118cc614440c1410582ee03f40b0817501e903f60af86e3078e05842708477018710541134025814e05d40bb847102c217bc026813d026a03f42b381030186204410980251055040e41e81491025030e0af86e3078e1b6c11480a7018503f60af86e5093a03f40af86e3078e1b6c11480a701ea030e27086dd082212e4374801f097a2d046b080c281fb26e433a831c81eb273c0a48aa081e3178429c860d028901a60bf8069169903b62cc81911775037e0518694815712bc05540dd999e332c2478c8c807f00fc33c40d58ace2942065c7f7014620a204dc6e703da067404d401d803a06b2063c01d01d9031600e80f0817f007449a40b5803a38b2057c01d19fd02ae00e8ad281530074304408f803a17c2043c01d0b41021628d862b09a101de0da806c80cb00c403b8065018a11c42e6802100da067404e84510e42072c2e74077806201b40ce8021036a0352032c031011a2b6c018806d033a0084032828880db00c406c806d00ee04bc16d8ebf016901de01880d900da12dc032801b004217342ea86db1bbe01dc6b6816480ef19cc01582f50b9a0594144884f04d605d40a1829102120c1432b8dbf045e1ff2036c03105a600c400d864d00da0a1c37083a9023a375c52c8a5709ea149a036c0310c9a006c0108dd70b9e1b841d485cd02ca05343f387e3149e1fb202fc4ab003d00c6018802a80b3007420b40319b3e00c4036805904b2140a02cc25900b22a7402f808500ee007a042c05f04b23c946a286d905d6262203bcd450dc60f1c365807d099101b6086825909f2006c02c8425044e096435586e3078e2a745158d8f08260ebc238837302820b74666405980b2006c02f8069096205e42ff826d06620bf410b86ed0972107c2764069803a05e42ff82f303ee33fc02b87150c1a2c846e9853880bf096455b405980b20964018801b00be248c13985b30cbe11f4160405f803a006c179805904b200c402f80ed003e01a43558b1b0db6198c33980cb08fa0ac2034c01d00b2017c179806901da007c2578ad316a6096400d88d7021604445b4820316b101a612c82ac80bf006c12c87750fb609cc35586db0db233cc00e86730b5a0bcc0768785003e25d478683050252156c24640598062096445d40498b8604da00fc2231516007c024883100ca11b2024c2251b85009635586e5093a1bbc3d4401f803e009454a403786aa089a012c7c9004a0af452140358dca12743778e34804b11f4542803509b205ec012801f152a029c54b85ad1b0e01f46814035803e2a5401080a908e2007c1188a94803f00844568479003e29944bb8e8b01461f22012c025006a) (ReplayFast.packedGroup 6 0x4c0ef801d0016010c018801b006a042c00180de8037015c00d804d01160074005805f0cd200d404480430062000c30080df011a02f200ec01b0072022c055803b0042059400580430062019402b802b00ee00d41348e69041a198402f808919e6027403680611b02231425c82fd001a024c00e409d811213ec1c380b480ef221c01c800b004201dc2b88061036a347c1368ce705ba081407d8c7680af00d40058057006200840b280771d150256168809d189235d42f382d108f21204242811f062a335c0588cd10c7e0cec7038063012902766ba85e705a211e4240872d013a02bc622811f015a310c19d80951c0d02be3968d750bce0b4423c8481014e02bc666833b071e047c04ac0c107f200cc04a849e818315dc5d78372813b121418a40698182334a02cc0ad1d3e31ca00cc485003100be01b8322803311f400c802100ed006604e863300d217fc2588179005e13b417a814300b204242c7811b07aa00640aa869306120c1c0768d97039d00be2ff802e818333542478c8e817b042400f40b98742089a05bc39f044d02c61cc8226815f0e7411340ad872e089a053c39b044d007e14f801e814b0a6400f40a1852e007a04fc133003d026e1e5801e81270f3400f408d898e007a044c435003d00a62078028810b10042ed405380a60dca040c3030d020b3c18e4003800604ea03bc003015901b60018aba80cb000c3a0406180063bc202bc00314f5010e00187ea8077000c553403980062b1a01ac003133500c60018a5c8057000c56040258006006c00b8bad036a02c200ece2f1ad1006e0018dc0802f000c732401380062eb2005c18f0007006c01880650006004c00d82d30015004e005801b06d637540af86db0cc600842e6819d0376004c04e81ae8007000c56d400b9b3e000e0018199036a2d32001c025003611f400b803908e200740da81a7059a06cc0ce815f0db6198c0108003030600ec1ae80351c5e042431282a700161d8c37387848017000c05c802102be1b6c33181830dca1274250804300561b9c146896d130a15fc2c08277001500ae0158003002e00844418685021d010e015802100060a4c5c588828077006c01c815f0db6198c250801700560084001809d1d5e0a4c32188830ec621c439d801e806b00740d981a700360094676803906ba02843184025803611f401c82cd003a06d40ce815f0db6198c00b802b0042000c02380450dfe1c5c1498ee5024d007600d84b308fe11c4176801b003a00e40af86db0cc6029c01580210006076439c802504e200d4717835d059a027407480fb040a0a3c15a8261036e220a01ac03b0035009600d803b003600e423f84b3004a07642e3802b059a11f46b988b907da23d40ac80e901e61404705835d040a17d40cd82350349009601a802b0385005e02b8563002e010c00d803100ca057c36d86730cc600ac0108003004a0184441809b1029018600b80251b3e00c4021801b00ca029c010809301ed009600b802480af005c0018aae80a30c4455640178036010c00b81bb03560dac05e801280872d340468ada806311fc00d402b8062057c36d86630056006c01085cd04d602046cf403588fa006a015c02b006300e400d402b85e609b40af82c70db619cc018819d0556090c14a821104aa03ac17e8525005500c60af86db0cc6006c010802b0dce03da015c01d004b000c4c4401d841e006e01a85cd003606d4030807701b23ae4166801d03f611cc300401d806a006c44381b501b2086403085e705d9006e02880350556000c00d82fb0056057c36d86630ce600c4044809d003a015c395809b02c205d401280f50cda25b200ec0510056057c36d8229000601b423b801d1a3629c200ec085005600c403680510112027400e82cd0086041c0018d4f019e110423b80a7013e0f9c06d8a16813f00c40368d4f08ee00c4015815f0dc60f1c00183af09b902160018ab6803b00ac03684770062057c37183c702c200740af86e3078e000c2b083e709c22a6a00ec003145e0074510406d8062006c2e6806d004a1222036c051005600c4113806d011202740af86e106f21b6416680a7000617340ca803d013e0d4404285ad145d027e1138003013e2a72042c00306a202144aa409f80060b0c1d140858556029404f8035044a000c1a7844106420614000406d82be1b6c11486630556000c14686e70b02110c1a889548063006c015815f0db6198c01a82ab02ee00c4149809d063100c600d802b059a05dc01a8069014e0674018806d00ae1c5431d872b0492261c0f480e680db0b34241817706e601b464f8075188501b6241822700060502018c01b006a0a045a6402b805600c400d80350042000c0868197016d006e00d802100060682028c0350b9a01b402881b500c201dc06c8eb9059a021412581fb0911021652f803500a201dc4438085023a0b52042c9b906022592036c0350006086452840518006294201ac01b00da057c36d8035033a198c15586e704d500d642785ad1b3e057c37083a90c9a02140f584ef0b3a00d43c38de7038e14a201acd9f01b2014401a85cd050902166cf805101b200d42e682851b3e03640288ddf069a2c8c00f836f0c9a0212036cd9f054a01b201ac84f0036367c155803500da06744b9826a806b09ac01a82c7109e006c35586db0cc6377c15586e71cd2))) (q (q (ReplayFast.packedGroup 6 0x274a00fc5d7000500667668a7c801300243de401585c6000a009c01f0142102426a40018006121c00a80030026000423c848103e607d46228cd7014e3334703833b002e360a00accbf00320972009c00103c207740334001800611e42408013038e000410585470a9604fc703802b19b100060018007004a080466b80f3190203ec6398083194a008c020801519a6004c0c084810062148c5d781cd093e330c666860b0a1e0ce411280008063000c012820108f212044288e991c0e336410a802b80223332009c0270026079c012ccbf0033040403d8ca0802b000c23c811e8027004c0f480668027000c62284790902025466b80a7002a33342df8baf06e6127c6f680330bce0872008c051006e0472004c003090a297c00389b91492059c00482f712c9002600e8a3e800f000c16f8003090e000c01c801b00122924003816108f2004c4838a3f14be1c8c18289648013000c008800308f22e0c015800702c200240128429003212fc26f86bb0452346c5de80370fb9006600980390062009400c8a9d12322a8c2228ea30d2d00ae001802b08f2004c018802512662af455b8a7d04e616f401b84f10c8d00ae001801188f200c4703803a800f000c23c8007069a004401b80090026009401d87dd123e08cc53840118006006c003834d0bfa1c6c414856700762942003c0030036001c2fe871b1bbd001e001803d08f20024003801113fa16ac02687c300561fb2026c003007a001c00889fd0b5611e4009802508de09cc499802b121900460018013004a14dc2a58011014611bc361857f04e6144c48f4011800611e400d8031001201343f14007800600f42fe871b08f2006c01880090042001c008854b0e96013602a86970d461f0c21485bb0546115a008c19d000611e4009803100220132003c19d0022015c027800680af000c01280a31272160473a86a108a639fc34b85fd0e36004c018854b00ca247a003c013006200240838007049d013e00180f308f2004c018804d802a082a01ec0030bfa1c6c23c8013003600e40188009004a006452487d3009e152c54985ab007a0044026844b0d2e1a8c02b8107019e0164237819d049e174c02e4059802600e4012858104e6116c485405780ee000a026c0310012008400d80ad016205a4613403d800617f438d804f0a9600640098031001200f40268007049e067402b834d0075015e00480390fa6006c5248013004a11bc1398918809f00e4059404d800611e4018806b18f6309470380a718f100f60018479000600e42fe871b007a152c059403d800600f42fe871b00ae1a741bc804d009e0d3405c40578072006c5248019089611141a68037085229a4027c0031a7e27f2026c01300720024012801b14921f4c48c8a9d14d6076c41d4011800617f438d84790012015c208805900d227f42c8804d009e07cc15780110e9901360018479002600c402640698006006400485fd0e361d940098039040209ec0368075097e07e45ee807118c5016600180fb08f200c4635805918ea080403d8c6e80b301647038c7080af000c23c80311d3e000c00485fd0e361d940448ca08027000c00485fd0a9e01ac009807f00d2328402b8765011301bc6304069800617f42a7806b00262fb423c85c3006200240b78735071e1b5405f83451b9e01a404f407f8006004c2fe854f00d61c6c136810100cf096c65f4013800601fc00c8acf0bfa006c004806d00ea12fc033834d0026058426f87230d760bf411486551a36209a009c0030112002403f85fd0a9e022c567801b00ce0014009871b168e049c3a6408b80062b3c2fe81010e36367a033c00300fe00642fe854f00ea002403684bf0042006c5aa8479159e170c0188735071e1b541c88bf1199e0d1405480670162373c6238c91013e0404085871b0e9901fe00180890bfa153c03582cb18e6022c63880b11846080403f8c6e8117000c2fe854f08f200c470340898006121c03bc47900620024010801b02d101d600480250036297c05187ec80db000c00d8479004a1f0c0518a3e8033006400480250036292405187d280d700e418a40078042006c0034011804a008400d80a301aa032a003c00700220332032c19f108a3a8c3ff400982ea0022030c5b50b6e29d202fc54b0005002600182f50bfa0cd40048043065e36bc0fa82cb13fa1704026c2170721002600182f50bfa0cd41368003009a17f417a832f066a09440048d2b01f603fc4178201008e01ac165821680bb000c28e89fc8013000c021801b1b5e00242a58acf049e174c08b40098086013401c84250012006c1b9805d00be01d464f405f8162015a02ecc3900de308202bcc4500ea3282004c00300ba00246d78479071d01360018487000601346d7847900ce0e42026c0030bfa013417a827e809b000c2fe82f5066a12dc165820100e61baa021c487000500c66d78002804b000c6d780210036228c018834d004a008445d803b80062a4c2a58d3e8063008401c8031116500e62428002806300c401ac021119100c600e802100620aa4453403180420a6a012c003090e000c01082e1090a22cc00d88a3006e0074453842908861a741bc8025018602da015c4bf18a9009600180210a6e062c50488c0803b11e4001401b8902000a00bc0030b7e15043ac84c2802718940a581068017151c001c025002e) (ReplayFast.packedGroup 5 0x3ec0078c6b00da00dc7508c70801f19340f0801d002d00360008005003a00340ec8016801b040407d801b001a011c00780450096049401683dd07ee1bf2006c001000f001402a81d9001601041f6879880030074042800700f20002003c0430e7e15c40028043001a004407980070175004600280430006312c02f8010801b001402182a1001a00640398003187a007c0f48027030207243288d13004a03bc61c807d00de0004610842516be0fc4019823f011d009600282a118520ad44cb825100ae30ba00cc005008603cc0f382b5000f001c1c8400d800a010c15080251896336c65380f301f6320c63b80d10c5e1844392802703de01242f3838f068a003403a8018804b009401580118036010c7038011188500ae01580f3000a015412a82bb04ae0ad2015c02b01e600140218659009207bc15a800705de108c06180008057367c012c00500aa010c02f806900063a5410380f3008203ec0ea82af0572016402b803e8047179c26640058086001402f803900461154015806b09f6347414e85e7023e01442ef80250c7e018c1c2879500ee029403a81b5069a006c42785b70d7a31541e08a4900ba0632015c0050046017c0154025800a017c3268025004600ae22a80e2804b0014326805f1b12024410f4023805600740128005004619340ce888700422434453882d04c6147a012c023000a221c42740238046007453a4023806a0074002805f0042243445380230ada29e2011c27306062c0469b823b00b5001600e8b83007200c40268005003a01840218021004622cc551891904e600bc54e4023804612fc62a8e7b006e0f0448f86f51b29008e01184bf00a600f2011c04f0076008c0124053806e3152026c01b0d5d00c60188035803a29f2018c01b1266297c01a8273008600c40178ab68063001455e402b803a0132011c429004213c401b8d1b006235f434b400580862d3400d802300ce10446cf8051001600ac2f485e7160a388c1a6873d000a0cf41de8e8f0f4a014c0eb8623092a042404d8bcb0d5d019e01c83150001008e011801d00ce01ec3ee891f14e21c7c55b407b96f200747928c110abe1c7c53c40238072010c00d8919003a29245548023153a29ac01b86c90101003608f8735001901de04c8097010d01d625d84c11551000e04a8002809301240014007800e068a038c0070ed901b600380d280d70afc001406987ca000a033c007170d0196773800280bb001c17f40599bd2000a02bc007183501562e1800280a316fc001404f800e2742026c007138100f600389d88077001c4e74033800e09ba018c007111100ae09b8002804b001c4744023800e)) (q (ReplayFast.packedGroup 2 0x1c07980fb0202001403281d900160a9c0118e8300e204b2003c04300120004211840500c6001a004c001001e008400d8009002200346b587dc801b006c0048037000203cc00e801b001a003c002805500ca0764005804119f60a9c2f38e711d0636d401482450686127c06e80128023000400d80090202) (ReplayFast.packedGroup 0 0x150072001400080070086002c00140078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23737 : (runProg 6 (evenMask 217) (s23737,get4 s23737 0) p23737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s23737 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5222 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u84 Z1015 84),(R Z5692 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6606,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z387,Z5345,Z387,Z387⟩,⟨(R u121 Z1270 121),Z5817,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7252 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3615⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5461 u56 56) u120 120),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1557,Z6028,Z1557,Z1557⟩,(R u121 Z2547 121),Z4204⟩,⟨⟨(R u1 Z814 1),(R Z5570 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1799 99),Z6320,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u57 Z2947 57),(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5732,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z6721 u28 28),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,Z3412⟩,⟨⟨Z458,Z5375,Z458,Z458⟩,⟨Z1341,(R Z5842 u127 127),Z1341,Z1341⟩,⟨Z2345,(R Z7448 u28 28),Z2345,Z2345⟩,Z3715⟩,⟨⟨Z652,Z5497,Z652,Z652⟩,⟨Z1637,Z6108,Z1637,Z1637⟩,(R Z2612 u118 118),(R Z4356 u117 117)⟩,⟨⟨(R Z885 u20 20),Z5591,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6404,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u121 Z2964 121),Z4989⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5301,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1119,Z5761,Z1119,Z1119⟩,⟨Z2145,Z6813,Z2145,Z2145⟩,Z3488⟩,⟨⟨(R u76 Z481 76),(R (R Z5409 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1421,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1421,Z1421⟩,⟨Z2413,(R Z7694 u28 28),Z2413,Z2413⟩,Z3763⟩,⟨⟨Z700,(R Z5516 u93 93),Z700,Z700⟩,⟨(R u65 Z1695 65),Z6200,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2694,(R (R Z4724 u56 56) u120 120)⟩,⟨⟨Z909,(R (R Z5622 u56 56) u120 120),Z909,Z909⟩,⟨Z1879,Z6464,Z1879,Z1879⟩,(R u121 Z3047 121),(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5324 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5788 u127 127),Z1182,Z1182⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z6996 u28 28),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3563⟩,⟨⟨(R u76 Z529 76),(R (R Z5430 u93 93) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u76 Z1439 76),Z5982,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7817,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3862⟩,⟨⟨Z758,(R Z5544 u93 93),Z758,Z758⟩,⟨Z1746,Z6272,Z1746,Z1746⟩,(R u62 (R u54 Z2780 54) 62),Z4945⟩,⟨⟨(R u84 Z999 84),(R Z5646 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u54 Z1930 54),Z6532,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u126 Z3198 126),(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5231 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1019 84),(R (R Z5699 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2018 71),Z6628,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322⟩,⟨⟨(R u1 Z405 1),(R (R Z5349 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1282 u93 93),(R Z5822 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2289 108),(R Z7322 u28 28),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3620⟩,⟨⟨Z599,(R Z5472 u127 127),Z599,Z599⟩,⟨Z1584,Z6044,Z1584,Z1584⟩,(R u54 Z2567 54),(R Z4240 u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1808 99),Z6338,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u121 Z2951 121),(R (R (R Z4976 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5274 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z5737 u127 127),Z1079,Z1079⟩,⟨(R u57 Z2086 57),(R Z6754 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424⟩,⟨⟨(R Z462 u12 12),Z5391,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1364 u28 28),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),Z7531,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3733⟩,⟨⟨Z663,(R Z5502 u127 127),Z663,Z663⟩,⟨Z1652,(R Z6132 u28 28),Z1652,Z1652⟩,(R Z2637 u35 35),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u84 Z892 84),Z5603,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 Z1848 99),Z6416,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5308 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5771 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6846 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3495⟩,⟨⟨Z485,(R (R (R Z5416 u56 56) u120 120) u127 127),Z485,Z485⟩,⟨(R u76 Z1426 76),Z5956,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,(R Z7740 u28 28),Z2429,Z2429⟩,Z3821⟩,⟨⟨Z704,(R (R Z5520 u93 93) u127 127),Z704,Z704⟩,⟨(R u65 Z1703 65),Z6228,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u84 Z2702 84),Z4931⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R Z5629 u56 56) u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6486,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,(R u121 Z3060 121),(R (R Z5033 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5329 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,Z5796,Z1210,Z1210⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z7058 u28 28),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3570⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5436,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5990 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u108 Z2497 108),Z3868⟩,⟨⟨(R u8 Z778 8),(R (R Z5550 u93 93) u127 127),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1754,Z6288,Z1754,Z1754⟩,(R u62 (R u54 Z2792 54) 62),Z4950⟩,⟨⟨(R u84 Z1003 84),(R (R Z5650 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1937,(R Z6548 u28 28),Z1937,Z1937⟩,(R u126 Z3203 126),(R (R Z5053 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5237,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5714 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2030,Z6672,Z2030,Z2030⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R (R Z5360 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7359 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3666⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5481,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6060,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u54 Z2579 54),Z4276⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6348,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u121 Z2955 121),Z4980⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5289 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5744 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3430⟩,⟨⟨(R u76 Z470 76),Z5397,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1376,(R Z5858 u117 117),Z1376,Z1376⟩,⟨(R u126 Z2390 126),(R Z7592 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3741⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5506 u56 56) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1656,Z6162,Z1656,Z1656⟩,(R u99 Z2658 99),(R Z4540 u117 117)⟩,⟨⟨(R u84 Z901 84),Z5609,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u99 Z1852 99) 108),Z6440,(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,(R u57 Z3021 57),(R (R Z5009 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,(R Z5312 u127 127),Z290,Z290⟩,⟨(R u71 Z1163 71),(R (R Z5776 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,Z6855,Z2180,Z2180⟩,Z3503⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5421 u93 93),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u76 Z1430 76),Z5966,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2450 u127 127),(R Z7746 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3835⟩,⟨⟨(R u71 Z740 71),(R Z5534 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,Z6244,Z1723,Z1723⟩,(R Z2713 u120 120),(R Z4936 u127 127)⟩,⟨⟨(R u84 Z945 84),Z5633,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,(R Z6496 u28 28),Z1919,Z1919⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5334 u93 93),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1235,(R (R Z5804 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7129 u28 28),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3589⟩,⟨⟨(R u76 Z580 76),(R (R Z5440 u56 56) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1539 126),Z6006,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u57 Z2509 57),Z3882⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1758,Z6304,Z1758,Z1758⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4956⟩,⟨⟨(R u84 Z1007 84),Z5661,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1965,(R Z6560 u28 28),Z1965,Z1965⟩,(R u126 (R Z3210 u118 118) 126),Z5197⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5244 u56 56) u120 120),Z35,Z35⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5722 u56 56) u120 120),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2058,Z6704,Z2058,Z2058⟩,Z3341⟩,⟨⟨(R u65 Z431 65),(R (R Z5370 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R Z5837 u127 127),Z1337,Z1337⟩,⟨Z2332,(R Z7424 u28 28),Z2332,Z2332⟩,Z3708⟩,⟨⟨(R Z646 u93 93),(R (R Z5491 u56 56) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,Z6084,Z1614,Z1614⟩,(R Z2607 u118 118),(R (R Z4304 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z6368,Z1831,Z1831⟩,(R u121 Z2960 121),Z4985⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5294 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5750 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z6783 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3452⟩,⟨⟨(R u76 Z477 76),(R Z5404 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1390,Z1390⟩,⟨Z2401,Z7652,Z2401,Z2401⟩,Z3758⟩,⟨⟨Z686,(R Z5512 u93 93),Z686,Z686⟩,⟨(R u1 Z1666 1),Z6176,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2668,(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u84 Z905 84),(R (R Z5614 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1859 108),(R Z6454 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3031 57),Z5014⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5318,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u71 Z1171 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),(R Z6961 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3521⟩,⟨⟨(R u76 Z522 76),(R Z5426 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1435 84),Z5974,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,(R Z7762 u28 28),Z2454,Z2454⟩,Z3858⟩,⟨⟨(R u71 Z748 71),(R (R Z5538 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1739,(R Z6256 u28 28),Z1739,Z1739⟩,(R u54 Z2729 54),Z4940⟩,⟨⟨(R u84 Z952 84),(R (R Z5640 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),Z6514,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u108 Z3117 108),Z5042⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5341,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R u57 Z1248 57),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7147,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3596⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5453 u127 127),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u126 Z1545 126),Z6018,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2522 57),Z4056⟩,⟨⟨Z800,(R Z5564 u93 93),Z800,Z800⟩,⟨Z1763,(R Z6312 u28 28),Z1763,Z1763⟩,(R (R Z2877 u117 117) u127 127),(R Z4965 u127 127)⟩,⟨⟨(R u84 Z1011 84),(R (R Z5677 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1974 u118 118),Z6584,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3234 u61 61) u64 64),(R Z5207 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5224 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z5693,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2012 71),Z6610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3318⟩,⟨⟨(R u1 Z389 1),Z5346,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5819 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z7256 u28 28),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3616⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5463 u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1560,Z6032,Z1560,Z1560⟩,(R u121 Z2548 121),Z4212⟩,⟨⟨(R u1 Z817 1),(R (R Z5571 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1802 99),Z6328,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5267 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5734 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z6738 u28 28),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3413⟩,⟨⟨Z459,(R (R Z5379 u56 56) u120 120),Z459,Z459⟩,⟨Z1355,(R (R Z5844 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2346,Z7463,Z2346,Z2346⟩,Z3716⟩,⟨⟨Z653,(R Z5498 u127 127),Z653,Z653⟩,⟨Z1638,Z6112,Z1638,Z1638⟩,Z2613,(R Z4380 u93 93)⟩,⟨⟨(R Z887 u20 20),(R (R Z5595 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1844 u44 44),Z6408,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5302 u127 127),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z1124 u118 118),(R (R Z5765 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6840 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R u76 Z482 76),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1422 84),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7736 u28 28),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3782⟩,⟨⟨Z701,(R (R Z5517 u93 93) u117 117),Z701,Z701⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6212,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2695,Z4926⟩,⟨⟨Z910,Z5625,Z910,Z910⟩,⟨Z1888,Z6472,Z1888,Z1888⟩,(R u121 Z3048 121),(R (R Z5026 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5325,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u8 Z1196 8),Z5790,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨(R u108 Z2221 108),(R Z6998 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3564⟩,⟨⟨Z535,Z5432,Z535,Z535⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5984,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u108 Z2485 108),Z3863⟩,⟨⟨(R u8 Z772 8),(R Z5545 u93 93),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨Z1749,Z6276,Z1749,Z1749⟩,(R u62 (R u54 Z2781 54) 62),Z4946⟩,⟨⟨(R u84 Z1000 84),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1931,(R Z6534 u28 28),Z1931,Z1931⟩,(R u126 Z3199 126),(R (R Z5048 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1020 84),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6656,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3323⟩,⟨⟨(R u65 Z415 65),Z5350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R Z5825 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2295,(R Z7333 u28 28),Z2295,Z2295⟩,Z3656⟩,⟨⟨Z609,Z5474,Z609,Z609⟩,⟨Z1585,Z6048,Z1585,Z1585⟩,(R u54 Z2572 54),(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z5575 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6340,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u121 Z2952 121),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5276 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u54 Z1080 54),(R (R Z5740 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2089 57),Z6759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨(R Z464 u12 12),Z5392,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1369,(R Z5852 u127 127),Z1369,Z1369⟩,⟨(R u126 Z2382 126),Z7538,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3735⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1653,Z6136,Z1653,Z1653⟩,(R u99 Z2645 99),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u84 Z894 84),(R Z5604 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6418,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,Z3018,Z5003⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5309 u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),Z5772,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6847 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3498⟩,⟨⟨Z486,(R Z5417 u127 127),Z486,Z486⟩,⟨Z1427,Z5958,Z1427,Z1427⟩,⟨Z2438,(R Z7742 u28 28),Z2438,Z2438⟩,Z3823⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z6232,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u84 Z2707 84),Z4932⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5630,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1899,Z6488,Z1899,Z1899⟩,(R Z3069 u127 127),(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R Z5330 u93 93),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u84 Z1213 84),(R (R Z5799 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z2233 99),(R Z7072 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3572⟩,⟨⟨(R u76 Z577 76),Z5437,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5992 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u108 Z2498 108),Z3875⟩,⟨⟨(R u76 Z785 76),(R Z5551 u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1755,Z6292,Z1755,Z1755⟩,Z2825,(R Z4951 u127 127)⟩,⟨⟨(R u84 Z1004 84),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,(R Z6550 u28 28),Z1954,Z1954⟩,(R u126 Z3205 126),(R (R Z5054 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5240,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5715,Z1032,Z1032⟩,⟨Z2041,Z6680,Z2041,Z2041⟩,Z3333⟩,⟨⟨(R u65 Z427 65),Z5364,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5834 u117 117) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7401 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3668⟩,⟨⟨Z629,Z5483,Z629,Z629⟩,⟨(R Z1604 u127 127),(R Z6064 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2584 u58 58),Z4284⟩,⟨⟨(R u65 Z851 65),(R (R Z5580 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6356,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u121 Z2956 121),Z4981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5290,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 Z1095 54),(R Z5746 u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2119 121),Z6779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨Z472,(R (R Z5400 u56 56) u120 120),Z472,Z472⟩,⟨Z1379,(R (R Z5859 u117 117) u127 127),Z1379,Z1379⟩,⟨(R u126 Z2391 126),(R Z7594 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3753⟩,⟨⟨Z680,(R (R (R Z5507 u56 56) u120 120) u127 127),Z680,Z680⟩,⟨Z1657,Z6164,Z1657,Z1657⟩,(R u99 Z2659 99),(R (R Z4544 u56 56) u120 120)⟩,⟨⟨(R u84 Z902 84),Z5610,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z6442,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u57 Z3022 57),Z5010⟩⟩,⟨⟨⟨Z291,(R Z5313 u93 93),Z291,Z291⟩,⟨(R u71 Z1165 71),Z5777,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z6891 u28 28),Z2187,Z2187⟩,Z3505⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5423 u93 93),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u84 Z1431 84),Z5968,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2451 u127 127),(R Z7754 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3837⟩,⟨⟨(R u71 Z742 71),(R Z5535 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,Z6248,Z1724,Z1724⟩,(R u54 Z2722 54),Z4937⟩,⟨⟨(R u84 Z947 84),(R (R Z5635 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u117 117),Z6500,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u57 Z1239 57),(R Z5806 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7132 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3591⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5441,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u126 Z1541 126),Z6008,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2512 57),Z3883⟩,⟨⟨Z794,(R Z5559 u93 93),Z794,Z794⟩,⟨Z1759,Z6306,Z1759,Z1759⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4959⟩,⟨⟨(R u84 Z1008 84),Z5665,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1968,(R Z6562 u28 28),Z1968,Z1968⟩,Z3231,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5255 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),Z5725,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2067,Z6708,Z2067,Z2067⟩,Z3351⟩,⟨⟨Z436,Z5371,Z436,Z436⟩,⟨Z1338,(R Z5839 u117 117),Z1338,Z1338⟩,⟨Z2339,(R Z7434 u28 28),Z2339,Z2339⟩,Z3710⟩,⟨⟨(R Z649 u93 93),Z5492,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6092,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2608 u118 118),(R Z4316 u93 93)⟩,⟨⟨Z859,(R (R (R Z5584 u56 56) u93 93) u120 120),Z859,Z859⟩,⟨Z1834,Z6370,Z1834,Z1834⟩,(R u121 Z2961 121),Z4986⟩⟩,⟨⟨⟨Z87,(R (R Z5295 u56 56) u120 120),Z87,Z87⟩,⟨Z1110,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z6784,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3454⟩,⟨⟨(R u76 Z478 76),(R (R Z5405 u56 56) u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1391,(R (R Z5866 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2402,Z7655,Z2402,Z2402⟩,Z3759⟩,⟨⟨Z687,(R Z5513 u93 93),Z687,Z687⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6188,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2669,(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R u84 Z906 84),Z5615,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1862 108),(R Z6456 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z3032 57),Z5016⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5319,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u71 Z1172 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2213 u35 35) u44 44),Z6987,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3522⟩,⟨⟨(R u76 Z523 76),(R (R Z5427 u93 93) u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1436 76),Z5976,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2463,(R Z7767 u28 28),Z2463,Z2463⟩,Z3859⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,Z6260,Z1741,Z1741⟩,Z2732,Z4941⟩,⟨⟨(R Z969 u67 67),Z5641,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1924,Z6516,Z1924,Z1924⟩,Z3119,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),Z5342,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u57 Z1253 57),(R (R Z5814 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2279 108),Z7165,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3609⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5456,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u126 Z1546 126),Z6020,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2535 121),Z4060⟩,⟨⟨(R u76 Z803 76),(R (R Z5565 u93 93) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1764,Z6314,Z1764,Z1764⟩,(R u57 Z2940 57),(R Z4966 u93 93)⟩,⟨⟨(R u84 Z1012 84),(R (R Z5684 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1975 u118 118),Z6592,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3302 126),Z5215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5225 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R Z5695 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2013 71),Z6622,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3319⟩,⟨⟨(R u1 Z392 1),Z5347,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5820 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7297 u28 28),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3618⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5466,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1566,Z6036,Z1566,Z1566⟩,Z2560,Z4224⟩,⟨⟨(R u1 Z821 1),(R Z5572 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1803 99),Z6330,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u121 Z2949 121),(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5271,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5735 u56 56) u120 120),Z1076,Z1076⟩,⟨(R (R Z2082 u72 72) u120 120),Z6743,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3417⟩,⟨⟨Z460,(R Z5381 u127 127),Z460,Z460⟩,⟨Z1358,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1358,Z1358⟩,⟨Z2347,(R Z7526 u28 28),Z2347,Z2347⟩,Z3719⟩,⟨⟨Z654,(R Z5499 u117 117),Z654,Z654⟩,⟨Z1640,Z6128,Z1640,Z1640⟩,Z2620,(R Z4392 u93 93)⟩,⟨⟨(R Z890 u20 20),Z5598,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u99 Z1845 99),(R Z6410 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u126 (R u121 Z2996 121) 126),Z4995⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5304 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),Z5766,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6843 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3491⟩,⟨⟨Z483,(R (R Z5414 u117 117) u127 127),Z483,Z483⟩,⟨(R u76 Z1423 76),(R (R Z5871 u117 117) u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z7738 u28 28),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,Z3783⟩,⟨⟨Z702,(R (R (R Z5518 u56 56) u93 93) u120 120),Z702,Z702⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6216,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u84 Z2696 84),Z4929⟩,⟨⟨Z915,Z5626,Z915,Z915⟩,⟨(R (R Z1893 u5 5) u39 39),Z6476,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z3058 121),Z5029⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5326 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R Z5793 u56 56) u120 120),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R u108 Z2222 108),(R Z6999 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3566⟩,⟨⟨(R Z545 u67 67),Z5433,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1458,Z5986,Z1458,Z1458⟩,Z2489,Z3864⟩,⟨⟨(R u8 Z773 8),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u8 Z773 8),(R u8 Z773 8)⟩,⟨Z1750,Z6284,Z1750,Z1750⟩,(R u62 (R u54 Z2789 54) 62),Z4947⟩,⟨⟨(R u84 Z1001 84),(R Z5648 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u54 Z1934 54),(R Z6536 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u126 Z3200 126),(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5234 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1021 84),(R (R Z5705 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6664,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3324⟩,⟨⟨(R u65 Z418 65),(R Z5351 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5827 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2308,(R Z7354 u28 28),Z2308,Z2308⟩,Z3658⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5478 u56 56) u120 120),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6052,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u54 Z2573 54),(R Z4252 u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5576 u93 93) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6342,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2953 121),(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5282 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z5741,Z1082,Z1082⟩,⟨(R u57 Z2095 57),Z6764,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3427⟩,⟨⟨(R u76 Z467 76),(R (R Z5394 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1372,(R (R Z5854 u56 56) u120 120),Z1372,Z1372⟩,⟨(R u126 Z2384 126),(R Z7589 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3737⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5504 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1654,Z6138,Z1654,Z1654⟩,(R u99 Z2649 99),(R (R Z4504 u56 56) u120 120)⟩,⟨⟨Z897,(R (R Z5605 u56 56) u120 120),Z897,Z897⟩,⟨(R u99 Z1850 99),Z6428,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u57 Z3019 57),Z5005⟩⟩,⟨⟨⟨Z247,(R (R Z5310 u56 56) u120 120),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z5773 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2166 108),Z6848,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3500⟩,⟨⟨Z491,(R Z5418 u93 93),Z491,Z491⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5962,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2440,(R Z7743 u28 28),Z2440,Z2440⟩,Z3830⟩,⟨⟨(R u71 Z736 71),(R Z5532 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z6236,Z1712,Z1712⟩,(R u84 Z2708 84),(R Z4933 u117 117)⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5631 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z1902,Z6492,Z1902,Z1902⟩,Z3071,Z5036⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5332 u93 93),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u84 Z1219 84),Z5800,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2270 108),(R Z7097 u28 28),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3575⟩,⟨⟨(R u76 Z578 76),Z5438,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5996,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2504,Z3880⟩,⟨⟨Z787,(R Z5553 u93 93),Z787,Z787⟩,⟨Z1756,Z6296,Z1756,Z1756⟩,Z2836,(R Z4952 u93 93)⟩,⟨⟨(R u84 Z1005 84),(R Z5652 u127 127),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1957,(R Z6552 u28 28),Z1957,Z1957⟩,(R u126 Z3206 126),(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5241,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1044 u5 5) u23 23),(R Z5716 u127 127),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u8 Z2048 8),Z6682,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3337⟩,⟨⟨(R u65 Z428 65),Z5366,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5835 u56 56) u120 120),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7413 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3670⟩,⟨⟨Z632,(R (R Z5485 u56 56) u120 120),Z632,Z632⟩,⟨(R (R Z1605 u93 93) u127 127),Z6068,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2589,Z4288⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6360,Z1818,Z1818⟩,(R u121 Z2957 121),Z4983⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5291 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1104,Z1104⟩,⟨(R u121 Z2121 121),Z6780,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3446⟩,⟨⟨Z473,Z5401,Z473,Z473⟩,⟨Z1388,(R (R Z5860 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u126 Z2393 126),Z7597,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3756⟩,⟨⟨Z681,(R Z5508 u127 127),Z681,Z681⟩,⟨Z1658,Z6168,Z1658,Z1658⟩,Z2661,(R Z4636 u117 117)⟩,⟨⟨(R u84 Z903 84),Z5611,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1855 108),Z6448,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z3029 57),(R Z5011 u127 127)⟩⟩,⟨⟨⟨Z292,Z5314,Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z5778 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R Z6922 u28 28),Z2189,Z2189⟩,Z3517⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5424 u93 93),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u76 Z1432 76),Z5970,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2452 u127 127),(R Z7760 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3840⟩,⟨⟨(R u71 Z745 71),(R Z5536 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,Z6252,Z1726,Z1726⟩,(R u54 Z2723 54),(R Z4938 u93 93)⟩,⟨⟨(R u84 Z948 84),Z5636,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u117 117),Z6504,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z5040⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5338 u93 93),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u57 Z1242 57),(R (R Z5808 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2276 108),(R Z7135 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3593⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5442 u127 127),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u126 Z1542 126),Z6010,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2518 57),Z3885⟩,⟨⟨(R u76 Z796 76),(R (R Z5562 u93 93) u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1760,Z6308,Z1760,Z1760⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4960⟩,⟨⟨(R u84 Z1009 84),(R (R Z5669 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1971 u118 118),(R Z6568 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3232 u61 61) u64 64),(R Z5204 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5261,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R Z5729 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2078 u72 72),Z6710,(R Z2078 u72 72),(R Z2078 u72 72)⟩,Z3352⟩,⟨⟨Z440,(R Z5372 u127 127),Z440,Z440⟩,⟨Z1339,(R (R Z5840 u56 56) u120 120),Z1339,Z1339⟩,⟨Z2342,(R Z7444 u28 28),Z2342,Z2342⟩,Z3712⟩,⟨⟨(R Z650 u93 93),(R Z5495 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6094,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2610,Z4328⟩,⟨⟨Z864,(R (R Z5586 u93 93) u127 127),Z864,Z864⟩,⟨Z1837,Z6394,Z1837,Z1837⟩,(R u121 Z2962 121),(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5297 u127 127),Z141,Z141⟩,⟨Z1114,(R Z5752 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2128 121),(R Z6796 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3456⟩,⟨⟨(R u76 Z479 76),Z5406,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1392,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1392,Z1392⟩,⟨Z2404,Z7659,Z2404,Z2404⟩,Z3760⟩,⟨⟨Z692,(R Z5514 u93 93),Z692,Z692⟩,⟨(R u65 Z1692 65),Z6192,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2674,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨Z907,(R Z5616 u127 127),Z907,Z907⟩,⟨Z1871,Z6460,Z1871,Z1871⟩,(R u57 Z3033 57),(R (R Z5018 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z5320,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u71 Z1174 71),(R (R Z5786 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2216 108),(R Z6993 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3524⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5978,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7775,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3860⟩,⟨⟨(R u71 Z751 71),(R Z5540 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z6262,Z1743,Z1743⟩,Z2735,Z4942⟩,⟨⟨(R u84 Z997 84),(R Z5642 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,Z6524,Z1925,Z1925⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),Z5343,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u57 Z1254 57),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7178 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3613⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5458,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1553,Z6022,Z1553,Z1553⟩,(R u121 Z2541 121),Z4080⟩,⟨⟨(R Z808 u72 72),(R (R Z5568 u93 93) u117 117),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨(R u99 Z1794 99),Z6316,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u57 Z2941 57),(R Z4968 u93 93)⟩,⟨⟨(R u84 Z1013 84),(R Z5686 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1976 u118 118),Z6596,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3303 126),(R Z5218 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5227 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1018 84),Z5696,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6626,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3320⟩,⟨⟨(R u1 Z398 1),(R Z5348 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5821,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z7310 u28 28),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3619⟩,⟨⟨(R u76 Z593 76),(R (R Z5470 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1578 u15 15) u23 23),Z6040,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,(R u54 Z2561 54),Z4228⟩,⟨⟨(R u1 Z823 1),(R (R Z5573 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1805 99),Z6332,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u121 Z2950 121),(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5273 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5736,Z1077,Z1077⟩,⟨Z2083,Z6746,Z2083,Z2083⟩,Z3422⟩,⟨⟨(R Z461 u12 12),(R (R Z5387 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5850 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),(R Z7530 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3722⟩,⟨⟨Z657,(R (R Z5500 u56 56) u120 120),Z657,Z657⟩,⟨Z1649,(R Z6130 u28 28),Z1649,Z1649⟩,(R Z2634 u35 35),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u84 Z891 84),Z5601,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z6412 u28 28),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4999 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5767 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6845 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3493⟩,⟨⟨Z484,(R (R Z5415 u56 56) u120 120),Z484,Z484⟩,⟨(R u84 Z1425 84),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2428,(R Z7739 u28 28),Z2428,Z2428⟩,Z3789⟩,⟨⟨Z703,(R Z5519 u93 93),Z703,Z703⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6224,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u84 Z2701 84),Z4930⟩,⟨⟨Z917,(R Z5628 u117 117),Z917,Z917⟩,⟨(R (R Z1894 u5 5) u39 39),Z6484,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z3059 121),(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5327 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z5794,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z7001,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,Z3569⟩,⟨⟨(R u76 Z574 76),Z5435,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1461,Z5988,Z1461,Z1461⟩,(R u108 Z2491 108),Z3866⟩,⟨⟨Z774,(R Z5549 u93 93),Z774,Z774⟩,⟨Z1752,Z6286,Z1752,Z1752⟩,(R u62 (R u54 Z2790 54) 62),(R (R Z4949 u56 56) u120 120)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5649 u117 117) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 Z1936 54),(R Z6538 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u126 Z3202 126),(R (R (R Z5051 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5236,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u71 Z2023 71),Z6668,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3325⟩,⟨⟨(R u65 Z422 65),Z5355,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5829 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z7357 u28 28),Z2310,Z2310⟩,Z3663⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5480 u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6056,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2576,Z4264⟩,⟨⟨(R u65 Z847 65),(R (R Z5577 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6344,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2954 121),Z4979⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5288 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1083 54),(R Z5742 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2115 121),(R Z6769 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428⟩,⟨⟨(R u76 Z469 76),(R Z5396 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1373,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1373,Z1373⟩,⟨(R u126 Z2388 126),(R Z7591 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3739⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5505 u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1655,Z6152,Z1655,Z1655⟩,(R u99 Z2655 99),Z4524⟩,⟨⟨Z899,Z5606,Z899,Z899⟩,⟨(R u99 Z1851 99),Z6432,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u57 Z3020 57),(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u8 Z259 8),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u71 Z1161 71),(R Z5775 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2177 108),Z6851,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3501⟩,⟨⟨Z493,(R Z5420 u93 93),Z493,Z493⟩,⟨(R u84 Z1429 84),Z5964,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2448 u127 127),(R Z7745 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3833⟩,⟨⟨(R u71 Z739 71),(R Z5533 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,Z6240,Z1714,Z1714⟩,(R u84 Z2712 84),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5632,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1908,(R Z6494 u28 28),Z1908,Z1908⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z5037⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z5333 u93 93),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R (R Z1232 u72 72) u120 120),Z5802,(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u108 Z2271 108),(R Z7118 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3579⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5439 u117 117),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5998,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2507,Z3881⟩,⟨⟨(R u76 Z790 76),(R (R Z5555 u93 93) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1757,Z6300,Z1757,Z1757⟩,(R (R (R Z2848 u23 23) u39 39) u56 56),Z4953⟩,⟨⟨(R u84 Z1006 84),(R (R Z5660 u56 56) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1963,(R Z6558 u28 28),Z1963,Z1963⟩,(R u126 Z3209 126),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5243 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1046 u5 5) u23 23),Z5719,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2057,Z6688,Z2057,Z2057⟩,Z3339⟩,⟨⟨(R u65 Z430 65),(R Z5369 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1336,Z1336⟩,⟨(R (R Z2320 u46 46) u61 61),Z7418,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3707⟩,⟨⟨Z638,(R Z5487 u127 127),Z638,Z638⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,Z2602,Z4292⟩,⟨⟨(R u65 Z854 65),(R (R Z5582 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,(R Z6364 u28 28),Z1830,Z1830⟩,(R u121 Z2958 121),Z4984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5292,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z5748 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6781,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3449⟩,⟨⟨Z476,(R Z5402 u127 127),Z476,Z476⟩,⟨Z1389,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2394 126),Z7604,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3757⟩,⟨⟨Z683,(R Z5511 u93 93),Z683,Z683⟩,⟨Z1659,Z6172,Z1659,Z1659⟩,Z2666,Z4652⟩,⟨⟨(R u84 Z904 84),(R Z5613 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1858 108),Z6452,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u57 Z3030 57),Z5013⟩⟩,⟨⟨⟨Z293,Z5317,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5780 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z6936 u28 28),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3519⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5425 u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5972,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2453 u127 127),(R Z7761 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3854⟩,⟨⟨(R u71 Z746 71),(R Z5537 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z6254 u28 28),Z1729,Z1729⟩,(R u54 Z2726 54),Z4939⟩,⟨⟨(R u84 Z950 84),(R Z5639 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u117 117),Z6512,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u108 Z3114 108),(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5339 u93 93) u127 127),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R u57 Z1244 57),(R Z5810 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7136 u28 28),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3595⟩,⟨⟨(R u76 Z583 76),(R (R Z5451 u56 56) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1544 126),Z6012,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2521 57),Z3886⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1762,(R Z6310 u28 28),Z1762,Z1762⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u84 Z1010 84),Z5670,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1973 u118 118),Z6580,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5205 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5265 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5731 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6712,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,Z3355⟩,⟨⟨Z450,Z5374,Z450,Z450⟩,⟨Z1340,Z5841,Z1340,Z1340⟩,⟨Z2344,(R Z7445 u28 28),Z2344,Z2344⟩,Z3713⟩,⟨⟨(R Z651 u93 93),(R (R Z5496 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6100,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2611 u118 118),Z4340⟩,⟨⟨Z882,Z5590,Z882,Z882⟩,⟨(R (R Z1839 u35 35) u44 44),Z6400,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u121 Z2963 121),(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5300 u56 56) u120 120),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1116,(R (R Z5758 u56 56) u120 120),Z1116,Z1116⟩,⟨Z2136,(R Z6808 u28 28),Z2136,Z2136⟩,Z3458⟩,⟨⟨(R u76 Z480 76),(R Z5407 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1393,(R Z5868 u127 127),Z1393,Z1393⟩,⟨Z2407,(R Z7692 u28 28),Z2407,Z2407⟩,Z3762⟩,⟨⟨Z699,(R Z5515 u93 93),Z699,Z699⟩,⟨(R u65 Z1694 65),(R Z6196 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2680,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z908,Z5618,Z908,Z908⟩,⟨Z1876,Z6462,Z1876,Z1876⟩,(R u121 Z3046 121),Z5019⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5323 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z6995 u28 28),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3545⟩,⟨⟨(R u76 Z526 76),(R Z5429 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u84 Z1438 84),Z5980,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7796,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3861⟩,⟨⟨Z754,(R (R Z5541 u93 93) u127 127),Z754,Z754⟩,⟨Z1744,Z6264,Z1744,Z1744⟩,(R u62 (R u54 Z2777 54) 62),Z4944⟩,⟨⟨(R u84 Z998 84),(R (R Z5644 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,Z6528,Z1928,Z1928⟩,(R u126 Z3195 126),Z5045⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),Z5344,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u121 Z1265 121),(R Z5816 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z7192 u28 28),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3614⟩,⟨⟨(R u76 Z589 76),Z5459,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1554,Z6026,Z1554,Z1554⟩,(R u121 Z2542 121),Z4100⟩,⟨⟨Z811,(R (R (R Z5569 u56 56) u93 93) u120 120),Z811,Z811⟩,⟨(R u99 Z1797 99),Z6318,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u57 Z2946 57),(R Z4969 u93 93)⟩,⟨⟨(R u84 Z1014 84),(R (R Z5690 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2007 71),Z6600,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3306 126),(R (R Z5219 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23737 ok23737)
