import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s38297 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 125356540198966) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 7231844329804901122060) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108608413863) (lf 1071975471858434118) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 221195) (lf 17046757502) (lf 221195) (lf 221195)) (node (lf 125905424130181) (lf 9371999951612480929882) (lf 125905424130181) (lf 125905424130181)) (node (lf 58829174317131) (lf 999880487445594132) (lf 58829174317131) (lf 58829174317131)) (lf 202317723467824)) (node (node (lf 11879456905) (lf 7822239228152575868956) (lf 11879456905) (lf 11879456905)) (node (lf 102815948431523) (lf 127556100464702) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 972881983854592032) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 1677893641) (lf 8486457131592242069548) (lf 1677893641) (lf 1677893641)) (node (lf 132503030800529) (lf 8781397851398063046664) (lf 132503030800529) (lf 132503030800529)) (node (lf 105784551419033653416149022) (lf 8781505956480817807402) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211))) (node (node (node (lf 1335431) (lf 1138695) (lf 1335431) (lf 1335431)) (node (lf 53328528777233) (lf 9371927876426256826426) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294659) (lf 972874285930905612) (lf 4765294659) (lf 4765294659)) (lf 61030076801099)) (node (node (lf 112710479093893) (lf 8412526029114077249560) (lf 112710479093893) (lf 112710479093893)) (node (lf 88859811120685952419553286) (lf 139653412798566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634004080183119200394) (lf 7453340372176197894166) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13651140117477859147826)) (node (node (lf 29139004465157) (lf 125354795368476) (lf 29139004465157) (lf 29139004465157)) (node (lf 1351106279510458380) (lf 130849736343632) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1540282755446358086) (lf 6494001601647080685604) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 3440925)) (node (node (lf 972865490711134344) (lf 139649520484396) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12148056213) (lf 1044939576281907208) (lf 12148056213) (lf 12148056213)) (node (lf 140202699612319) (lf 8781505959779352690736) (lf 140202699612319) (lf 140202699612319)) (lf 3424599))) (node (node (node (lf 4630618117) (lf 12080734260) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837821472912) (lf 8855473095452583051340) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289283) (lf 5903633724897170210836) (lf 117111747289283) (lf 117111747289283)) (lf 62129856897071)) (node (node (lf 647215) (lf 8043744270026546003992) (lf 647215) (lf 647215)) (node (lf 22542605918217) (lf 891789700288266252) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 6493974574551758274586) (lf 112713499443340) (lf 112713499443340)) (lf 2089087)) (node (node (lf 117110136283269) (lf 9371783751342576058408) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228259887) (lf 5903624711100845686792) (lf 4228259887) (lf 4228259887)) (node (lf 119311441764505) (lf 972886382169604132) (lf 119311441764505) (lf 119311441764505)) (lf 3375405)) (node (node (lf 8043492070650799079562) (lf 119858847760436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 434217) (lf 5534689831825006821388) (lf 434217) (lf 434217)) (node (lf 15101313184) (lf 1044942878440718398) (lf 15101313184) (lf 15101313184)) (lf 3514795))) (node (node (node (lf 1122439) (lf 14630469639) (lf 1122439) (lf 1122439)) (node (lf 55528894308389) (lf 128657088397396) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 7231844334202947633172) (lf 118211393151171) (lf 118211393151171)) (lf 140203773485287)) (node (node (lf 7600842271574581133446) (lf 131951596797976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 128104447385737) (lf 792723702625468452) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972615) (lf 118757591220250) (lf 14966972615) (lf 14966972615)) (lf 3318163)) (node (node (lf 100615985504407) (lf 139649252048936) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 972865489569316872) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 1044939578295173158) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 10537361557) (lf 8633913996089433210934) (lf 10537361557) (lf 10537361557)) (node (lf 1532077) (lf 7231799293808627335180) (lf 1532077) (lf 1532077)) (node (lf 15571132612) (lf 1044957172092092478) (lf 15571132612) (lf 15571132612)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 14966595743) (lf 128655075131446) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866527) (lf 7010501415318493364236) (lf 140200551866527) (lf 140200551866527)) (node (lf 15503777959) (lf 15571026000) (lf 15503777959) (lf 15503777959))) (node (node (lf 1269899) (lf 8412417942723020161048) (lf 1269899) (lf 1269899)) (node (lf 6641602578041397330052) (lf 126458870415456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99740291233317385788735498) (lf 1044957169273520148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 132507124957360)) (node (node (lf 1543675923) (lf 9371783744745506291740) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 108859503542342) (lf 129205167022243) (lf 129205167022243)) (node (lf 46734814781461) (lf 7305793446681575456800) (lf 46734814781461) (lf 46734814781461)) (lf 3211543)) (node (node (lf 119307280507029) (lf 117659287601196) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080961229026295952) (lf 7231916385199915925512) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123710025195727) (lf 8781532978078582079530) (lf 123710025195727) (lf 123710025195727)) (lf 3440973))) (node (node (node (lf 1597579) (lf 10470088732) (lf 1597579) (lf 1597579)) (node (lf 87046200935750735069642768) (lf 126456320278586) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 855760900383555596) (lf 13624713411) (lf 13624713411)) (lf 13355992209000575352874)) (node (node (lf 7526974222789667537028) (lf 7822239225953552613400) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127004935774371) (lf 765686711295754248) (lf 127004935774371) (lf 127004935774371)) (node (lf 1679437) (lf 7305793441184017317910) (lf 1679437) (lf 1679437)) (lf 2089191)) (node (node (lf 86321931657363) (lf 139648446742556) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 127558247948382) (lf 11879686315) (lf 11879686315)) (node (lf 122610110881991) (lf 1044926384021225508) (lf 122610110881991) (lf 122610110881991)) (lf 3244321)) (node (node (lf 50031738724379) (lf 8412634130898297126964) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309015) (lf 972885280778911752) (lf 4228309015) (lf 4228309015)) (node (lf 9371954918371161129118) (lf 891809488611885104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 12214951990) (lf 13221568645) (lf 13221568645)) (node (lf 2885984291) (lf 139651667968076) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 972859992816402452) (lf 117111747289221) (lf 117111747289221)) (lf 69826438324303)) (node (node (lf 1302673) (lf 8265123213309972791320) (lf 1302673) (lf 1302673)) (node (lf 3288670245) (lf 118757188919316) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 720660608143589402) (lf 5436465223) (lf 5436465223)) (lf 1720444884831944766)) (node (node (lf 7822230218758660702340) (lf 8412679160297501147176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468971) (lf 5903633718300100444168) (lf 7449468971) (lf 7449468971)) (node (lf 1008925627905638552) (lf 1071984265669754916) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3178801)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 6124985642184786214924) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 8191246185913173721150) (lf 7181475939) (lf 7181475939)) (lf 3457381))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (node (lf 55528894275589) (lf 139652204838996) (lf 55528894275589) (lf 55528894275589)) (node (lf 963883583311200390) (lf 1044925283435839508) (lf 963883583311200390) (lf 963883583311200390)) (lf 140203773485231)) (node (node (lf 3288473613) (lf 8412471988117571960860) (lf 3288473613) (lf 3288473613)) (node (lf 8560081976655523119240) (lf 882798993305272362) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6510223439) (lf 1071984264998666266) (lf 6510223439) (lf 6510223439)) (lf 3227913)) (node (node (lf 6715326495144419672198) (lf 6863008545114027376684) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7583703087) (lf 7305649318299359805448) (lf 7583703087) (lf 7583703087)) (node (lf 14698496154) (lf 891803991053746214) (lf 14698496154) (lf 14698496154)) (lf 3408193)) (node (node (lf 10537312397) (lf 112162400469046) (lf 10537312397) (lf 10537312397)) (node (lf 1417373) (lf 6125012663782550487052) (lf 1417373) (lf 1417373)) (node (lf 1892455) (lf 8781541999571487998020) (lf 1892455) (lf 1892455)) (lf 3441009)))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 12819095703) (lf 9371864826031473524794) (lf 12819095703) (lf 12819095703)) (node (lf 1144019321196232862) (lf 7453232280287582666764) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789404841) (lf 1071978771601277022) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 24740957921293) (lf 6715371531134182948888) (lf 24740957921293) (lf 24740957921293)) (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410282221763) (lf 7010483406417541988374) (lf 120410282221763) (lf 120410282221763)) (lf 958547)) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 8633913990596238000266) (lf 127556637384774) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1531287650685190164) (lf 972886381901168672) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3326231)) (node (node (lf 88520954912905) (lf 8634085127377715462188) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 972874285662470152) (lf 3557187619) (lf 3557187619)) (node (lf 140202833862871) (lf 999917875941326890) (lf 140202833862871) (lf 140202833862871)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 11275395112) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521223381137) (lf 131953878499386) (lf 88521223381137) (lf 88521223381137)) (node (lf 5704818755) (lf 1044942875085275148) (lf 5704818755) (lf 5704818755)) (lf 15973834922)) (node (node (lf 139275) (lf 102264782405656) (lf 139275) (lf 139275)) (node (lf 6715398561535624495238) (lf 720652914045222924) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 972886381230080022) (lf 44535388872717) (lf 44535388872717)) (lf 1892535)) (node (node (lf 117110136283283) (lf 98967321215016) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686309) (lf 5903588682303826657288) (lf 11879686309) (lf 11879686309)) (node (lf 119311441649815) (lf 1044928583044513828) (lf 119311441649815) (lf 119311441649815)) (lf 3211559)) (node (node (lf 120407194837147) (lf 8265096207105371308084) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292327) (lf 1044943974328483848) (lf 12819292327) (lf 12819292327)) (node (lf 53332689952801) (lf 127555160637488) (lf 53332689952801) (lf 53332689952801)) (lf 3211615))) (node (node (node (lf 11074183301) (lf 13691347020) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 7231817312605183361044) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192090855)) (node (node (lf 1433739) (lf 8486511163792654336024) (lf 1433739) (lf 1433739)) (node (lf 97318121824421) (lf 891797396467007514) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 7010510430214329516058) (lf 6375989323) (lf 6375989323)) (lf 17114587327)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 675614716265152520) (lf 11879702699) (lf 11879702699)) (node (lf 123159866671256) (lf 7453277330577507614758) (lf 123159866671256) (lf 123159866671256)) (lf 3424565)) (node (node (lf 18143888187405) (lf 128654940913716) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957843482) (lf 7231790286609372577804) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913024035) (lf 1044946176975650878) (lf 6913024035) (lf 6913024035)) (lf 3408231))) (node (node (node (lf 92919001391241) (lf 15301959780) (lf 92919001391241) (lf 92919001391241)) (node (lf 99517145063587) (lf 126458199326806) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489704943750) (lf 855765298430066708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372026984762365821102)) (node (node (lf 5435957257) (lf 8412490002516081475612) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 1071950177655177258) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 7010528447911373914144) (lf 7584096337) (lf 7584096337)) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 9371765739143089799212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7583703081) (lf 6494001586253917896712) (lf 7583703081) (lf 7583703081)) (node (lf 69825498701915) (lf 7010555475006696325162) (lf 69825498701915) (lf 69825498701915)) (lf 3162439)) (node (node (lf 2214846487) (lf 8486457137089800208438) (lf 2214846487) (lf 2214846487)) (node (lf 4228341807) (lf 7305604284502109274124) (lf 4228341807) (lf 4228341807)) (node (lf 1612349146651181094) (lf 127557845942340) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 53328528793629) (lf 9371900854828492554298) (lf 53328528793629) (lf 53328528793629)) (node (lf 516129) (lf 972870987395973132) (lf 516129) (lf 516129)) (lf 128108541542568)) (node (node (lf 81000833945388945089052676) (lf 92369177608216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56628540203047) (lf 131956697071716) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461699) (lf 1044925283570057238) (lf 129206509461699) (lf 129206509461699)) (lf 1007667)) (node (node (lf 46732801122323) (lf 8486511165991677591580) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941055131661) (lf 14496522320) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295793812) (lf 999887084515360800) (lf 14295793812) (lf 14295793812)) (lf 3293467)) (node (node (lf 720660063086346376) (lf 126455380754476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187621) (lf 7305766411889671651336) (lf 3557187621) (lf 3557187621)) (node (lf 122610245099727) (lf 7231979457584931782704) (lf 122610245099727) (lf 122610245099727)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 11543863340) (lf 2483101701) (lf 2483101701)) (node (lf 725166411895472272) (lf 119860458373196) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6778691653) (lf 118756651696140) (lf 6778691653) (lf 6778691653)) (lf 1957999)) (node (node (lf 385035) (lf 112160387203096) (lf 385035) (lf 385035)) (node (lf 8486322024707295297670) (lf 792710508485935116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920055308) (lf 127557845565462) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1007723)) (node (node (lf 117108257235077) (lf 8264979106917989695528) (lf 117108257235077) (lf 117108257235077)) (node (lf 792728653582860428) (lf 630578719991365640) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967038103) (lf 1044931881579446308) (lf 14967038103) (lf 14967038103)) (lf 3326247)) (node (node (lf 120407194820755) (lf 8412679166894570913844) (lf 120407194820755) (lf 120407194820755)) (node (lf 450613) (lf 999917873659625480) (lf 450613) (lf 450613)) (node (lf 193520556703776) (lf 7305793463174249873470) (lf 193520556703776) (lf 193520556703776)) (lf 3375457))) (node (node (node (lf 73735) (lf 14362435670) (lf 73735) (lf 73735)) (node (lf 55528357404707) (lf 8855473099850629562452) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026937276964839556) (lf 6051252713483388846100) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507192058063)) (node (node (lf 1695879) (lf 125354526933016) (lf 1695879) (lf 1695879)) (node (lf 128104984289447) (lf 855771898385514528) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449862223) (lf 972881983451938842) (lf 7449862223) (lf 7449862223)) (lf 3187075)) (node (node (lf 84023517546408279781031942) (lf 9371972902526925963304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 7010483398720960593928) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002698) (lf 7231979452087373643814) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3359035)) (node (node (lf 1279039888305586188) (lf 7822257256844736544822) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550758555) (lf 972858892767887372) (lf 12550758555) (lf 12550758555)) (node (lf 1603345245797105700) (lf 1071961172301447230) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3359083))) (node (node (node (lf 756688309476966532) (lf 15436177510) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 95119098552453) (lf 123159932829786) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436383241) (lf 1044942875622146068) (lf 5436383241) (lf 5436383241)) (lf 62129856716849)) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 90068884478223274941366282) (lf 104461457031230) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1044931881311010848) (lf 5839167571) (lf 5839167571)) (lf 3162383)) (node (node (lf 18143619768329) (lf 102266124582956) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 7453232278088559411208) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825364451415) (lf 7231979454286396899370) (lf 69825364451415) (lf 69825364451415)) (lf 3408201)) (node (node (lf 4228112411) (lf 117659958689846) (lf 4228112411) (lf 4228112411)) (node (lf 8523341855) (lf 6125039685380314759180) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 118760544010310) (lf 131407277777095) (lf 131407277777095)) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 9371972910223507357750) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 7305631306099873546252) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 1044957172628963398) (lf 16040911047) (lf 16040911047))) (node (node (lf 352267) (lf 17046790270) (lf 352267) (lf 352267)) (node (lf 125906229502117) (lf 131956025983066) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 999917874464931860) (lf 58829979623499) (lf 58829979623499)) (lf 132507192074417)) (node (node (lf 11879587985) (lf 8633895967397272535068) (lf 11879587985) (lf 11879587985)) (node (lf 129204227498147) (lf 1071961172771455038) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151171) (lf 8191210140623480274976) (lf 5839151171) (lf 5839151171)) (lf 3326223)) (node (node (lf 2214797321) (lf 116559775957036) (lf 2214797321) (lf 2214797321)) (node (lf 797232803100295312) (lf 6494019600652427411464) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 105785658228184424664121374) (lf 7305793452179133595690) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244363))) (node (node (node (lf 1597575) (lf 756688302966505483) (lf 1597575) (lf 1597575)) (node (lf 6509830173) (lf 123157785346106) (lf 6509830173) (lf 6509830173)) (node (lf 5033730115) (lf 1044931879968833548) (lf 5033730115) (lf 5033730115)) (lf 61030076604459)) (node (node (lf 112711552835717) (lf 98966247473176) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 131957099724906) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478226456714) (lf 855766397941694486) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 958565)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1351104630041640972) (lf 122060287156318) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1540282755446358038) (lf 7010510435711887654948) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3473693)) (node (node (lf 972865490711117960) (lf 100067638165556) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12148048020) (lf 8781505937789120135176) (lf 12148048020) (lf 12148048020)) (node (lf 9371954918371161194702) (lf 7305793455477668479024) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3473751))) (node (node (node (lf 9463472261) (lf 12214255623) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837687255184) (lf 126457528238156) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125907840311491) (lf 7010438369321756573716) (lf 125907840311491) (lf 125907840311491)) (lf 69826572574799)) (node (node (lf 81605370723245044590002182) (lf 8265105198911463276568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288670247) (lf 76973666336780) (lf 3288670247) (lf 3288670247)) (node (lf 13758922892) (lf 7010483408616565243930) (lf 13758922892) (lf 13758922892)) (lf 69826438225983)) (node (node (lf 6641530511650192507012) (lf 112161460944936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 7010429355525432049672) (lf 7449485359) (lf 7449485359)) (node (lf 123709622509721) (lf 999889283538616356) (lf 123709622509721) (lf 123709622509721)) (lf 3391789)) (node (node (lf 8043618172539944263818) (lf 8412724202890844700724) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 434201) (lf 5682263784414951669772) (lf 434201) (lf 434201)) (node (lf 123709958062240) (lf 8781532989073698357310) (lf 123709958062240) (lf 123709958062240)) (lf 3375461))) (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (node (lf 29140078338053) (lf 9371999948313946046548) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007486173379) (lf 7305631310497920057364) (lf 127007486173379) (lf 127007486173379)) (lf 131407411994831)) (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (node (lf 128104984289417) (lf 90167805870116) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714439) (lf 999883785980477466) (lf 16040714439) (lf 16040714439)) (lf 3482023)) (node (node (lf 118209782161559) (lf 8412526040109193527340) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040583343) (lf 8191075019440519381000) (lf 16040583343) (lf 16040583343)) (node (lf 14899962058) (lf 7305793449980110340134) (lf 14899962058) (lf 14899962058)) (lf 3522875)) (node (node (lf 10537361549) (lf 102266795671606) (lf 10537361549) (lf 10537361549)) (node (lf 1532061) (lf 7453160222693544607756) (lf 1532061) (lf 1532061)) (node (lf 15571132580) (lf 1071984267414585406) (lf 15571132580) (lf 15571132580)) (lf 3309935)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 972867688861040652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1071984270166769830) (lf 127558247759952) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1400971) (lf 8486204919017992585240) (lf 1400971) (lf 1400971)) (node (lf 8412526040113757855906) (lf 128657893703776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 113813212455107) (lf 1071984264596013076) (lf 113813212455107) (lf 113813212455107)) (lf 16175186096)) (node (node (lf 1812111379) (lf 112160655638556) (lf 1812111379) (lf 1812111379)) (node (lf 6862972516324592599178) (lf 118760544362566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1531287650685304900) (lf 882793493264105504) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3227927)) (node (node (lf 88520954929289) (lf 9371909854331165917228) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080961228892078224) (lf 7305703361494888349704) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 140202833862875) (lf 972886382572257322) (lf 140202833862875) (lf 140202833862875)) (lf 3457357))) (node (node (node (lf 1335443) (lf 10470121500) (lf 1335443) (lf 1335443)) (node (lf 88521357631641) (lf 9371981919621785370682) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624729795) (lf 972881982512414732) (lf 13624729795) (lf 13624729795)) (lf 13355992207350703931434)) (node (node (lf 7527046280383705464964) (lf 100065759117336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617059377319) (lf 74774643081224) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 7453367393773962166294) (lf 44535388921925) (lf 44535388921925)) (lf 2089175)) (node (node (lf 99516071190675) (lf 8412490009113151242280) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 130857453920366) (lf 11611234469) (lf 11611234469)) (node (lf 14967054551) (lf 7010528450110397169700) (lf 14967054551) (lf 14967054551)) (lf 3195173)) (node (node (lf 85231410240267290920763402) (lf 8633995059783214399540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691307031) (lf 1044942874816839688) (lf 3691307031) (lf 3691307031)) (node (lf 9371954918370892693662) (lf 972886382974910512) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 1053944576715079738) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 6051225691885624573972) (lf 125907840311429) (lf 125907840311429)) (lf 110621361578709332567638062)) (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (node (lf 26940786647049) (lf 909809595953266710) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 972865490777276442) (lf 6376005711) (lf 6376005711)) (lf 14093884496544365527102)) (node (node (lf 7822230220957683957892) (lf 117659019165736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 7010438362724686807048) (lf 4228243495) (lf 4228243495)) (node (lf 1008925627905638552) (lf 6494019617145101828134) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309873)) (node (node (lf 18143888236565) (lf 9371972909123995729972) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 6272559594774731063308) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1044943977952362558) (lf 6778806339) (lf 6778806339)) (lf 3506533))) (node (node (node (lf 2751668233) (lf 15033524320) (lf 2751668233) (lf 2751668233)) (node (lf 88253503491431971867082756) (lf 119861129461846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 1044931880505704468) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9372026984762366017742)) (node (node (lf 5435957261) (lf 92369446043676) (lf 5435957261) (lf 5435957261)) (node (lf 1044928033423917192) (lf 891806192560029738) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223437) (lf 972867690203217952) (lf 6510223437) (lf 6510223437)) (lf 3260681)) (node (node (lf 7895918115861830975622) (lf 8412535047308448284716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288703017) (lf 972867688592605192) (lf 3288703017) (lf 3288703017)) (node (lf 122060489179290) (lf 972886382303821862) (lf 122060489179290) (lf 122060489179290)) (lf 3473729)) (node (node (lf 720662262378037388) (lf 7896161326730020814902) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102266662387868) (lf 6272586616372495335436) (lf 102266662387868) (lf 102266662387868)) (node (lf 61029808365607) (lf 118760409792580) (lf 61029808365607) (lf 61029808365607)) (lf 3457393)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 8265096210403906191418) (lf 14966579351) (lf 14966579351)) (node (lf 1144019320927797406) (lf 7010528436916257636364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 132506789388457) (lf 130857454731374) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42333143965709) (lf 6862945483724127797272) (lf 42333143965709) (lf 42333143965709)) (node (lf 8412526040113757855876) (lf 126459138850916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 129206375243971) (lf 972865490508840982) (lf 129206375243971) (lf 129206375243971)) (lf 958515)) (node (node (lf 10403111059) (lf 117658213859356) (lf 10403111059) (lf 10403111059)) (node (lf 8633913991695749628042) (lf 1071965570817966150) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307415701) (lf 8191246169420499304480) (lf 119311307415701) (lf 119311307415701)) (lf 3195163)) (node (node (lf 119307817394325) (lf 123156845821996) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187603) (lf 1044931879700398088) (lf 3557187603) (lf 3557187603)) (node (lf 123710025162911) (lf 127557845729322) (lf 123710025162911) (lf 123710025162911)) (lf 3391829))) (node (node (node (lf 1089541) (lf 11274616843) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 139650460008506) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778560579) (lf 972886380558991372) (lf 6778560579) (lf 6778560579)) (lf 130857655943338)) (node (node (lf 253969) (lf 9371783742546483036184) (lf 253969) (lf 253969)) (node (lf 8486285992611741450374) (lf 720652914447876108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1495239061920104516) (lf 8191246163922941165590) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1761463)) (node (node (lf 99516339658901) (lf 6863008542915004121128) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390243469) (lf 7231754255613330292744) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384919) (lf 7010555471708161441828) (lf 14564384919) (lf 14564384919)) (lf 3227943)) (node (node (lf 102814874558611) (lf 8412670159695316156468) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292311) (lf 909801896888844296) (lf 12819292311) (lf 12819292311)) (node (lf 193520556818512) (lf 999917876343980080) (lf 193520556818512) (lf 193520556818512)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 14228185172) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 8634103163766457532500) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 7305604288900155785236) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140203907735787)) (node (node (lf 1695883) (lf 8855446045267516456984) (lf 1695883) (lf 1695883)) (node (lf 92919941079177) (lf 84670247731226) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 972874286870429722) (lf 7449731147) (lf 7449731147)) (lf 140203773386943)) (node (node (lf 84022336846697872777953286) (lf 8486529186987256873000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 972859992011096072) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 972874287675736102) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 1279039888305635348) (lf 9371999930721760002100) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104749883086422042) (lf 7305577262904345001996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 118760007139390) (lf 1876069) (lf 1876069)) (lf 3424615))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905424130211) (lf 128657222615126) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436399685) (lf 972881983049285652) (lf 5436399685) (lf 5436399685)) (lf 9372026984762097385646)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 855780694075883568) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223377) (lf 7305703374689027883040) (lf 6510223377) (lf 6510223377)) (lf 3244301)) (node (node (lf 1253401) (lf 7822257251347178405932) (lf 1253401) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 7010510420318724866056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690034719) (lf 7305703380186586021930) (lf 53332690034719) (lf 53332690034719)) (lf 3227975)) (node (node (lf 4228128799) (lf 8634031089679745056822) (lf 4228128799) (lf 4228128799)) (node (lf 8523341883) (lf 693631313797922828) (lf 8523341883) (lf 8523341883)) (node (lf 1612345298024710182) (lf 1071984267817238596) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 6509830175) (lf 117660227125306) (lf 6509830175) (lf 6509830175)) (node (lf 4228259873) (lf 1044928581433901068) (lf 4228259873) (lf 4228259873)) (lf 131957033582760)) (node (node (lf 81000834017446539126980612) (lf 9371702677753190219800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88858040197222780681601030) (lf 139653278580836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 7453232285785140805654) (lf 129207314800843) (lf 129207314800843)) (lf 811091)) (node (node (lf 29139004497941) (lf 8634085118581622439964) (lf 29139004497941) (lf 29139004497941)) (node (lf 24741897609229) (lf 122053643190352) (lf 24741897609229) (lf 24741897609229)) (node (lf 118761551593620) (lf 999917875270238240) (lf 118761551593620) (lf 118761551593620)) (lf 3326235)) (node (node (lf 7969714099905612644488) (lf 128654404042796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187605) (lf 855758701360300040) (lf 3557187605) (lf 3557187605)) (node (lf 140202699612375) (lf 972881984928333872) (lf 140202699612375) (lf 140202699612375)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 12080021511) (lf 4630585349) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 8634085144969901506636) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5704818693) (lf 127557845483532) (lf 5704818693) (lf 5704818693)) (lf 62129856929895)) (node (node (lf 385031) (lf 8265096191712208519192) (lf 385031) (lf 385031)) (node (lf 1384489) (lf 855760902866583564) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 1071975468637208598) (lf 112713566560397) (lf 112713566560397)) (lf 1007707)) (node (node (lf 117110136316053) (lf 8412553059507934543912) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 972854494452875272) (lf 1433647) (lf 1433647)) (node (lf 14430036119) (lf 7231979450987862016036) (lf 14430036119) (lf 14430036119)) (lf 3195179)) (node (node (lf 120409073901723) (lf 8634040095779488186420) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691421737) (lf 127557845450760) (lf 3691421737) (lf 3691421737)) (node (lf 123710025179297) (lf 7453367415764194721854) (lf 123710025179297) (lf 123710025179297)) (lf 3408225))) (node (node (node (lf 188423) (lf 1144031961552699403) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 126458065109076) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 6125039689778361270292) (lf 1630279) (lf 1630279)) (lf 132507192058031)) (node (node (lf 1433759) (lf 8634112137980363456536) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 87968782614560) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893198023) (lf 8191210137324945391642) (lf 13893198023) (lf 13893198023)) (lf 3195139)) (node (node (lf 87421443301523) (lf 126455112319016) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226795) (lf 7231844327605877866504) (lf 12819226795) (lf 12819226795)) (node (lf 12765696389844703002650) (lf 7305766428382346068006) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3391803)) (node (node (lf 88521223397525) (lf 8264979114614571089974) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 8191020978444014092300) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134604253569890156580) (lf 999917877283504190) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391851))) (node (node (node (lf 756688309946753158) (lf 15704580202) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 125905692598437) (lf 125358956118106) (lf 125905692598437) (lf 125905692598437)) (node (lf 180325276237892) (lf 972886381095862292) (lf 180325276237892) (lf 180325276237892)) (lf 202317723713616)) (node (node (lf 10805715085) (lf 8633886960198017777692) (lf 10805715085) (lf 10805715085)) (node (lf 90068884532267569981440010) (lf 118760007442494) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 7231979448788838760480) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 2214797335) (lf 9371783753541599313964) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 747672310303211528) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232909938719) (lf 855777393057972266) (lf 52232909938719) (lf 52232909938719)) (lf 3424585)) (node (node (lf 6375596059) (lf 119858981978166) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 6272613637970259607564) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 127556637032518) (lf 131407277777063) (lf 131407277777063)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866551) (lf 720652911562194956) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911015) (lf 1071984267951456326) (lf 16040911015) (lf 16040911015))) (node (node (lf 614411) (lf 6198808653873847435288) (lf 614411) (lf 614411)) (node (lf 125905692565637) (lf 139652607492186) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 127557845549076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175186152)) (node (node (lf 792721505079361672) (lf 100066027552796) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 129205167038635) (lf 891820486613844036) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151123) (lf 1044939577892519968) (lf 5839151123) (lf 5839151123)) (lf 3178773)) (node (node (lf 88520954929301) (lf 9371900847131911159852) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080961229026328744) (lf 7305676339897124077576) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105785658223678075989245982) (lf 972885283060613162) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342667))) (node (node (node (lf 1204363) (lf 10201653272) (lf 1204363) (lf 1204363)) (node (lf 6509830169) (lf 125356808634426) (lf 6509830169) (lf 6509830169)) (node (lf 5033746499) (lf 7231979437793722482700) (lf 5033746499) (lf 5033746499)) (lf 13355992209000575549514)) (node (node (lf 112711552966797) (lf 6863008534118911098904) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218610196643) (lf 139653681234026) (lf 96218610196643) (lf 96218610196643)) (node (lf 8634058123378647646346) (lf 972881983183503382) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 958549)) (node (node (lf 46732801122309) (lf 128653330300956) (lf 46732801122309) (lf 46732801122309)) (node (lf 1351106279510409228) (lf 15571026043) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1540278906820018198) (lf 7305658340891777351716) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3490077)) (node (node (lf 1269787) (lf 8264979113515059462196) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 7453367386077380771848) (lf 1499191) (lf 1499191)) (node (lf 8265145767599913156766) (lf 882802289357127728) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490135))) (node (node (node (lf 10000343173) (lf 12214919222) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 128656551526476) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 7305586274501646270484) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574767)) (node (node (lf 1187979) (lf 117657945423896) (lf 1187979) (lf 1187979)) (node (lf 26940786663433) (lf 76974068989964) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 7231844337501482516506) (lf 1695823) (lf 1695823)) (lf 1720444884832075870)) (node (node (lf 7822122132367603810436) (lf 8265096200508301541416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 666607517010395144) (lf 3154468903) (lf 3154468903)) (node (lf 123709622493337) (lf 1071975469576732708) (lf 123709622493337) (lf 123709622493337)) (lf 3457325)) (node (node (lf 8043618171440365453450) (lf 123157382692916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 335897) (lf 5903624713299868942348) (lf 335897) (lf 335897)) (node (lf 15101264032) (lf 891817185193279550) (lf 15101264032) (lf 15101264032)) (lf 3391845))) (node (node (node (lf 1368199) (lf 14630871130) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 720657309608706068) (lf 127008023044291) (lf 127008023044291)) (lf 131407411994799)) (node (node (lf 1140957193) (lf 6862945485923151052828) (lf 1140957193) (lf 1140957193)) (node (lf 792726454291169416) (lf 127554355683364) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 999917874867585050) (lf 16040845519) (lf 16040845519)) (lf 3383707)) (node (node (lf 100615985488019) (lf 8633886968994110799916) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715651750) (lf 6125057697579801018376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14899962010) (lf 882796791798988838) (lf 14899962010) (lf 14899962010)) (lf 3277119)) (node (node (lf 88521223348365) (lf 8412634131997808754742) (lf 88521223348365) (lf 88521223348365)) (node (lf 1482925) (lf 675616915288408076) (lf 1482925) (lf 1482925)) (node (lf 15369535652) (lf 972886384317087812) (lf 15369535652) (lf 15369535652)) (lf 3375473)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 12819095707) (lf 139650191573046) (lf 12819095707) (lf 12819095707)) (node (lf 1144019321196298414) (lf 1044925282898968588) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 132506789404901) (lf 130857453862992) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1663115) (lf 85772107743256) (lf 1663115) (lf 1663115)) (node (lf 8412490009117514285188) (lf 9371999954911015813216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410416455883) (lf 7010456384819777716246) (lf 120410416455883) (lf 120410416455883)) (lf 16175136944)) (node (node (lf 1812127763) (lf 8265096193911231774748) (lf 1812127763) (lf 1812127763)) (node (lf 8633859947400709554314) (lf 999907976779907142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531287650685304852) (lf 1044942876427452448) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3277079)) (node (node (lf 119307817394327) (lf 119858310889516) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421747) (lf 7453277314084833198088) (lf 3691421747) (lf 3691421747)) (node (lf 123710025195679) (lf 1044943976610185258) (lf 123710025195679) (lf 123710025195679)) (lf 3490125))) (node (node (node (lf 1597587) (lf 1035920282600914984) (lf 1597587) (lf 1597587)) (node (lf 123705863954589) (lf 128655343566906) (lf 123705863954589) (lf 123705863954589)) (node (lf 111063963566275) (lf 8191210129628363997196) (lf 111063963566275) (lf 111063963566275)) (lf 131407411765419)) (node (node (lf 7527046286980976582794) (lf 9371765728147973521432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005875314855) (lf 666609718516678668) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 882787995705966614) (lf 44535388921869) (lf 44535388921869)) (lf 2089143)) (node (node (lf 117108257235091) (lf 8633850937998068514856) (lf 117108257235091) (lf 117108257235091)) (node (lf 95119232770189) (lf 5460866824533992112136) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610110881943) (lf 7305676355290286866468) (lf 122610110881943) (lf 122610110881943)) (lf 3227941)) (node (node (lf 85232590957989897410068490) (lf 8855355988668131672116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 972886380290555912) (lf 34638307581975) (lf 34638307581975)) (node (lf 9371950412022486253726) (lf 8191246178216592326704) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3473755))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (node (lf 6644129827) (lf 8265123246295321624660) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182341) (lf 6125012668180596998164) (lf 125908377182341) (lf 125908377182341)) (lf 110621361578709332299202606)) (node (node (lf 1695889) (lf 9371927857734559154200) (lf 1695889) (lf 1695889)) (node (lf 2751766537) (lf 82471224475670) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 7010501423015074758682) (lf 7449747535) (lf 7449747535)) (lf 17114718431)) (node (node (lf 7822230220957885309060) (lf 119858042454056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468967) (lf 7231799291609604079624) (lf 7449468967) (lf 7449468967)) (node (lf 119311374647448) (lf 7010555472807673069606) (lf 119311374647448) (lf 119311374647448)) (lf 3375413)) (node (node (lf 18143888236557) (lf 8634112153373526245428) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751532957909034) (lf 6493920523659648335884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7181492323) (lf 8781541996272953114686) (lf 7181492323) (lf 7181492323)) (lf 3539301))) (node (node (node (lf 79790579942186610048679940) (lf 1144037459983581280) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274378863047984037892) (lf 123159664394326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 7231979442191768993812) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9372026984762366017710)) (node (node (lf 2214731785) (lf 7527046286976412385308) (lf 2214731785) (lf 2214731785)) (node (lf 1044931881915957384) (lf 93466340753450) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7583965261) (lf 1044925284241145888) (lf 7583965261) (lf 7583965261)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 8633895976193365557292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695672361) (lf 1044925282630533128) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826911) (lf 8191246172719034187814) (lf 1826911) (lf 1826911)) (lf 3522881)) (node (node (lf 1302559) (lf 8043735279319965663286) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7010456379322219577356) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 127556502814788) (lf 61029808136231) (lf 61029808136231)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 14966841503) (lf 8412670162993851039802) (lf 14966841503) (lf 14966841503)) (node (lf 9371806279240076607646) (lf 7305676342096147333132) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 131957033582820) (lf 1071984269562069086) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42334217805837) (lf 7895963151853741735960) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368103) (lf 128658162139236) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 6125057705276382412822) (lf 129207314784459) (lf 129207314784459)) (lf 1007715)) (node (node (lf 84672462880915) (lf 119857237147676) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 111058526797898) (lf 1417261) (lf 1417261)) (node (lf 14497259716) (lf 8781541979780278698016) (lf 14497259716) (lf 14497259716)) (lf 3244315)) (node (node (lf 119307280490633) (lf 9371954890327439704108) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959873587) (lf 8781442887394336833544) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862863) (lf 1071975469979385898) (lf 140202833862863) (lf 140202833862863)) (lf 3424597))) (node (node (node (lf 872488965) (lf 11275427880) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 116561923440716) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704884293) (lf 8191246158425383026700) (lf 5704884293) (lf 5704884293)) (lf 15772237994)) (node (node (lf 385041) (lf 8265060162915189489688) (lf 385041) (lf 385041)) (node (lf 8486322021408760414342) (lf 738667312957390860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1495239061920104460) (lf 909809593470238742) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 139653413519542)) (node (node (lf 117108525703317) (lf 100066832859176) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686285) (lf 7305541231908302716936) (lf 11879686285) (lf 11879686285)) (node (lf 14967038151) (lf 7305703376888051138596) (lf 14967038151) (lf 14967038151)) (lf 3260711)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282290327) (lf 118756383260680) (lf 12282290327) (lf 12282290327)) (node (lf 193520556818464) (lf 127557845778480) (lf 193520556818464) (lf 193520556818464)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 14228217940) (lf 13221798021) (lf 13221798021)) (node (lf 93469629776035) (lf 125358553464916) (lf 93469629776035) (lf 93469629776035)) (node (lf 1026937276495052932) (lf 693635711844433940) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507192090831)) (node (node (lf 1302663) (lf 123155503644696) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 792721503199559712) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 1044931880908357658) (lf 6375989319) (lf 6375989319)) (lf 140203706269886)) (node (node (lf 84023517438318590189256710) (lf 8855464068462118993960) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 5903651732698609958920) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905947) (lf 1044931881713664038) (lf 52232909905947) (lf 52232909905947)) (lf 3522869)) (node (node (lf 1279039888305635340) (lf 131953475846196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325099) (lf 7453151215494289850380) (lf 12819325099) (lf 12819325099)) (node (lf 55531981545509) (lf 999903577189777470) (lf 55531981545509) (lf 55531981545509)) (lf 3457383))) (node (node (node (lf 684626317392527492) (lf 15436144742) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565667) (lf 131955757547606) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294601) (lf 8191210134026410508308) (lf 4765294601) (lf 4765294601)) (lf 9372022478413690945710)) (node (node (lf 5436088337) (lf 7527082315773431414812) (lf 5436088337) (lf 5436088337)) (node (lf 58827831894059) (lf 96764875636784) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965201) (lf 972874287273082912) (lf 7583965201) (lf 7583965201)) (lf 3260685)) (node (node (lf 18143619768341) (lf 8486340038001930223660) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 7231871349203642138632) (lf 97318524526761) (lf 97318524526761)) (node (lf 69825498701911) (lf 972874287944171562) (lf 69825498701911) (lf 69825498701911)) (lf 3293511)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (node (lf 8523341879) (lf 972862191302819852) (lf 8523341879) (lf 8523341879)) (node (lf 1612349146650951718) (lf 1044946177512521798) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 2214830105) (lf 8634058113476532584506) (lf 2214830105) (lf 2214830105)) (node (lf 401441) (lf 7010555458514021908492) (lf 401441) (lf 401441)) (lf 131957033566376)) (node (node (lf 112710479126669) (lf 6715389545532692463640) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811084653856798556166) (lf 128658296356966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 7231979443291280621590) (lf 129207314768067) (lf 129207314768067)) (lf 811059)) (node (node (lf 46731190542357) (lf 123155772080156) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941055082509) (lf 15570214992) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 127557845647392) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 972865490711134356) (lf 9371999926323713490988) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3557072917) (lf 972881982243979272) (lf 3557072917) (lf 3557072917)) (node (lf 122610245099679) (lf 8191210149419573297200) (lf 122610245099679) (lf 122610245099679)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 12080701492) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821505688) (lf 123158993305676) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6778560517) (lf 1071975467966119948) (lf 6778560517) (lf 6778560517)) (lf 69826572574827)) (node (node (lf 385055) (lf 8412670144302153367576) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 855760903269236748) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758972100) (lf 6051252716781923729434) (lf 13758972100) (lf 13758972100)) (lf 1007675)) (node (node (lf 117108525670533) (lf 8633913988392851816488) (lf 117108525670533) (lf 117108525670533)) (node (lf 3288719403) (lf 5534689829625983565832) (lf 3288719403) (lf 3288719403)) (node (lf 999917878962077846) (lf 972881984123027492) (lf 999917878962077846) (lf 999917878962077846)) (lf 3260715)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (node (lf 450601) (lf 1071975467697684488) (lf 450601) (lf 450601)) (node (lf 15101313240) (lf 882809985938522174) (lf 15101313240) (lf 15101313240)) (lf 3440993))) (node (node (node (lf 319495) (lf 1144031962425442390) (lf 319495) (lf 319495)) (node (lf 29140078370853) (lf 9371981933915436531796) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912925767) (lf 6493974571253223391252) (lf 6912925767) (lf 6912925767)) (lf 140203907735759)) (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 118757994176544) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972619) (lf 1044942876024799258) (lf 14966972619) (lf 14966972619)) (lf 3227907)) (node (node (lf 100615582834835) (lf 128654135607336) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 7305631303900850290696) (lf 16040452267) (lf 16040452267)) (node (lf 12765696388194831515674) (lf 7453340380972290916390) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440955)) (node (node (lf 88521223397517) (lf 8412553067204515938358) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466155389082) (lf 1044916486805815308) (lf 104466155389082) (lf 104466155389082)) (node (lf 1603345245796859940) (lf 127557845893182) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3441003))) (node (node (node (lf 1138699) (lf 15704612970) (lf 1138699) (lf 1138699)) (node (lf 99517145063557) (lf 126458467762266) (lf 99517145063557) (lf 99517145063557)) (node (lf 180324605132808) (lf 8191246162823429537812) (lf 180324605132808) (lf 180324605132808)) (lf 202317723713584)) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (node (lf 96218878664867) (lf 118760007491646) (lf 96218878664867) (lf 96218878664867)) (node (lf 5704933443) (lf 7305766425083811184672) (lf 5704933443) (lf 5704933443)) (lf 3244303)) (node (node (lf 1677910025) (lf 112161729380396) (lf 1677910025) (lf 1677910025)) (node (lf 132503030833321) (lf 972868788104249352) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825364418639) (lf 972881984525680682) (lf 69825364418639) (lf 69825364418639)) (lf 3457353)) (node (node (lf 4228112407) (lf 123157516910646) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705567) (lf 6493974566855176880140) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257863) (lf 999917877820375110) (lf 15638257863) (lf 15638257863)) (lf 3252619))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 12819112095) (lf 9371981917422762115126) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866543) (lf 972865489837752332) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 122060286967888) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 6715317487938654404632) (lf 1155211) (lf 1155211)) (node (lf 125906229436549) (lf 125359358771296) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 1071975468502990868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507124957360)) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 127556503167044) (lf 129204361715875) (lf 129204361715875)) (node (lf 1744981) (lf 8781505950983259668512) (lf 1744981) (lf 1744981)) (lf 3162391)) (node (node (lf 84122774184073) (lf 8043744281021662281772) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026328720) (lf 1044928581165465608) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025195735) (lf 1044942877098541098) (lf 123710025195735) (lf 123710025195735)) (lf 3391821))) (node (node (node (lf 1335435) (lf 10201686040) (lf 1335435) (lf 1335435)) (node (lf 6509830161) (lf 9371972912422530613306) (lf 6509830161) (lf 6509830161)) (node (lf 13356277955) (lf 7305766414088694906892) (lf 13356277955) (lf 13356277955)) (lf 13355992209000575549482)) (node (node (lf 6346382602072256233604) (lf 7527091320773662916632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 100616656707747) (lf 139654083887216) (lf 100616656707747) (lf 100616656707747)) (node (lf 8634058124478159274122) (lf 1044939577221431318) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958517)) (node (node (lf 83418980732527781374738436) (lf 131951865233436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390292645) (lf 130856380178542) (lf 97318390292645) (lf 97318390292645)) (node (lf 1540282755446259734) (lf 972868789983297572) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 3522845)) (node (node (lf 50029859676187) (lf 102266661453876) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309031) (lf 882780299124572168) (lf 4228309031) (lf 4228309031)) (node (lf 9371954918371161194654) (lf 972885283463266352) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 12214255627) (lf 11074084997) (lf 11074084997)) (node (lf 2617548835) (lf 131955086458956) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 675621313334919188) (lf 125908377247941) (lf 125908377247941)) (lf 69826438324327)) (node (node (lf 1187975) (lf 9371909843336049639448) (lf 1187975) (lf 1187975)) (node (lf 2751782921) (lf 127552745021452) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 7305631313796454940698) (lf 5436465227) (lf 5436465227)) (lf 1720444884832075838)) (node (node (lf 7822230220957885309074) (lf 116559507521576) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243499) (lf 972858892499451912) (lf 4228243499) (lf 4228243499)) (node (lf 123159866687700) (lf 1044957170347261988) (lf 123159866687700) (lf 123159866687700)) (lf 3522861)) (node (node (lf 8043618172539877081226) (lf 8634103146174271488052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405152774043533336) (lf 6051198665889813790732) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6913040483) (lf 972886383914434622) (lf 6913040483) (lf 6913040483)) (lf 3424613))) (node (node (node (lf 1630343) (lf 1144034161448697946) (lf 1630343) (lf 1630343)) (node (lf 55528357404677) (lf 9372026969911710318676) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023109831) (lf 972865490374623252) (lf 127008023109831) (lf 127008023109831)) (lf 140203773485263)) (node (node (lf 2214731789) (lf 8264898035527627112476) (lf 2214731789) (lf 2214731789)) (node (lf 1044931881915957412) (lf 855777395541000234) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1071978770998051014) (lf 127557845598234) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3178761)) (node (node (lf 118209782145171) (lf 98967589650476) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 6493992579054663139336) (lf 1450033) (lf 1450033)) (node (lf 122060489179290) (lf 1044942876830105638) (lf 122060489179290) (lf 122060489179290)) (lf 3350935)) (node (node (lf 10805813389) (lf 8633995060882726027318) (lf 10805813389) (lf 10805813389)) (node (lf 1482909) (lf 6051225687487578062860) (lf 1482909) (lf 1482909)) (node (lf 127558718357668) (lf 1044943978355015748) (lf 127558718357668) (lf 127558718357668)) (lf 3408241)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 14966579355) (lf 112162668904506) (lf 14966579355) (lf 14966579355)) (node (lf 1144019321196298398) (lf 6494001588452941152268) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 128108608659625) (lf 127558248759390) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1155085) (lf 9371648634557661675544) (lf 1155085) (lf 1155085)) (node (lf 8412526037914533249156) (lf 131956428636256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129206509478091) (lf 972862191973908502) (lf 129206509478091) (lf 129206509478091)) (lf 958563)) (node (node (lf 10134659219) (lf 8412670146501176623132) (lf 10134659219) (lf 10134659219)) (node (lf 8633913991695816810634) (lf 127556637335622) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12544308434414017740820) (lf 891800692518862880) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3293463)) (node (node (lf 119307280507017) (lf 9371927868729675431980) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959857203) (lf 792708306576998408) (lf 3959857203) (lf 3959857203)) (node (lf 123710025162959) (lf 1071950177185169450) (lf 123710025162959) (lf 123710025162959)) (lf 3342673))) (node (node (node (lf 1597603) (lf 1053934681110429736) (lf 1597603) (lf 1597603)) (node (lf 123705863954585) (lf 9371999934020294885434) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 1044939576550342668) (lf 1613893) (lf 1613893)) (lf 15973834954)) (node (node (lf 7527046286980775231620) (lf 7822257240352062128152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617059360931) (lf 666609718919331852) (lf 100617059360931) (lf 100617059360931)) (node (lf 42336231399437) (lf 891795194960723990) (lf 42336231399437) (lf 42336231399437)) (lf 1892567)) (node (node (lf 117108525670547) (lf 94569274638376) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234445) (lf 5682227753418909384712) (lf 11611234445) (lf 11611234445)) (node (lf 14564384967) (lf 972870989006585892) (lf 14564384967) (lf 14564384967)) (lf 3162407)) (node (node (lf 87421711769747) (lf 112162266251316) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 8191246156226359771144) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 8781541988576371720240) (lf 1843297) (lf 1843297)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 119860995244116) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839618) (lf 7010456383720266088468) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 110621361574202983892762670)) (node (node (lf 1302667) (lf 8412724187497681911832) (lf 1302667) (lf 1302667)) (node (lf 3288670217) (lf 855768599447978010) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 972867689800564762) (lf 5302214727) (lf 5302214727)) (lf 17114718399)) (node (node (lf 1237015) (lf 8412724196293774934056) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 7305586267904576503816) (lf 7449600047) (lf 7449600047)) (node (lf 123159866687640) (lf 7305703377987562766374) (lf 123159866687640) (lf 123159866687640)) (lf 3391797)) (node (node (lf 15944730714125) (lf 126455917625396) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909018) (lf 7010429357724455305228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913024067) (lf 972888582937722942) (lf 6913024067) (lf 6913024067)) (lf 3359079))) (node (node (node (lf 92919001325701) (lf 15301640199) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119098552483) (lf 125358687682646) (lf 95119098552483) (lf 95119098552483)) (node (lf 1035945575865442438) (lf 7305766418486741418004) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 7822194192156302082076) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881915941000) (lf 999892583617118250) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 62128917192781) (lf 7010510433512864399392) (lf 62128917192781) (lf 62128917192781)) (lf 3178765)) (node (node (lf 7896026205551489900678) (lf 100067101294636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7583703085) (lf 6272640657369000624136) (lf 7583703085) (lf 7583703085)) (node (lf 53332690034775) (lf 999917875672891430) (lf 53332690034775) (lf 53332690034775)) (lf 3547567)) (node (node (lf 2214846491) (lf 8265096208204882935862) (lf 2214846491) (lf 2214846491)) (node (lf 4228341815) (lf 7231817308207136849932) (lf 4228341815) (lf 4228341815)) (node (lf 1612349146651181126) (lf 999917877686157380) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 7453250294686092181516) (lf 516145) (lf 516145)) (lf 1080992019110461608)) (node (node (lf 80999653353768227677749252) (lf 8264898033328603856920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540153895) (lf 9371999957110039068772) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416439491) (lf 7010501420816051503126) (lf 120410416439491) (lf 120410416439491)) (lf 1007699)) (node (node (lf 1220629) (lf 8412724189696705167388) (lf 1220629) (lf 1220629)) (node (lf 26941055131685) (lf 14496473168) (lf 26941055131685) (lf 26941055131685)) (node (lf 14497259668) (lf 118757993873440) (lf 14497259668) (lf 14497259668)) (lf 3277083)) (node (node (lf 119307817394313) (lf 125355869110316) (lf 119307817394313) (lf 119307817394313)) (node (lf 1482805) (lf 7231979435594699227144) (lf 1482805) (lf 1482805)) (node (lf 140202833862815) (lf 1071984266072408106) (lf 140202833862815) (lf 140202833862815)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 117661435084876) (lf 123705863905425) (lf 123705863905425)) (node (lf 6778626117) (lf 1044946173620207628) (lf 6778626117) (lf 6778626117)) (lf 130857655943338)) (node (node (lf 253963) (lf 8855355973274968883224) (lf 253963) (lf 253963)) (node (lf 8486322024707362447494) (lf 792710508083281932) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1495237412451287052) (lf 999917874599149590) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1040507)) (node (node (lf 99516071190661) (lf 9371765736944066543656) (lf 99516071190661) (lf 99516071190661)) (node (lf 11611185293) (lf 7453115184498247565320) (lf 11611185293) (lf 11611185293)) (node (lf 122609976533143) (lf 972874287541518372) (lf 122609976533143) (lf 122609976533143)) (lf 3309863)) (node (node (lf 120409073885339) (lf 8043744285419708792884) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 127552476282888) (lf 104465886920854) (lf 104465886920854)) (node (lf 1585320401457250336) (lf 1071984266475061296) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 14362402902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8634112170965712289876) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 972862191839690772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192090799)) (node (node (lf 1433735) (lf 9371954879332323426328) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 855771897982861344) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 7231979445490303877146) (lf 7449731143) (lf 7449731143)) (lf 3162371)) (node (node (lf 84023517546408279848181766) (lf 125355600674856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040468655) (lf 972862191034384392) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 8781442903887011250214) (lf 52232909840411) (lf 52232909840411)) (lf 3309881)) (node (node (lf 1279038238836817932) (lf 139650057355316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325083) (lf 666609716033650700) (lf 12819325083) (lf 12819325083)) (node (lf 1603345245797105732) (lf 127556100161598) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3506535))) (node (node (node (lf 756683911430455428) (lf 15435874315) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 125906229436579) (lf 139652339056726) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436399625) (lf 1044939577087213588) (lf 5436399625) (lf 5436399625)) (lf 1974385)) (node (node (lf 5436219409) (lf 8264952078723155656732) (lf 5436219409) (lf 5436219409)) (node (lf 90067113590792198824411146) (lf 96765278289968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487312) (lf 8191147090228696973344) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293453)) (node (node (lf 1677910037) (lf 8633913990591875072044) (lf 1677910037) (lf 1677910037)) (node (lf 132503030849709) (lf 7305658325498614562824) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690001951) (lf 1044931881982099498) (lf 53332690001951) (lf 53332690001951)) (lf 3342663)) (node (node (lf 2080595991) (lf 9371900852629469298742) (lf 2080595991) (lf 2080595991)) (node (lf 8523341871) (lf 6051252709085342334988) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 8781560015069509140550) (lf 16040927463) (lf 16040927463)) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 53328528777241) (lf 119859250413626) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926021586976) (lf 7305703363693911605260) (lf 175926021586976) (lf 175926021586976)) (lf 1925227)) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120682653817520134) (lf 131956831289446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 7305766419586253045782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 679987)) (node (node (lf 46732801155093) (lf 9371954881531346681884) (lf 46732801155093) (lf 46732801155093)) (node (lf 1351106279510458404) (lf 15570264144) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232641372183) (lf 1071975469308297248) (lf 52232641372183) (lf 52232641372183)) (lf 3391773)) (node (node (lf 972861642219094152) (lf 131952938975276) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11363716796102272647188) (lf 8191210127429340741640) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140202699612367) (lf 1044939578966261808) (lf 140202699612367) (lf 140202699612367)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 12080021515) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821505680) (lf 125358016593996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 1071984264059142156) (lf 55531042086981) (lf 55531042086981)) (lf 69826572574823)) (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (node (lf 2751782949) (lf 891789699885613068) (lf 2751782949) (lf 2751782949)) (node (lf 13758972044) (lf 6125039693076896153626) (lf 13758972044) (lf 13758972044)) (lf 25502367860)) (node (node (lf 117110136348821) (lf 102265856147496) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 5682263782215928414216) (lf 3288719399) (lf 3288719399)) (node (lf 123709622509781) (lf 1044939578160955428) (lf 123709622509781) (lf 123709622509781)) (lf 3309867)) (node (node (lf 6862900449933387776138) (lf 8412697181293080428596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 450585) (lf 1044957168468213768) (lf 450585) (lf 450585)) (node (lf 123709958062240) (lf 972885284402790462) (lf 123709958062240) (lf 123709958062240)) (lf 3490145))) (node (node (node (lf 581639) (lf 1008926172627337306) (lf 581639) (lf 581639)) (node (lf 55528357437477) (lf 8855491114249139077204) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 7010483405318030360596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203907735727)) (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 127554087247904) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714443) (lf 1044943975536443418) (lf 16040714443) (lf 16040714443)) (lf 3252619)) (node (node (lf 118207768879251) (lf 131952670539816) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 720650712538939400) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825607806998102042) (lf 855775194034716710) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473723)) (node (node (lf 10805813403) (lf 8486340043499488362550) (lf 10805813403) (lf 10805813403)) (node (lf 1532085) (lf 8781316788803793485836) (lf 1532085) (lf 1532085)) (node (lf 128108474179749) (lf 1071975471321563198) (lf 128108474179749) (lf 128108474179749)) (lf 3457387))) (node (node (node (lf 106507) (lf 16107266160) (lf 106507) (lf 106507)) (node (lf 125906229469349) (lf 128657491050586) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 118757188567060) (lf 1663051) (lf 1663051)) (lf 1657386792661942320)) (node (node (lf 10805715081) (lf 7527091322972686172188) (lf 10805715081) (lf 10805715081)) (node (lf 129204361732267) (lf 999903578733396030) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933395) (lf 855771895499833376) (lf 5704933395) (lf 5704933395)) (lf 3260687)) (node (node (lf 2214797333) (lf 8412670155297269645356) (lf 2214797333) (lf 2214797333)) (node (lf 132503030833297) (lf 1044926382142177288) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364418591) (lf 1044939578563608618) (lf 69825364418591) (lf 69825364418591)) (lf 3490121)) (node (node (lf 6375596055) (lf 8634103147273783115830) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 7010483400919983849484) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15638257831) (lf 127557845958726) (lf 15638257831) (lf 15638257831)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p38297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c718431181160c42235c06708d505a6031816882df018c0b7417180c605c203dc06100f502a604380a8814f021c05340ad810e02b20b6c06302d905ae031816a838302240e041bf811206fa0e2c089038911b6033846c88df019c237446980ce11a272ec42b1cb939360248e4c9c3f019470f4f4d808603e403a4ecf840a018c0c28ece8e8b1fb43a24f4b81f6021c19b80a69e93018c102818b02d11c5e04181f907961c5c0d54f47803e00b4235447180ce11c27a2c2090b593c961628f248e2f1c5c17d4f438ad216a239ec6530da91c5e39e87169e4b03bc7924b8d85862e327a0c3ab0e6d2e361638b8c99370e9c1d48c9a930f15d44c347858ece1e1273bc0471ced05d6084817502a5115e016845680ef018403b4f3f822200c2723c0471c8d3cf61c78e329e77057408a4f39849e0a3239dc73b05f53cde1ae86749e63017479846ff81fe01d2061c6ff01851c2e2808e388dfb0b8c03b46f980b2030c02c86f90dfa20043fe86e70e1601b40a982bb074a0ac279ac0831df13b6e76d80c29d7b0d1475e478190061e02799c08b06a20382251c08d09453cc61d382a286ff0dfc0704edd81863b740aa44a7811a129a797c06506a60382796c4a700460382762cec501851c0e38180c29e57188c244492d8c4624b2794c6f901853c9e75f829c9e4b05f439b47f390121fcc350493387e624ca791c059058200e40364ecd8192036c361864d0cee0e2239bc0591dc61ed439b829b001a00147664ee380b21bb43878ee29db73b6c15047658fc21d92790c31507053b4600980c31da21b6a39fc7b50e7d3c7e1ab86749e3b018c109852d02d51dde3b387769e3701341968f1984a20a2237dc6fb01853c5e1ab86849e2b03f41c14f1381920e0a17bc3cb05ed3c46280856f0ab53ade0328eb69e1f0834786c35508213c2e04182f69e13205c3adc8090eb51cf63f0873c8def1cfc3da86f69de7021c07e83331de53ade1a98eb69e0f205c3d4c8090f511c0638080c29e0b1e943e0881c8f2720243c946c98aea1b22781c39507f60f3a75cc0fb1d713c064c6857913113bfe02280789ddb03e47764efd81fe08e239dc0c31da21cea73ac0471ce93bee12585ed05451cce3fe87328e531ca4374c7fd0dd13be602d80c31dba05623acc8150eb11bc640186f08e931d241b94e338d421afc71987f09def3a5c409c6bf1c66204a372c6e510263a5a77ace250f853b1e3508ec70f853bce02680a69dcf020c02e824b1dce0be43988ef190061cea76dcedb0e653bbe02e8ee69ddb021c02180a69dd71bf406147738ffa1dca370c6e106e53ba626e85ac9dcf092c14e4ee582fa3aea735c0451cd51b7e086874a8db3016c07782cf02fa030c37c86fd0db21b7c373870b1dc701b400181529c8b011c7224ee19dba030a3a5c74b01853b7e3fe870a9dbb1c2c76dc7fd0df91d2e37f8e6902a51b86370874a9d73021c0f28eb88e0f20043834ed980b600e407681791d7701b40618ebb0dcd3b263f087168e5f3b243974ed783ee054a03ac06100e93b56400872e80e70184039471390061c4a3b8c8010ee13b4e06187131da3200c37d4ec59d8a1c020e1c08903853b3e08781688e1b1c343f087349d9b054c0368ecb8e0e3b2640086e69d8f20543f8429381160a4a72dc08d1cb53b1614d8ec38dc21cda760c8170fb720243ed4ebf8e6e030c370870085270d6c187428b8516006c1494ebd84960a6a3a4c0c30e923aee40086f89d73012c0534eb7849e0ac203cc06100f13ad6032835f049e0aca759c81b0fd719f4371c6e30fd53ac62b685c09d5f0074756c02f0511071e04481c6881f13842de440d881e036c2064eab8352074a3a7c8090e9d3aa622e85209d4f085420880df0b553a7635f85b71d3a201a752c5b51d471a9427c87bd0f2a1432750c5b31d3f1e4c74ec8090f753a6e2a08e99826a145a74bc6b70d913a5622e8e008feb1fd43504e938e421e563ff87949d231ebc3e087609d1f1e443d3c8150f4d3a3608183829d1714843c8879d902a1e723a8c7ff0ea13a261ad830a9d0f0d641864e85888e12f2741c49509793a0635b86c50cf6204c40a87e49cff1a9427c850a9cfb006401684509cf70944195830a9cf314dc08a4e7780c2040416e80729ceb018417080789ce7023426d842b094d39c608781429cdf1cbc40087488477033406e823a9cdb019c23586af08d139ae03080ff032201d2734c7e10e19399e2fe846a9ccb034c06c80309cc71a8c2ee8e618d7e1f1c3ff880a9cbf1abc29e806709b611aa72ec06709b611a272dc4dd094d39664cf8e5787c228c272ac0ff040a062c11c4e538d0a1a341ab8e5189ca0382727ca910d5629b227bc4c709ed393607f8061032e01d2725c1930aa1090e06380d5047d08f612180c90479392606d823e9c8f018408082dd00ed391603082e100ed390e08183869c831aa430a4e3f86ae19ca71ec27f0bcd169e033842708d5168e2d380dd0b4538ee1438277006138e635d84831c6f156471ac6bf0f4e38ce40a88049c63094c1854e2f8d76120c31447c590121f12716c31f1c571afc3a287ed101938a635d84830ab9389e3038e1e9c4b20544094e2386de1a02710c6bd072a0fbc1e64e1f84a60d6415c4e1d8d7615bc28085589c2f13ac70b4e1b86de0c7a70cc4ed09e228f270bc45d08f5) (ReplayFast.packedGroup 6 0x2dfa820c4391cc540ee031903aa07f17242ed503d895a12ac5e84f079e0e156a81dc0670a7940e607d8bd69e170c6404b86f71e1540de30382b8a06b0d5420550338f7e202a818c08b06b60382817c109021a2f0a76ec05b1db940b6124831b1e1540ae19e8249062e0be2814c0df019a409e1599025803601da811c20b022605c2810c529203f13842374fff89b63ffa770c1f11dc2055a80ec20d07b60d6c205501b87b63a221c5c0fd01550e161c580cb07093606179863d1b01406671286c4a02f171c2ec501589f21432809c5f120231edc3e1500789f2401a807c575201b1b24805c5b520131efc40e50078d9214343ca8818829b04440df4147829a00640a350058c7a1b1a801c35d1cf5400635187fa9fff10ac2354ffd8bae11663e387dc889f113c00e84589ff71fec37186809ff3013c25d8ff7885211427fac5710b693e9624a8fa49fe71e4c3e285d70d36142a2afc5790abd3fc622385189fdf1e1c3dd4629900a1f3c3144fed84fe0e8a7f5c56d0d890c8e71583229fd31fec3ec862a9fcf12542b44fe5888e17927f1c56d0ac93f862868fdf8f32202a7eec63d0c513f6e3ca875c9fb312542b14fd78e4a202a7eac7930aea3f4e3dd85b29fa310bc28a4fcf836e15927e6c72703ad3f2e27d87ab0f2a14327e4c35b08213f1e21785d686ff0ddc1bf4fc58cbe03827e1c235045a03827e0c42f09793efe3ec87fa9f7b13b425a4fbb8eb21c727dcc3050c613ede30985e29f6b20141c7875907a53ece128830c9f63021403f8d5d89de12d2650c22303a9326e6508c9b075635727d7c4fb0ab91dd602e87750ee63b0c775800905393eb604380fb01c11fc63ea87f087ff0f2c1ff41758946129c21484c2807b00f402d80e71f5a05d438386ee9f5b074404b4fab808602a2650cc9b194116662cc85629f53082c08981be9f4f0ea40a94f97820201247cb4fa58b0e158a7d1c16902e214b40d141db8222080c0ed81be9f43158c0e14ec5810201741a581f91d893e7e1aa83869f3b1ab42054f9b820608e27ccc3e702891cee041834707961cea7cbc2e300ed3e5627d85589f27091c791872f05353e46271846a9f1f13842384f8d842605a27c5c6530c653c9e1a2824b0106017477587010e661cfc7934f8986ae0e0a7c3c3a71d793e162e385da8e5308543944f83820201d27c0c65501c13dfe08781709efb1b8c3f84f7b8bd211aa7bcc04700ed3dde00c80749eeb3da41e64f5f89ca3d7a728c42708d11ca61b18e5084531ca41144f7389c211a27afc6d31ebd3dc61d58ed69edf0e3c1e64f6d896202627b5c53708d13da63ac88049ecf109c29484689ecb00bc2294f638a3e05627b0c7630d413d7e1b186729ebb109c2384f2785363c9c17d4f5b89c6169a7acc6ab08193d5e08781689eab1db435f4f5383ce029a7a8c6d306c6104a7a7ce610bb53d2e75e870d1dad3cae3d287f69e5303e403b4f27874a0f242054f03884e114a77dc18100d91bfe02386fe9def01b47658ed69dcf204c362410b839e042a76dc80b1db31efc2d94ecd8966399e3c6880a902b011c03a45558aaa38ca408c1791dad1c5e02681e71e95042e08587168df3019437c480f89b23b32406c05d1e4d202602e8eda900f1adc77b480380ce399a400c04500e91ffe0f88ed88e2f0d1c38b42f781060bda3fec0851e551fd602f8efa82eb07c40ba46fd80ce1bf23f6c3451dcd1f8e35e8f0280db016403646298d7218a2315c6b90c55189e35c86268c4b1ae4312455f8d76157a2acc6bb0ab1176e35185da835702040d5429b80ba0a6a04dc07f01350be604182f8835b02040d6409780fe025a243c085090d117e02f845e853f017414f42a380ba0a8a14ec05d05390a8602e82a082b3016c0ac415580b605520abc05b02ad054e02d8152890b0214242409980fe02623f0c4ef09650e7e353839e8a231a94288450f8d4a143a286c6a50a190bee04182fa8913021424446c58d6e1b121e6c6bd0799157635d855c8ab71aec2ad43d38d7a0f4a1e8c6bd07a10f3e35e83ce8a171a9428546c78d6e1b1a365c6b70d95177635185dc8baf1a8c2eb45d98d4617623efc7ff0fe91f4e3ff87d28f431ffc3d0477b8ffe1dea3e3c7ff0f8d1f0640488068f0f20243c3474390121d0a38fc8090e3d004e3fe80128e5b1ff4396476f90023ca236bc8010dad1db63b7876c8ec71dbc3b147558ede1d523a3c76f0e8d1c9e3b787268f7f1f043df47af8f821eba3d2c7c10f491e663e087988f1b1f043c6477f8f821dfa392c7c10e491f663f687de8fab1fb43ea478b8fda1e2a3bec7ed0ef91f263f687c88dbb205436e47cf902a1f623dbc8150f9d1d9e3b387b68f1f1d9c3c747b58f6a1f8a3abc7b50ead1ece3f087b28db7200c36d472b90061caa35fc8110d7d202e40786be900f201c35f4805900a1afa3fdc80d0d7d1fe640586be8d431fec35047f78ff21a823f8c7f70d411b763f886a080271b7400946db8db6004a36bc6d700253af602e8ebc9daf043402d8ed69e231aec78846c98d6e1b22743c08b1d0d3a260458e889cf7022c73d449f811a127a057c087015d02ae04380aa9c4f019471342b180ca0ac2250c08d0941129604684a48573019415c42b580ca0ad2159c06505650ade03282b68627022c189430b81160c2a186c08b06190c3e045830e9c63)) (q (ReplayFast.packedGroup 6 0x334186802f094145c6272835d01c13d9e2708f66a2df13bc2d94f538d4e1af43fd4efb9c560c825afc25f202d1cbe1a982b68dd703f45af42b581f63d4a05ac24f056902ce1d5817d058e042401b80b502a602f405982a10e5e01b205ac037058e1c3c7348ec30dd60a8405a8efa9d6f0b4475b516d82de3dfc0d1516b89be0d74316866ea2d3091c15f829aa1e7092c87951678b3615928a0c051029541ce21f903e999745048398ccaa2cb31045a98177168d458e08185c2a2c32a6c54a89c914f628fc53786a70af21c2a89cc47722710e260808388a2472eec8918dfea2bf296c21f8a42a2bb1774860867c9f5703e47d548ef808a043c0c3814491db23b4478843f11dd456e16f83270bbe4566128828ca2af083c0a64485884612ac24251558bf23e42743c2531d0d44de1a583a71011349669282c5226d01ee07f807a9f3b3e74208515389ba15842d45151892618ba336c24f057119ae33580df0cd9404e2e390170c7e404a8a7c04f014d31265a3817d189145360248074a21b04048865103803a11a2396c38d1c651bce2f6910284db1bcc396826ca29713ec2854b39848e2ce28a4c731053540ce81985b8a28f15840e0514587aa39ea8a1c3a5203945060e881cb17e944fe2a28238a27b07fc89dc51f02a944e66f384791bf544de1608d3496bf0cd41c14b5d96b62d7c2398b5ca26b11cc5a8422982f208a40365133863a026a898c2f31c4144be31f85eea25b0fd4363512b844616e2894c0ef058a0cfc3b78edd0dce000c036512788ee31fa892c4751be1448e23b8e08a213092c4064eef868a3bba7c9c2c11f252ece1788e2096730af488444af976612bc59c4d0ba0d217ba684cd0908ee342a890c2291e45346668c84771a25447e1118828a23b179430e4cc78b8e175a5f8cbf1198e073c6014bf183a2072c5f850578d3e14825aac70702a52d0624a862e967f07dc82b4b3187e20f32597cb2f16822cb40e68b3e965f2cbc59881cf16a92cbe0e881cb165d446e13285dc977f13e4754424388ee2efa099c1a1033e04cc1214d259a4a0b2c6a75119857a0b045c84d118446344259ec17b16792d265a48177168131060c1818102fa31020acc2a30e1a056288bce971db33b6440e51158eda207a889c32707050a3e147911187ca0a32795cf2b1d51443e27c8ea90b661e743dc510d85c601ea885cecb02ad442619f880c9e8305f47a0510786260f841865105848e440e1a6829ca20314540a450ff809201e2785c60120b91c6606e80cd031a090237ac4bb05ef10a424f41ab87960c6417b81ab0006003478542f78e323b2439f86f505ee001404b50fd87c6029a87dc55703593c2e19e8f0aa1f307dc0868158a1ef016c0ff8700a1eb06140b550f3868a0a8a878c05308a543be0fe8158a1db12342cc50eb878a0f0c498490f8ff61f6431247618ec21ebc2ad47ad8fb21eb245ec175097d228645088bd1112047c48748bd8236048c45e48a1914223e408e89b2913b0194159802701c1221e44e8095110d43a604a90c6a1cf10e4872c5c90bad438e21b85d6a1c3081c8184ff388723fca284c69b0a12176a801c635200618ba86fc495098143762e385d70966436e3c687ca9fef178c2f080551fed436617f8630a1af025486ac7fb0f1612e2869c63d21a317247fecffd0c49433e0188517025e04b411c50cd8ae21562733ce670fc1432e31d90c98b9a1892863c1d91d26143a22bc01908ad43162a28516a187013c05750c18f8e1fa26abc6231aad348e1d48d22a17f1a941ca83fb19852f96276867a97c3171c3518e3290db0234044856690cf219c5f284ab17c1219e25684af1959217e436885f0aea219a436c56f0af221b285ec4ef1db542ee81985b4a173389436350b7811a022c31a50b58fee42ce3cc850aa163120c70e50af8c721b1a856c6510d0d42ae29f8516a15331640e68bc69f9b3f3435f4d3386360c5c60e4c0998120c6469950a78b921762852c08d0112162c2b350a389061892850c4830ab1427e27d850ca13b172417984830c5542663aa879aa10b150428b5075806a01b2567d099210a213c01280cf02e20344205884910560e540468089159e1d8c1e781a90ad22192567c81f20ea21940d48acea0eb023404490750ad6220c84dc56d1d2d2b3e0448acf0d7a1afa84cc84f07de212284bc7fb0dc619ea84ac7d90ebd424e3f587faa1231fec847c7c90bad42363ec8626a1173efc313467f8ff61b8c33f5075811a02242cd856a9f1702340458f8a99871af47ba4bff810e02245f6cbed20ea317c0e78bfe97db2fb466150898ae2156a843c08d011215a2842c3e7210721241dc884097e707440e58bf2a103023404384bea0ff1b8c3fd507d89f63f8283dcfdf0a1541e635d87c0a0ef194c3454c4f8f8a1f0434a85d897db313c0e88beca0eb072c0e68bcea0e7073c603507186b2094c159506f9d96054a836c353049e0b44159506b809e02aa834c69b0a41419e35b864720cb1f0440b86c69eeb0bcc7ba50639c3a15bc830c7a90f7616d282fc083067a1c0282ec24f05aa0aca82dc5bb0b5541660f1832f015d415e0868edca0ab33ec0e68cd6a0a70d2c1008eeaa0a308341ed81bea09f081c070504d8206412e10480e0a093138c237504786a20c9c822c2510615410e8218b93058e3552821c2c3059e) (q (ReplayFast.packedGroup 6 0xf8c49048f991f225944e685bd152a0f0c3528aa511be1adc2a187f914e61e548d749cd82461a945528a8b0d6e088c4e3c6bf0e4e48fc0e949ab8d6e1afa4b6d1d9073d259635c88f90d4a497c8d589650d7249824b2c6b90d4a11fc3fd87d9153649c4481c6b1152523e647c89d091ff0e041bc80e091f33e8c47ad261139123b64eb8647139d1e261118ca10632107a3a9c3e111da49d43a987890d5a48aa3c4c3e124ea26d43a9c8ed07c61ab43a9878911ea0ee448148f58d5a0f8c4909265077223fa3c4c6a507c623d447d927711f11d4e47686ad07c21e244b2875292d712dc86d85da8ea7048c23f896b13560ee44b680950ea526ae1dc89e692d70ee44ff496587c223b43c486ad08fe1ae4352880b0f1a2594932924292cb25944b5809524cd25ae1dc896a92cb0ee44f247898d5211fc64189ab12ca271c4e6843f012a171c25b92630f11320e4d79265139123b64768a6107c249d447683e11905497631c868aa0e701340574c83936a258e353898324f62952478d25d0ff123b61f18963124a0f841f189630d4a48cc23f86b911da494c25084df24fa24a493f892291db0f841f1896311da1ae423f890b19062482476c6a511e223b49374c83887e1a9440587f919061e343e384b7063641ca4b1c3e124ea0f844b1926b02461a9423f899b148a02543a98a970d6e49a23a9c6a504ca10fc3a984b7073e1e2c34c87faa4d71a9423f8fa3135649ac4b2496387c249d44b15281934249c44cc527f8ff61f64938527d8c1a48f430586890d623ada93cc2572479258e4b183e124f21ae493e8095247e460293ec6a5147e49ee1329218a4f325f49328996a4ef10fc937496387c2258c93ad25324e61282929c02f003a494a939c0df019a137c8de86850c260e0a938c5cd0c8e1892937c5c90d7242424b1c3e112c549b604a84b692c71ae44b185c90d721a943fc87c7135e26a621f85d692c71a9423f89a912c649ae04a926990161e34933c435096d499621f85c90d721a9484852638f8e175a930c6a524bf1fe43e390e6a4bb1f1c871525b8f8e41ca92cc4df01c1495e35f80950e4e076292ac09510161e3425b5253885217942f086130511494622885e4a49f48ac4da5247a48e0e7a926d22711f9492e1dc89fca493487c47e52478d3e143a922c7990a21490e1dc89e8a4830f044a1523f834a159291ec60d0bc548ee0de8564a1bb13ac86e47538ea61d543cc86bf0d2e143a752c5751d4948e67ef8510a46f10fc73f52358aea42ea919c42b09b61282918cdd31b8e11cc6df522f939246544e8522d89be19d2915c3b913e948a61e08950a44f0ee44825225877227ea911c931077a268a910c5011c65487e1e088eaa43b23f44e0921b844615c485d52198d72172490bce610bb148561b1868a921f1ae42e4890ea427063c17248cf8446087446752118d160df430c520f8c2a0b9a906c08d0a2a145c214812f0061482e2bc8558a41315bc85d52078f8e40fa902c579100d480e10f9032a2ef0234018814322ed48061e188d8a3ff04b479d4f3f811a145428b84291e7d47f635189c8a3f7076c2df51f9a37220f2748ce9107a547de10684109fa71ea47e951f58782257a8f9c02b038d47c61e188e2a3cb008c8f251ef8786237a8f6c5110a160e7428451eb8bc2179413d861aa3d31f3c3f251e7845603828f2c0d9094d478e40e86c4a3bb0afc2f851758f321f2a7f4c4df06ba4772315cfe90d1e1a4431587ad0ab93fa64028fe90f4e45d28f0c4290bc1477e12885e2a3bb0c4c01784a6a3b7082c08981c0a3b31a7c28651d7885e17928eac5c70e59474e11181d8a3a33f5c0ec51cf8b8e42427e5cfcb230547367ef850ea39713c48194e359c6a460a8e4c7db238f1f9c33d4a5f8c7e1b1252bca5f0c7e295a8e2c34b1a65296631e864714b1460e27d90cc9f5f142c29084730b653a3e27d8faf1d1e142a68cca5b2306292a5b1cd1916c5470e02a8454a383470454549f3877227ca8e0c57114fd46fe1e0895ca37b137c34551bba2da06828dcc3b910893d567aa841e94bb18ec52e51b786521a2a8dac45d0bdd46ce3ef87dd0c5546c61f98a24a01b15d41f98223201946be21c8e7ea35b10bc26151ab877228028d4c3b91411469e3ec881b0d8d469622582850bc9468e35289b4a34318fc363519f840603828cec44b09853b8602d8ee09fd31ae47f4519b844640ca8ccc7590f71465e21c903ea32b1a8c64151938446074a8c8c6b71ff5463e1ae8686a31b094c1ac831298bb317420b8c5ea317048c1118c66a3130edc35a51878c1a19d28c2c203047d460e3238e9499071ae48c14c7f98ce31fc2d88c82a30717247f44fb58d7a3ed28c0c6a502463f328bfc35d0ce118a635c86289f471adc35c89d2845303b411441ab868206aa7a0c2131f451cee0fc873a9a670b1c7a04c099a66302286ec43721b9414e02e905287ff0d1c1ff4f25867e3c92899c03f226544968928dfea1f707ec87d4f6d81d63db282dc20920b53e9e0fe8fa68abf14042af47fd89a61ff23fac3490fe9456e02a915a890b131c242407b832e01ea8a9c20f22a5451e1079146a1eb081487a503786c240da8bec3f51d2d3d4610a8f508dfb040437e514586b64512794c0431e5138c61ac8e30a2f718442355179894245de2148518a2eb1a6c2ae51738196) (ReplayFast.packedGroup 6 0x3f3c2b281bb1ffa12a40d283c9013641ec4c9409b8d4e1ae43fc880b121e46543e38725069232848c9811702421464217919b207e03ac132902d0dee026a3c4d0c90ea63f3c1f0923b0aca06ec91786a70d721e2448588f304ca1fe43e38437207d1e263a98fcf247615940dd8f3f219217241f0922f08fe1e244c98a3d04ca025421b896a8f131a9c2b281a50d7249ac40587c1121e465435687250ed218e436a83ed0f124a261dc896ea1931d4c7e783e1247615940dd922f08fe43242de8545240143267e789210d4e15940d286b9150e202c40282230e4a1f3c8c981170236145c93a90bb0aea2a6c3549187152618e4864522f834a1ae423f91fd12ce2724944922f1ffb17242e08ffd0b7948be47e89c923fa1ae44e287f9101648bc11187c70e4a074c0ea811706361464217903ea51323f40d28f3f135e2714943c09510161c946504ffd8a8a08e408180fb0d16130c31c842f1ff94a1628a851721e310a487844b790160254392878d096d3cfe94184a1005e008c00e91770a8a3cfa941c0cd24ff170489f85bc896f12dc0eb927d885e045c28c526b8d721a9c40587bf0e4a1fe43e382232326045c08d85170a3210bc8cd85b524d615d493a839d207d49d646c854114dd49ae2758a48a4572a449388a8891430154028c0510a311d4e450875314c1279632391a724e11d4e3a9926513c93b061f0925293cb3b044f286a70d7222843fd83e10f9248ac4c14ec1914229524f2c8a1136923b69388ec1245922863a992650ea6228435486ad11da27443528a95153a282453f85c70d7613ec39648ed8ea623b445083e10b8227944dc51d98872439c859d0b30f95279635c86a513c945b627d910189f229aa4f2c4df0daa0fb48de83670d7e1db42e08217083d23b6476875324c923d61f0927491db23d43a988a111da0f8488086ab13c9440635686a508fe102431c91d88813129c21491e5011a1b54203840901c21a2c07e84c293cb1ab435280df019a037426f91bd0d0a0e0c1f182e3047e151c8b681a1235649ec1e1889e91db1d4c45084a309be1b5447a84a5005a10a400e91bd0d0a23b435680dd0d5605c406680df0d4a49ec1f0838305c6151c4f2819f0482067c8b2889e91db0d9c35680dd0d5605c41f680cd01be1ae41f0838305c6151c47649e587c6052a476c6a51eaa085c0d091010342459446c48a191da22844f25245887e259247bc4390a1523b63a992650ea623dc45083e111da1704352926b09f649cc119927d24f6491408f88d8a4fb1ae44cb927788722592939c8f324f62482935c98d24f629ea476c3e111ee1d4c23f85c11372037c06684df237a1a1435289c907061844476890e9373129c4dc817491ef1d4c47b926587c227c2916c6470d8938d627d896491ef0f84450875308fe499447b922d1c69499e1cd8e32a45b1ae435288050f4e460c1f1891c9c6b11fc352898d24f648b247bc9c10d7238d41f188f6a4cb0f8c4944e358d4a38d292fc3c1129922863a983e113e22282923c7f90ea21f1c4cec39f0d3a1762450c8a10ea60f844e88123133a1adc352907d14fd26763528a81152e267435d82650ff21d443ca8439248d22861f0875313e2228409186b90d4a1d4c92f92458d721a9483e8a7aa45b1ae43528a871c6a29ea4f9c6b924bd272e07d80a693873c5c91649bf89be1a124dcc01d0569228635c86a524be1ae4352875308fe0f843fc88050f2a1e9c4f881c9137e272c27d91830ab2270c2bc89b90b7a150c450850c93e3494c93984a693d749143e547dd8aea1b123a9c7530d5a461c31c926524ce1aac4f986a90d5a0ee423f89f113d6173422e86250fba1f4c2f7526983761592933c9b524cb1d4c9329263a4c62742932d26507c61ab491391870c7211fc09186b90d4a1fe43fd87950fb2189434d850ca4cb1aa48c3863908fe1ae435287fb0fb218942e689cea4c71ab48d45261871a1b72915c265214d476648791aaa30f1b541eb856492c70e0434648f58d7223d247cc5cd0c8e46d23a9c75312c623e4046923b092211fc8ec86a714d21adc53088530ff61f649388a5b0c1a48f42f0844b006209cc8c351d991f226d28c3c3c1128d258e1f088f9136a258c530507b8d4e49ea78bcf170d193ebe309868c9e3f3c7c3464fa38f7e1e943cc8fae938f15d440348f99f4623e41f189c712521adc352847f124a202c3fd87990fb249c4491860d0bc210bc1dc8e7f120a1acc4894faf89f215d47d74fa3938e0f8c47e49c78ea641ec2e085bd11f207242469187245602342a6822f031a085c7d181230772271c43d91d914113e8e3a988f9039241ec24685c1230e16f49158fa313ad48ae2b28543037608e28c3c0cb02061a348c3868a9f473e8c352847f13a226f427c87fb12ca1f6421792710986273c38b923ca3b3038420083b706c23cbc345507ba3b223e4352922b24c21adc23f8a8b0ff61f641dc927113fa2a24641907aa4c3048c1dc8223138e3a9450486b314e548ae548822302462a944e3c6a50d72271a8ecc9d7138a088c4e88fa30d4a11fc3fd90bb0fb215d493889bd0d5e273a83dc6b30c1a48f472e868d1c8e448a641c6b30a8d27fe081838313cf036c11c49658d4a41ea47cc8f912ca27961f18924939b023c192496591f20f844b283e311fa23cc13286b90d4a1fec3e4919692cb)))) (q (q (ReplayFast.packedGroup 6 0x5d42458e5a995313ec9624b4d995a2d3423b8ca8a63b43ac451531b933209944e751f1a3e2275a98cc26504c224ba98bc42708d94c562e486249e5b137c796531385da205417351b58c7646d2988c3c313694b169628804a5c74b8c1924f078af2140478386c4a61f03342d6530d9d8e405a90cc4fb0a02292a714c63b24311eb63d68e28a61712440184ec18d463b02984c3c311a94c1e2208518a60b0154229802f05193c167828522a6071a7c2ad527b822e4c0a8f2d1e524f54c0e217851a9f8f3f1c4e0530184e209f401852ff93ae4bf61dc8a0ca5f7492c4e251a9a352274297cd243135d4bde91289c0a4331a8c3e0880524321f9c3e7867d062e4b9292dc6a30d72496a97ac3bf117d1fde1c687f6a17342e43f252f388fe12fa978c5010af23c1c74b4f2d811a3cb2977c6a5100d1f7e1c687dea5db15b440352eb8efe1f2a805d00b1d2d4ba62b78520a5cf13bc8195115a22a107a4c3c571130d23062b885751181469e8d392e491230f0c1dc83c111214b962e48626a5c71d1c3e652e188722a328e3cff3238d42363fd85c9211917c62e6863b052e17c296fc7ad0c494b767f784b2a4b7496c3fc52db8f3a201296cc6a324314b5e27684b2a5ab03342d552d38d72202a3b5c6e30ed54b4622e8dfea57f4afc2d952cf88fe12f233fc36f0cfd4b3626e84a2a5970db433e4fc188fe3f02964d0bb258f1064403509386de424a962c7a70ab53f567ea8e7e9d4310d42758ea122951eae3d592c38f2a452a960c57514bd4afe3df87eea57b10d44b252bb8c7a44b295cc48321954ade1b7867ca56b1edc3f252b38d6e1ae455252b189ba1282957c4351cfd4ab635c87c0a557106485d52a984a24582953c4fb09064a9621a84eb0a1612cc3c58796a54710d454652a189063a3a94fc01b005e114294ec04905d12a0635c8a80a11313ec844529b8c260a042f3519d84e61792050c0a123394a66278836d1ff54a5e1b6831ea2ef0ee48bb52958782226268cc54714d23464530529389ba16aa945c4f912c94a1e0b583b6a503173431d8626a4f7228c1df89a2a4e714549458518936f15d42b889b6a4cb153c28a5263a046066290dc0cd0b49482e6808dd30b62376a675cceb083634da8f2c3b9078622aa8eac4f11c4546fe35d86b914fd45de1e08934a2c30d44186501981be16927e9c56f1fa6387236fc05b0dbd3a0631f8e809f9b120c4764e358af21b125b1c4e308d12ad6280920a95031adc35d8a80951b1aec71a4a3b812a2ad24e9c45d225d26e635b899189d6435a48dc429094923d631f857520311d4e29087a10f5512de02580a681371d4c25b89b90136274447a809b096e1a9c48d86a90d5a1aac5398a7f152a2a7450485010d76475248dc09b096e0f8c55286a70d6e29fc492921b151523ee11185b491eb499425bc753096e15940dd8fcf013646542e085bd0a8a08e406581030d1a1a2c2fb92630ce912de04d89d10ea63f3c04d88fb096e1ab447a83e10d5215940d28a95148a2494545899b153a28241328ffd0b8e0e344b58720896f0f843a9809b1f9e15940d288fb0d4e11fc25b8a45154a24944cd86b7250d12de5468a3b1236264435b84b691f7026c931809b0ea63f3c246916111f60f844e8842f154a1adc54a899b1377099473148fb8ea6026c7e7923b0aca2a2c28c85150986012c0a18541032a064c72e8fcd13a623ec4dd82230aea2d8a7e6c5190986023c08b81a5154a1adc3538fcd1249458622383e10dee1464261804b014e032c07e86750d12184c78f50dd86f20b92816c2af08020eda78fd1bf13a13b06132902c93e30874601470b9e3e1a12204c3530d0d026e3a9809b1372026c23f8409094a1c2c35489f1135e27144e78ec121ba27224f8c09b08121c2c35684a507c2494c8d586a724f64a22385c09b08121294214847f13e227044d789c513ae15c447689cf0dee47f4357870b13793f1e1e188ca93e30f841f1809b08121d4c2529253005e128c06f86a70852007401684df019a479435c847f0d0a1fec34591770a2a1f641c185410c22458493d92808813026c35c847f081227044e28fc707c227c48fe88050f4e387490ec6ab13793f1e1f08409138a026c35c83e313ae27c48fe921c8813026c7e383e307c227c423f86ad23561a9c35c890f0f8218e43b484090daa46f41f6836724e649ec4c98223083d3f1e1f18fc6a51704d42a74fc78ea64a2c1f0847f0d4e243c31c86b90ff21f1c2e48fc70a32130c948c68b251f012c07e80a6a5170f84945528d8af215c4536528b8d4e026c35c89f114f62a6c543921b12414a0e357854ea4e30fd4403526b844642ea917c6130bc148ae27585b293730f8c1f085c11372465606e9282a05b1fe44b5c7510f8e0e7c93e85da8137026c4b588f49ffb0254650496b81361d4c2b281a51f9e11fc22385190dee045c81688fd139e0f842e6896b138a464c39187d924e218947fe89d6a05b1d4c04d83e10d4e111c37b8fcf0d7211fc81689230b9a20143e792710c4a3ff4494502d888e14644b586a7022e15940d286b908fe40b48c3cfd7232540b635386f70d723efc81650c98c26179a816ca890b9a18949158ffd8c72461a79fc2730bc525ae2e087899d72130a37bc60d0bc104861ce832481371d4c7e783e1247615940dd922f0d4e43243c4927308fe) (ReplayFast.packedGroup 6 0x4cae09a85189eeb0e3c7ba46f587c61bd278dca3d14a24a8c53c46f587ce02742f2809d0dee1bd40f39223264a0fa4043804d05123c6c017824f26c217042e290eb0a864c3c05584bd1cb61374318932b0b594c3e064930ea6ef18e431853619e364cfc8d181e30e2e17042b685870ad211fc9b086310c724ce4834c6b70d8a205c40c87a126ee4dfc1e0937d1296256c22e9068a6ff26f45df89cea6fb0f041c7894b09f21fca9bdc95b0782273a9bcc92f0782259a905d20b100d468e35391a2a4172ee41f99101241625929bbca1b177e28a237ac3e7013a3ca491185e503d21c5c37a5293a52615a29aeca1b13124d744de53758d4a1434969c79925a54dce1b186749b1711746c5537189c211aa4bac97513414dbe28f8b3ea6db28cc1f78a0ca6d718bc31a8251264536ce24884bc9b5312743174da59a36376c20d8db2971f2e3c6d284751b514d9e0da936726d34ac42b45101a43244029b3c5630aca12840da8e64a6cb48648808a4ea6c706c42b25361a67e3c7c9afd36107824d7a9b0c8ed12b54d7e47689cea69746f4251505987e6283a04ec3e301393c56328862e993725442758942813b027430683e91e2924b65068aa514922a142418c9a813b24b418a809d1e2b1a3478b8f149b9f288c2ba8a1a930f1a949ac409d925a0c54027809d01fa02ac1c184bb088e036c06f83e703c607a415a934b1e52488c37acc8320b102761f3809c82c71f3c313409d925a0c540b1809d1ff212ec83580fb1b9d0276496831502c61a2c02781e303d20ad42e084e5013a18d433a80db130d027649683150b8a1704272804f1e52021c9a1835d004200bc37a8451013a03842c98213131706642a64937926e0fbc4a046f5805641c422390ab0a8a41ac78e88cd2311058e496831502c612ec83580cd0dea488c18a906b019a0324359898a82c7058c911493387ea24ca7a0cf4103314d0e1888977a64618ba0b1c92d062a058c223906b0192033407d88cd12ee1acc914933f0ac64d0c67b535d871e330a9a3c77b1031058e496831502c638c431a934706be104406e86750d154d1e496831502c638c42ef842f267e1adc3598547268e2ee44b284f926b726f49a7c3c11295346668c8a68a68f366c69e83171af92ee61f98a1682c7177c4968315009e3ca40438163119a02ac2218c83264a2ee412a8031076643ac094819e97733f249a38207034243aa466c0cb019210420b1c5df125a0c540278f29010e4d3c0b18443013a1acc236933f24520edc992935b17720954018815d021e044c0b285690482168c4664bb9861e036c06f85ab1772158c9a1535b810e18bc32a865701c20584875535987e6419a68cd2b3251629da0b1c92d269e0c54027842f1e5241ac22880cb01f600bc213830b0c6a4d4499f86b721d6058c0d18d19022e4d5e3529238a50f1acc943534f8a8e058c2a84e03934e0bcc4e84975954a0bcc519492d87d225d407e838306ae24b434242439c06090c705492d87d2013c4ba80fd015612ec1c183510c6a0d541ab80df01b6111c2ef83e703c60ad4496934b8b82261e91186b326a524b625d8f291e86159c99f922324521acc4c38547125a38424bac9750d194c8e31a865706153c6631a8f190bc525d61f489751ff212ec83580c9019a03ec1f386f524461acc4c58dcf8b8a1514875498b8b56078c2b2497587ce4d3c4c585df07d2013c04393571fca110c91189750d160ad42e085c50d6613942a6867526460d8412a4975a4464cfc79492290d163e440f1934b0ace26342b88c83177124b64ba83f31a7a373c5ce8d7d059a24b2992c06501ae4c929abc98b07d241ac9aad3510d1525de35985aa92eb25d43238976a6a715a42d653518196033433a534f93160fa4187835d0d15262e2ef83e9009e3ca4043862f0c6a195432b9071061600844c58fe5013a0f9c07081e9056a488c359934f0b824cae394932aa69f151c82cc1a321d526562c985c0931f264c2b8898c93170c2c017802b20e2013c794906b08a2032407d841107ce41640f492230d664a1c0d185690a8a168c67b898b130e264a4c5c995131e15bc4c55323a69a4d3c33a80dd1cca0574991534f81ae0d8c9a08030a69b0d84159534b89ca3d0c06d8674a2530174894534989d616e21e8c3f31d2e3c241e8534786b608442085345945a191c5145229a45227129a1c5711c0f15d45354bb99bfa2ee423b8e06a68305741db533f93ae0f044b0533d835e04a411581eaa63b14042bc8ea8825f00c40978516a417285c21a8a0e9f6b10d45344d9d8772278a0b1c163076d340e3538fb499eb388450b4ceb943e38844fd4c7f80ea0b924dbc9c10af226f2466d20b18fe33ac67b839d136d232620b841919e9230e1f983cc91670fbc45948c1918223242bc88c2918f23342b788c699ef33dc20b841d1a0533de6ce841919ed4a5619f8f92a1d74c748759294a6774cec1de83bf11314cee45583c512694bd697a89f4a673251c1e089b4a66f0fd41f989e2a66b285c50f8a0f1d42288a999c3f3079a3c24365533193f627a44fa8ea113f9479e10485aa846308c48f3532f840e1042996c24103d54cae10983b68e77092c39d532987e64682993c4ed1ff54c862759320a64b018c06a932388220eda990c4351bd5488e8bb9222a63f27541b88930995b0134055448b897e)) (q (ReplayFast.packedGroup 6 0x1eae35383c3116223749ac88de8deb03e41f1809d0c263cfc00a93bf0e3224b474d853f0efe04ba0f0cea10bc503e604e8613002a1c649df8f3f03c20f8c49680f9210e1eaa07cc09d0c2600540f08f3f0dea03e435891e48eff209c1e1884081f30f8c1888e9b0d62168c97f8e07266e1dfc40340ab81f202aa496d32523f11bd604e8613002a078479f83e306221bd434683790bc239949dd477f8d4e0be45774719888a178237ac015013a184c8f28e9b0b4604d499a81e11f6a0f8c20691f9277e3cfc3bf868d07020de416e82d101564eec93180d301ba433c38c86f48eff3edc04e46f5925a381c9bf41e1813a00549df86131e7e17842f181e10dea0f8c9b59325241a34bc24d86b30a264e740da85ab02ca045237ac015013a078484386130bc211142f193bf1e7e47e48f2812f07c600c409a8e9b26d64e740da849b20b616ac0f580c90155078630985e307c63a8200ac09d0c261bd437b923d0d620a047fb8f15002a0f8c8f282330d5e1dfc2b4868d03c2078c16e92628eff1a3454091e5046610348d1838105ba0b4405593b126ba06242e0856d241624b200ac451084e00a400a86af0a8e47941f1840d0efe1a2432c865b046223223bfc5471e351bd604e86130dea0f8c9e1932527821dfc34686131e7e380c2f081df1cfa34bc2b448c99192366c20e8d009c07184c79f838106f202ac2f092411cfa34bc0f0477f813a184c346809d0c261bd41f193c30bc21acc979809d0c261bd41f191f327864f042f1838106f2178422880291cfa10bc05582dd264a468c9d892a5022e06249dc83ed1502380c3e09239102e1dfc36352f38a9a4bca9e1c6f523ca4ec42a186b48deb027430986f50d1906ae07481aa8deb027430986f50bc24f0422884270bc63c6e16e91228deb027430985e1013a4f0c1f185472782184c79f8e7d002a34bc641852b0ac6380c37a8f1aa787027430983e323e54f0604e86130502178a9dfc44d2535498e93181eaa77b47dc1db4e65813a0de430980dd08224edc06c8445089a034c732812f277a1acc2a753bd82ba4ee29ddc6750d094ee61db82d10bc54ede13993b5854e09529d9c07505d54dfe99b8aff100d4d7e72682eaa6bb08cc0f581a30332150c811534789f6143a00ac01500461142979d3b106f2184c2e2822d0822178c1168e7d05a24a1a920c1eb011249040f552a5846606640f581612482071a452c3f3114949060d880e10b121702880d10112c947ce7fb91f2a35b0854208518380e2041204ec3e9013941a613a85e28293014c0a44e07a51a381c53c47aba6ce00c23bfca5b0c8e298204ec7ab07ce02743bf84470a3204d4875477f813a43ac9d3809d267e43ac74d8135245230841f1877f1d9b10bc28c477f8d6e3b3435383c11016256c4a5877f1c2d3b364e789bd134e15d470b83f3268e3a5a756c4eb1a5715d476d409d813a1eae1f386b1244502761f3809c8143330c539409da346488c99f809d0f560f8c9928ead097e028423f90eb267208cc2e285c10a8615b49af90691e3e18e43428d2b0d153ab63d5933f0d6e468c87593392762150c610880b0f323ab41e092af13793ab6957894a984349044d747aba346488c99f809d24524ce461087ab07c63c7c75692f326bd1eae25f847f092a369c8d687aa9b4f497c4e047ab8f56460a610d229267e1adc8d1922318420f8c78f880b0f821efc40b8da71d5b15d43598a1b07e64d726d3d22d0b6613ac5214c21a67248a4911933f013a4dfc9bc83e323e611fc359854718423ab41e0836b135e10d46d34ead9296250c27c92a498431adc2178ead1d9a3dd460583f31d1230829d8c2330b8907860f08568a75f195c9cb868a863f0bcc18f53ad8b0e15929d5c48313c94d2e251938726954ea69c391bca74f04d486253a588ba29da9d1c447098534ae25f848f092a42dc1f383e31e264e5c3418fc30c6234ac2e085c5061607ac2d6802b0a860522517c6bd0d7228ba510c6bb0d7a288299ac4450a314cc632886309f6b494c2524ecd934e283c27586a71d993a867da90471d414c8e718939ea3e74dac9914d75877a25ba695c4950c621a2c1a88f1323e60c2a60cc4eb2065304e2f28053183130266048d7118260c746954d2f811a4cd2610cd3d1b360c746154c19a6624942605cc0b1aea308418d8d369817302c18b831d1831302e60583191a5d25a61fa83f312d14e8606280d107054e7e30586af1cb94e760da8564a7370d441875399a4a612829c3c0df270d4e5e1a883570c614e568238630a6ff0f8c1f3937f2646178c929868324a218c400d939386a20c2a9c8c2f307994e261128d1a9c07380c9c4538f841605aa78cc5e31e3201542f050ad8c1a42b2789c0db1e253ab602a8ead08a14e36466938b86aa0e0a7c4d3511f114e265348a8d15094e1e06683829edb01047b6538584a20c42750d36b1d424e0e32a91bd0c5d3126624818102ee2d4a9c0c20b022605a29bfd04726d618c43418ff6a6fb08340e35335885200c2998c4290bc94c8e31793231eeb006c01792508deb1adc8d186f52662263c4e08a1f1eea29fa998d37d0ae24cd41fd9330a6fb287c1fd89faa6c3037c1854fb58c6218d432a8ea1a4a6127a701cfb51491263e2b888068deb25f44c68983131e3a8217cce0312cd07a631182f8813b1bd404e81e90a31) (q (ReplayFast.packedGroup 6 0x1152a0ac3cb109d504e7ff84bea61714542a78519027204d49f8812d2615504601693d18ad24f442b1540f891a16242b1540d84ea3f92a05d0710c615026247862ea80f091c160829ea80b12e486d85dc9d8f3b1c2eb5403a3562722a00c22f0b2616fa4cac09b0ac5047e488811f11f9197e32f868691af048c4e748c7932a1a12460c8c1118e235a9ffc38f05e60f4a9fec6b707f641929fdc6610c614fe62948e5ca7ef095c70d53f58d4649ba9f9c51727e315a48ab85629ecb006c7b253ef809602ba9f6c27b0bc54fae2768680a7d3111c28a499589ca26529f3c6130d094f9627284dd0c5d47fe0de91fe9e0b13e436485751e0902ae2a2851a8087010c05553e380a61452745ce7f09f23a2a9f0c3fb072a0f32850c5012141355631e8626998b04442b24be983a2072c5f44c63a2fe238a630c35d0625316e62d82bf0592355262dcd39058634a2315c6b90c55300635287c097df2fbc0e781cb18012fbe5f781d11989314e6298bd2989b31345e44c5797b2315c0e68c6698a331440e68c6098a7318c0e68c52989b31340e68c5aa26700b40b8426d807e0c741369132a7af00e49eb4b5382f6060c5a953df8052114a9eec51303414f6e1838630a7b3137417b53d7859601b2622c47718894f560df8d5b8032356a9e9c395079d4f4610781bea79f084c0b74b3d82fe085c6208b3c9ab700b42294c95874e325248cc3ab1ab5222e48c822511154f36129835905614e3e089938e9ce3011473853cb82de05b40648f76a793136c2158470923f002c008880c911f223c48f821d11ad223e1128223111d4f1e21492b0a78b136426685b2a787136432753c18b1615929d9c10f02d94ec61b082b6a71316242de537f8ade16d29aec05505214cf613f85e2a593137424f50c189da10dc33d90c10bad1fc63f885ee829313e40a452a58d6e4192931c2f11edd480e32a8630a3931f5440d51c79a2615928dcc60f0bc545fe8d08ef5202d42361ca8ca107de1c743ac83ce9f5b47243124f6380aa34ba74ec6a3211935be35e92029adb28141dc89ce9a27080c0df41dd83ba080c0df801f1f5932de30085a685130a241ef8e88996703fc2e24c7d8c5e0c3a5d7c1ff1ec524b6316917e8ef3194c343470589de3a72093c6530c61042627891c681b31e4c3bc4037907a4d748dc851d24c632dc2a38d6f24c646e406c851d01aa16ac434806700c6018401b8d13044a447c99e8824806f141c032926300ce03648dc851d01aa16ac6b78d6d00c632cc0308baf196e22040638241047e064c0b981c918fa47e449680370212049c1db8fcf0e0a0fb443187071ee24bc26b7d1b923f21ac422e8874996f036428e80d50b56220443480c700ce019403192c91bfa35bc65b8853254a20743df88fb10523a6441282412711498e93191b9907a215c35991b8a4c721a428e883d24c64d7635691b8a67b04d40cc532d83523c42979c38f079d356e1d48d5aa593019c03280631ade32dc6fe92a51f462072952ce970d8a0eb42f688450d6221d294dc4751bd9498e440857510ad490609185108dbb1af41c786dca473035c06a806500c60f7c906c3b70d5a1042905c6530c5d47f63c98e7e87ff07e41ff4f2587563c92052c0a509813fa63168fe8a26703a48994a218d6e2882517c6b7145d460e35391fca1eb043c87a472d8d4e1cb2407c34f101d1d2e02d874aa24303b48904b3f81022cfa892c6a30f81313e3518c4ea19f014c73e81449f8b08746414fc3827643127dac05308a13c6e03880e09d43165c2e04e938d7a1f02732c36f083d380e32e8fc49a3312342b14c8389f604742868e931d5526561ab904c835f162c2e0414992ca10bc2f0412981960334338409d81b60374338401587ce0fa400a809d0c260f8c2f0892d088e0274309801502924204346838119061bd479f8443006204a44ca854c8253184c3468381046604a42e08e53035e056c08a4c838b7a17141168e52932b1a341c08f170d0a42044ca858f09be17040f384be932b3f0c4ca80e08293027400a86130f560522540c087011a13020a4c3e3125a027430981490bc126de8928bba90bf3ffc25e41e183c2032c1bc807505dd078615c93b307020b9a0a4c09d0c263cfc00a86f503c2110c0a485510bc6217c9ce81b50ad212348f286b30d6216ac23680c9102a448a42fc09d0c2607842a891e523e21acc2d18e071c1d217635991e4829300c40a48089010e0314067932c83c3005404e86130f560f8c496809d0c2607842f04689811202340678f4310d907861f1809d0c2607843448089011a15a406980cf0b5226dc64186b31c1e217c703885c936f220c43e884f1092215485f88388d130274309801508860f8c79f81e10dea00c43448129085e26dc0f18a810a8e34620f1c1e3097d346679d85a3081a346470393371bb52bbe2b892c88d1306d42b48ff9091a3c5c3444a818252057c08a49bf86c21a1a4dbc9bf094d078600a809d0c2607843d5c4470bc11bd6225929a83c3027400a83e30c263cfc2f085e308964dac7fc848f03c224b4344c08d1a5e4cf407082310702460a0f0c37901f3195c344401587d202743098f3f002a4efc38c80f907c624b40f0908700624e742c6868d0702394a0f0c09d01f200549d391e523e21bd435883e30c2607843d589b71382273c4e88fcd135d) (ReplayFast.packedGroup 6 0x440e06e80c9220601da813d10d17b939a6734902705762f74300905d97a60324a158bd108e62f5a813c2bb0192036c8134e6981b62cb45ee85ff20ba39a22ffc5ff17b94dbe06d9483056543e60c18bc5040a203e0be8bc08df3135c26c84d317a62f6c9fc8bd48ae7203c5e640b1857602c41038bc50df205e407bc573165902c65e780f7179e0aec59690f90102000400380b11786080c5e2817900da1b9c3838fa6a1f32cb40be8b2d179e0d3ca3c8bc5040608245e18bdb09b243e401c8bc705a204340778bcca1f308245ed84d9069e0aec02d81ed1d7603bc39c503d85b22f7237cc20d178602042b98b2d28861be481e90f88df308545ed84d9041a2f0c040902f03da037406d8b2d01da510c9b786f917a5510e1a18738a04b0e9406480db05624f3415b824f17962f1c0418349286640f48128b2ca8670ea45e7481190222f0aa14c41b179d43e61278bc6821b043404081ed07521d2a87bceb70806411a37cc081167e1be428e803b1ca22f4281ec207042a2f14a148bdaa04b0aa4812502b80ee2cb2814d48304a62f2c1278bc70a3a00bc01380211eee2f4c28f8bdb17b2139439486d3068e416c0824f7789c611c27a4c34917be0cf45e69483068d39a61668bc69c9b11dc5e9478f8b4e51ba39ccbdd05b22f32386c07b286515ce16b943889ef1cd43998e691dd6001c0a9448587522f0207bc2d70ae501ee5ee84f701fe01ec5e482db28fa007403b407b81ee2f3c5ec870d00f503de07b84848e1b0b8c2b9c4171799121624284f7a8862f4a242c06101fe43845e58e45178e51641718bcd068a091c15d8295040e3d2414d87311de240ac30f87350f663ddc5ef862317aa3ffc72e842b0c1e52342428e4d0092145c22a44859cba39cc2a9851d1ffe17a42158e990a322f043868bc328962f6c72f81ff032e15442d7858081ef03dc5e482db0c0240a207bc4db09c2131403080ff040e3ddc5ef80f728b62f3207bc34d01fe39145e38247052a01745ea808517b62f5c16180f70cf243dc5e8903d1e920a6c39887390e661e043c78eeb090a15cc27b50f7978e091c14a80ff229a062c7a48bc105363b0c87b4f7786c64554271802901c13d261d280ff17920eac5e08f4903163dda737c41b178919361e581ac88cb2f7c33c84cd01ee17a419d80df0a3a11945e0805b03fa05645e483591796417c3da864d0d8652220acc1fd00b60eb40048eeb1df21ccc00682a28013001c004815886e719e407b833b06be0d6c5e48bcb289e514c5e38eef1cde0dca232c46528611c36151870d21f152365ef84d709b22f4ca44cbdb0a522f623ffc1f103e60ebe5e083af179d0926124834505820a721a3cbd72916038c0808b2d02062f14a448bc90106032ca488bd3291a0acc15c82bb0ffe0d1ca49c3b1179d5246080948fa86e2cb2a46c02f019a11aaa45c4c70992132c5ea8bd317b614d49e4548983e20d14699548782e605e40b48bc0a90b51ac5e254838bf62f72a40cd33179151fe30f8312a8fb1804814846aa8f7018408080e0a8f310645e75477a8de2f5aa3ac21700d20412a39c083068e3baaa38ce5128df11e45e84f1d9e3a2f62a36c41917893c760c68f1ca87711cca1d8bd0a87b51545e28473287951aea2a9038a8d34094066802f08d6519e3008bdca8cb50e45e25463849e0b4c1595461a8aa2f5aa2fc2db17b9510ea2d9443179951761e48414a8b70b8ca2cc07b17b144368868bcca887510c5eb5457849e0a3aa2ac47708e62cb45ec8e4d17a1510ea21847716590dce18b82bd06e5108e211942b17a144260419108a8a70af4a28cbc717ae513e5ee8477165a391407f9432a89b13245eb544b8ac239caa24c33f101a2ce41258bc7228a2f2aa23c5f917b9511620b8bcea88711cc5e88bd91c9a50caa20c211288205bc2968bd8a88350dc596943f831e2f62a1ecbd117ba50ee7cb9439883a2f32a1bc47717ad50d672382bf178d50ce20e8bc4a86311a474cc53117b1324e1ea83e91d112ed628b8e9902992ea65da8ba908ee37aa5dac47308ea2ed250ec6b9143928ae45c83c3135d281e1ca8cc2940728ac1f78a0693bf280c1f78a2693bb0fd41f989dc92e30fd41f989de92d325a44b883ef12f522ce45988a4915b50c415b48a5914a22b25b0cb6102fa324a9b6d33726d950c633682ee943b1aec35e8a1ca85f457c549542d80a6052aa15c04900ed50a626c87fe9a5310a422a4b7f9a520b345bf48e7845e16fa442c885044a08744734885912e088c4424a198b521a2407049f793ee0fbc50c4f078a02148207cd39701f131060d48f0696930f5c4664b3d98822cf45a44bab88ee11cc5d554279b821064686542588aa10a425f542384463aaaa10c2232691507e1ca83ef1985507613f91b8a837033c062823e90971af435c884aa83313bc2dc52df812a048c0ec4ccb90161c940e94c1789f604742864beb85e60234043808b0112025460b8beb090606a44254c579996315a854c44715013c2624192df0ab11a26069868899834b6c290490f8d46243a65ec2f327c23c248964163863e0bcc0b1874098b3025425c4c538eb238825fecbfd039e3302625d0a918952fde5fb8cbd039e31625fcc1cf17f12e065c0883497e32fc46294c09810e022c6044b8187822102202c08b011210141ee4b6f96de188c5c054178a26))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd45ea873b220e396c5e585530c991cd601683ff0ee61cd45e9871b02262f0c040801303f20cec5e4805d0eca1c0c3c2842511261b3433a48938162187c24485530d9a14e42d6477387fe1c6c0898bc30102004c0fc833b1792017401687650e061e142648ec9020e00ac5ed877317aa155c87d83cb1796441c30f8489084a14ea3b9cbc30e761d9e2b284a68e77017430f862d0e762f2a3b2c76517b6135429dcbd30a763dda3b2c735289a2f4a39ac5371eed13261ff871b02262f0c0fc833b179201740408013005a030c39a8bdb17ae13242638bd317aa14dc30193c88e6b13545e986031f210ffe1ff871b81ea2f5a324c61f220e2f2a1ffcbdf02262f0c0fc833b1792017404080130c921c6c3808eeb1d861dcc1ff851d1d322f4c2f6845f00223cc21ffc1131786020400981f906762f2402e871b0e021ed4761802d0e6a2f6c1ff85ed08da2f4a1ffc6c306762f24009802b2786187c8838bcb21e60e941ff473586762f2402e81131786020400981f90e361c04761802d1f1e2f4c2f683a7226e45a4a2982c7178e2f347238b2c8e37044c26c84d709a62f6c5e98bd51cf24f22324cbdf06762f2402e81130bd21abc35486b107fe192438ac4cd17ad192630f85e917be2f0c0fc808100261c0406187b51d92193c3618bdb27ca07e408380b10b5a154c1f981ac87ff044c5e1833b1792004c015910717960e9c0fc83ed00ba020417883cb21e60f744f087350e661d94775864907fd160ea2a8bc486770ed401580f3857203cc3048bd281e700ac15c8605056203cca4742118912082e1e4947e81e7116c03d820b28c9004e19d80f317be00ac009821129060ae2108c0f317be004ca418013067600ac159903d179a0d04a4940f3869e2f3c009833b005602c407982b90d52104a079c34f179e0ec400940bb97ae02e60798bd280272f241a58345179e2f2c1ea8bc9067e2f3405880250676004ca3d8b2d06962f3c5eb834517960d345ef802d00560c4c2058fc90d6619847bb8e4c80272f241a58bcf067602c40098411068a2f2c1a583d5179d004e1a68bdf09be2f542718bd3084a13945ed8bd7068a2f2c19f8bcd06962f3c06080bd017602e419d810700561b04333830d06260c9c1e483db178e2f0c123855721f61c5438d80130ece00e42c18b2d0b62084239cc739101f14bc5ec4739805e11b237ecbc50162053c0f88fa702a606645e783a508160f7c8f2458183fa1ba402d80f528e62f2c37380070ede0d2c1a08bc9179a160459686fd207a41c2387c41902062f1237ec6071c99160616b948320e113460fe805b01ea0004001803902a62f1c76f906d08ee2f4c3038bdf099a0d3c77541f380ba092c04180f5058e0e9c7628ebd17861ccc829947317b607cc0fe8bc51782044c78e442b89c602c41ab947b002e1bf45ee420b85c60b5c30541e9869207a20aac07b28762f12076d467179102c60768b2d00f62f140588bdb042a51e2058c0ed165a2f5c07a80f717a602c45e481ed01ba0324265820b02e6205403a8bc7003a11ac2f481551672409a105c0ed165a01ec5e2820b11262f02105cbd7099603b4596807b178a03d407b8bd301622f2406e842b041a2f3c1a583ad041617a42378fff0a3a2f540428ee0885702c45e480ed165a10ac19f8bcd1c8e2f1c1238bc317ae01ec5e285b1099603dc5e981ed01ba0eac7b882bf0e1e1c447618767053e17a42378fff0a3a2f542ab858088572f0c040902f17ae132c07a80b1179207b41d5874a81db2f5c07a80f717a602c45e480dd08f22f645e88bdd0b4e39447b385e90bf214742988bdb17be2f0407690f9069a056459f8bcf041a2f0a105c0b117922f5c07a815503da0d2c07b8bd3075a0564404851d0576440a0aacbd701ea03dc5e980b117920374042808101722f545e1842b041608345e08bcf02b2147423440f581e203d40aa421180f62f1207bcbd701e711dca1e8b2c81db13545e984d909a22f7c5ea842b22a902c605880ed178a01ec102880f165903b607680f7030602c607690250e0e41bc5e682d701622f3ca368205090a2392077c0f301de05565e2807b165902c681287070e7203b40f68211041a41745e0902f17a602c40aa8bdf205240da837c41d082e2f141038bcea0bb07b4108820d042a2f04817913b17b5409607686e7204a517c596502581da2f7416c82d5179a2f1c734c0ef27ad1ce6076873910230b545ee473981da2f1c408873891cb08141018bc11dae2f0a408c8e5165a00e41d28e6901de01b43738707288a081c108820d178a20445e04aaf80f65192556c46f17a52396a2f80ed81da08145e28893842251e2076c0ed17ba417406d94690ae71804159423182fa2cb2086c17b178903b65e08b2d021a2f040768bd8821b05f45e28207179e08245ed82031786036c11882b305624dbc2f483a517be3b5c26c834f0e1e04343da80ef0ae508c65e28207179e080c5e18e6901ba036c06a80cf155a2abc1298bcb07ba0f2c449823123a22392076cb2d1cd203b40bc902517be4dbc1278bc7007201b4373870728f207b41069029205e0552812cb2d02f203b473481ed0df240948378001000600e43a58bc706860d24a3c8bcd21ee2f2a837c1791cd2409407681ed221a01b4003906ea21b43e402c8e6903da03b48128ef71d762f0c1a7820d179d) (ReplayFast.packedGroup 6 0x384354930e836703cc5e4800917b606b45e180ed17a602c406f81b3010602145e58bd506ba15845ef85ad0bda1aa443b41b383662f3406580f3179200445e0805b0026041c00c8eeb0e961ccc0b9820b17be0d745e58ebd05760b140398b2c841703b45e980130bda514c15041b381e62f240768bd300222f0402d801306ae0d445ef8bcb0bda020c75f90f281e703cc1a98bcd06be2f3c737800b80f6002c59640f380162cb4015945f05621ac4159400b80162f5a02ec4e50da6416a005c0ed1c99002602e800b074a00ac0048bc906be03ca005c009179201741af8011178207fc0768bd30a3e004c083802b175e1c443bb871b1df2002c22f85e907620ae202ec71b179e03b45e9810700222f0402e8baf0e221ddc76f8009179207fc28f805b002600ac77c947300162f2c22f83590bd20cec15c8bdf0d661ab4361885a8013082c0768bd303662f7c2f68011178207fc28f8013020e1c6c0048ef8836708c45e68011178207fc0768bd30a3e06b45e18013020e02c41ab871b06763b7477c83a702e60e941d68bc5179e040c20581b304710cee0d68bc3005a00ac041808517960cec5ea43a78e3600445e081ff01da2f4c28f8013020e104a118c011178207fc0768bd30a3e004c08380ef04622cb403d8bc507fe2f7c1d3841382f63b721d3c02b010602145e58bd5074e18b463043ff81de00445e081ff01da2f4c28f80130bda514c0f743a7835a2f0c1ed9428846303bc118433b89be18b418981bd094d08c60088bc1002608460ff8d3283df1dd448f845e835b00440d2811481db07bc0d680ec841700441d58bc0835b00445e083ab035907ee1638bc883df00b423581ad074a00445e0802b01be0ae41d58bc8835b06b42708bdb00222f0426281ff17ae03d4083801309b62f54042874b02e6033400c8075046106b60168e6c818732dc5ee405d890a004601680c317be082c29d801101862f7c1ab8bcd06c22f241618363179e0d745e58f870022030c5ef8361179201740898bc306c62f3c1ae8bcb0796092c1ab8bcd01de07bc06f80810026041c01687310e663bc43898eeb05f606b4267861f03f5082e061873517bd030e00880c3179a0d541a88353179e2f2c5e4820b0e6208442f483a721e5084610587310022030c5e6835317920d545e78351179608445e983a70fe9084600880df1e8d082e0898bc30022030c5e68355179e0d445e583cb06a62f2412581ef01be004c083802d1de21c4c17d81ad0c3e188c0fdc553094e2f52061c01101862f241af944481870044065801901860aec162902a818707bc00880df02262f0c0408013005a030c5ed84d903f62f4c7bd80ef22122f2c1ad9137179d07ee07785ed16725142061c71500ba03bc0f7801102262f0c0408013005a1c0476180c3179e07bc0898bc30102004406f802d1ed62f4c2f691368187037c1ad8bcb04961bcc0618bd283df004406f8113178600b40fd81ef17b62f1403d8b2d0186059ea1b8bd2818714dc0614011842200445e9802d2861030e5ee85fd08e100460b38bd508262f7c2118025003e02c410880e101c60ffc5e7833b179201740898bc30102004c083802d0bda135ca358bc503de030c380864910121dd44068ec90f6a2f6c3b383a50022187c22f864f0af21b04a2e81ac82cf104c5ef8423004a007c058821101c2038c1ff8bcf06762f2402e81131786020400981070056134c0b386c1082a2f4c2f6946b178a07bc06187010c92442476487b517b62f2c87d820b0c9d1056108802d08d2059c360841317be134c012801f0162084407080e306762f2402e811317860204009851d1cf22f6c0fd855701861ecc2c2416788262f7c2698025003e02c410880e101c60ffc5e7833b179201740898bc30102004c08386cf17a613240b38e79082a2f6c1e481fb1da643ea264c6cf17a6104c5ef84d308fe108c012801f0162084407080e307fe2f3c19d8bc902262f0c0098107005a11c42f484c926a62f6a367c41317be0cec5e485ed0d9d104e05883ff08262f3a367c423004a007c058821101c2038c1ff8bcf06762f240898bc30026041c26784c917b619240f794848c93020440483a52881132602e808103f6202406183a51d9210541e490fa884708440168bdd0846200c5e94423804a02c4108833b1792514c5e6947b0c99104e36783b30825084619d8bc90c9208442648bd28423192415d833b17921c6c1088bcb098a033402e81131786020400984e109b6138c5ed8bd517be07ec2ab87030f0a1ff4211864d858e2cb2324c33b17921c6c1088bcb098a0ffc5e78113178602c407b8bd309c2136c2718bdb17aa2f7c0fd86231e4d1326a298bcd058e50d4596421182262f0c10881fb03de2f6c5e284e128c22f4a108c0190422136c5e98bd7019a11dc596943f00e908460898bc30102004c262833b179201740618ec90e061e1410880cd07fe2f3c083801900562f543178313079243ec5ed84e117a62f5c23b8b2d2882057403a4211898a041c01584e309ca137c5e98bdb17aa155c87d842504210ffe19d8bc900ba044c5e180810026041c01581f907fe1c6c2648ec90c9a131427184e509be1c0c5e98bdb17aa1e142ab90fb084a0f2c32484888c9b0ffc32687358bee2f72326c4c91d920ffc38d8113178607e419d8bc9020e00b401587650ee6)) (q (ReplayFast.packedGroup 6 0x1645e781fd00022f340818bd7178a05e40038bc9075a3e4c5ee80ef178d001e0008bcd00b62cb400985ff003d000605c805b165a000416582c501e62f1c1278bc88003004c071805b165a016403d8bc1179e07f40008eeb0e663b7c3b786e7017203340038bd101862f241d6880901ea2f5c2f4800d08ee43bc5e9851d1eb9030e05c805b165a030c01c8bc701db093c00980cb10220ac2061c07b17822f3c0fe805b165a016400980e300023b92003c05b165a00ec076400181722f3c03d8bc10026031c02d8b2d0012020c0428001000e2f2c5ea80c3178e09447b18bd101e603b4373870702fa3e9a07ac3ad053503ce00980cb00b62cb415d82c505622f22076c01301c6016c5968009016211e4036903902b1030e5e7805b165a01ec5e0817d00b62cb4003807b178207f400980e3075203da05ccbcf01da2f2405c80f317a200240418bcb04a602145ea8013018e3d8c5e3805b01ea041400980cd28d6030a07bc1531d964f5a07ac07b1782004c02d8b2d0206007c5e282ad02f20664166882281e7016c596847917ad02e603d8bc103fa016c59683a501721b645e640c381862f4a077c0ef1dd61d2c399800d08f20a8c5e884770bd2169c5e940ef97ae016c596808304022f2a076c07b052a0eda03dcbd700f6016c5968bd90a62393203dc0ed00b62cb403d8bd3002611dc81c9475178903b603d8bd32922004a05cc70f002501ee00980cd00b62cb472894768027002405880f717a601ec05c84e117b607d40ff8bc51782041c00940b9820e2f5c07b8bd300b651c4596407b97ae016c596946f01ee2f4c21380f51796022c5eb80f717a6019c03d80b1017211ac81880e108d22f3c1ae8464817303b407b8bd300b62cb403d80b917920b1407784db17aa0214083846d0bd203cca248bce820f03dc4078bd281eb2f5c07680f717a601ec05c8bc9067e016c59682c501de0164058824b2212417c2f4873f0f6a11e45e884271ffe3e442358bd517be037c311867905f6192c1f98f27179d03ce076807b01722f2419f805b165a0b140778059001202c44068809000a0e941d68ebb020e2f02076cbd901da1be45ef80f717a614a4a23904881db2f6c2658bd6817706340b540b981720d7c5e7841700f502e65eb8bdd017201ec077805b165a016400480b10c023c2c0358bc717b600e416584cb01762f7c39c834305720e940798bd91ffe2f5404286d9035a3aea05dc6010162138c0aa407b979a2f7405d807b17920d4c30080ec80f7016c59682c717ae2f3405d8067021a016c59680b100f62f1c1058bcb1dde1cc477881e901ea2f5404680e106ae0d545ef8bcf099a07ca07ac07b178e082c5e58bcd021a3bbc3988ef103d203d45eb80bb00ce2f7402d8b2d016211fc26381f3179e0d54070882d0bf218dc5ef8623105d07a612580f5179a02ec06f84db09c62f545ef8f2103d1082e5eb8bcd17ba016c5968201a2b651ba03dcbd7179a02ec033810d00b62cb4058807a81eb2f5c5e680bb00ce04345ee805b165a02c415d82df05b22f1c5e4807b80f61b9c76a8249220a2f2c5ef84e31e6501ee02d8b2d01ea00240588f2302e605f403d8bd883df0d4488941b380b61932086c05b165a059c5eb805b165a04345e485e901ea06cc27084e317b62f7c1a6847917a2109c2368bd90a6208445e041b380b62cb42f4878e835b05cc03dc07b17810566a438bc482ab019c070802908d504365eb85e901720d4c076410782e605a202dc05b17b901ee298816a80b701ec5e2805b05c650e202dcaaf00f62f145eb80f5020e2f040f8805b020204345ef84cd1c8e01dc0bd8bc7003a05545e9947d17920eac1a684f722d105560aa8bd6821b2f5c03d8bc508560432083c10717ad0436a1d8bd2820f041c74c870d179a3e5c5e8847317a5041e00480b1287e05aa079c1ff04020eba076cbdd05b21ce42b9406ba0422f6202ec2cd17ba2f1c2fd906c803f040c5e28183003e40f4397401fa0da2f1c01c8103178a2f5c02c80e30ffe0b345ee806d05b21ba4838948b179651cc1a383ae802705ac0c68bd880230d54746400b99264142004c0ed17a651345eb806b00122f7c19d871b003e00445e08013020e04345e281f1082500260048bdb00d61c6c00f80ed17a600445e08013020e006401280b100ba2f345eb80f30576002c5e281f108ee2cb4a3d810109ba01cc5ea8173010a3b72086c0ed28aa2f4a079cbd701da2f4c0798bc90bda1c6c00f80111782004c0f781f10b0501760768bd301e62f242f6871b003e00445e0801328a601740f7406b803e03cc5e480ed17a600445e080130e3601ac5ef85ed02b22f3c1aa8bcd06e62f5a035c01f01e62f240088bc10026041c1b1835d179e2f2c0fe83ad1e69007e38d80ed17a600445e0801f00bb07c4a308bc4803f00445e080f317920eac0358bcf00222f045ec851d00122f6c00981070366007c5ef833b00ba04343a5406b81da2f4c0088bc10a3a03cc5e483ad0366007c5ef833b08ba00445e08013020e1d2c0b9805b1dd61ccc0798bc910120a8c1238bdd178e01ac73a8b2c803f06cc0798bc901da2f4c0088bc100b6004c08385ed003e3bac3a588090e6605cca2982a3179a091c5e38bd708ee39dc596401f81da2f4c0798bc90bda00245ed81ad1786007c01280b1010a21dc5ea84dd0ac2) (q (ReplayFast.packedGroup 6 0x1dae9d6858723f51d960d28fe28e970fcc979474991b20f0c4e4473f8a0215e4290473b87f63a5a39cc4831fa51cde280875321411cd67038a848e6704b409c80308e5f1244a08471380561c4a0d5c1f9035509a6030826885f70d4c17d40bb840a02ea38dc1871ce1079626f892c8153079405447158d4a42d2389c01926cd1c4635c8e288e1f1a9c3ef470d8b4249a2059cc710166328a383c4270a3102ce0598d5e8dfb0d4c82646f9809e10a425d84528de7083481846e98ac2396a36cc35d0c5a3eca076cba901da3792367c3d71e1d1b2e35e8f548c8304ec8424559a59e15621b4c3690c8219f2361d2eb1c2d1a862e3923722ea26a232fc575222d078e0f185688c9f13c42dc464d88723a2a2f6c5750bd9192e2b891168c9318fc24246258a8e2322079c20901e5181e22e8e8a8bff1a947f045fd8d4a41f22facf7f0a2d17b61fd88068b6306a49624583882e1faa0acc6a502b1160611985c08ae708340e1453b8d46171c4784537809e0ad2294d1750bad13fe7ef92ae89fb111c37b44f789f214843d291e289b703f424544d58b8e17ba22fc09f091503b60768df885330dbc31f8eb314bd07fe09181d282af275403fc3b91415016602c8a9f0c8e2a8a02cc63d0c7e2a7201acaa1154e18ec552400f81ca00d403686e70e0e1dc403f805903fe135489e851f1d76003c0ab829908bd13662d0856289a3025471583248997198431744c98c264fb2263c5c714be472489744c58c6a18bc1ae8672890b42e433d4469918e1a32232c053282d10ae184825488470e3c1cf4415835208741f78eab1f764f4a209c4830f5a18921b9c63f06e50ffe35e83950fe50f6e13287c50e9e26721e7c43923d90ebe8578630875b10e49ab43a787e61b221b9ceb30d950d6629693ce86a3171c350434d8ade3b6a1a5c49527e214621a4c49527e100ee02d85e521be0944026832d00750d1e2fd93b0868b1e743db8d0a86873a5c40b875b0f524c0c1e7417989ba05e21a0c1bf038a083c2b1433f974e12b45d2433b90ce32aa191c01b00560512114c0cb13cd07c60f88228863b03ec05643059dea439217dc2d7056509a607f90e0844f0bcc940421b8c4e42541e641098d4e13c421c8ff30212398c4b290331ff61eec9e2825b04d213f427f822704360da476842b79fae3aaa0e0c111038102a607d804b01510a8e99b8a0c854315c4830855a853b381c548429b89d64b749a4424b96fe0b1c15f8b6c849300bc185831106ba4542123c6a90c3108ee0158019051908c6023807884234b8c2ec420b86f2197a100c6511f7107ee32b8f8083e7112428c41e9826e0e8a0d9c3df082106b619c83e11fd212fa0bcc429094d059e1b78e650ed619f20b1c4ed212d056608e8fe082ab00b400e8142821b0234032836124b1041e04684dd2095001e0038c23181a0c5c60d40f781ee311c0c08b5081ef05dc0be8b4481eb4f642de40f3847616aa077c45d0be903b65d484791759038e5588ab323a1030e03f833d06321d22060c345221102fe5a98b60817b06941e5856908fe279205cc613267902de04a8322816318ec33d40838a9e145a03dc2150b5501ae182863480bb00c4184805b892a18d201dc0a701963a0c1864039a60e00c2019c6bb0d4a32a200fce070d89004e31d85cd02c5003613d91b880170d8c8274009914a0fd44594007800e35dc18d8d38800f0c7418c8d30800b19ac33984df0c69000e25d906a800301ec5e0801f2866007c1d2800d1792001c03d8bc100b62cb40028bc502f2000400980e3019600240018eb7178e00e47a4806d17961b9c1298707001640bc37e400380b60014001401f80b600140098105001a2f24000801300b62cb400f803317960d243028bde806700ec5e7800d1792001c03d8bc100b62cb40028bc502f2004c071800904a6002c5e18ef7006600e45e382d1064e0a2201dc01317ae00345e4800700f62f0402d8b2d000a2f140bc8001018202f4071834f09a22f7c03686e70b022d52006c00700f62f0402d8b2d000a2f140bc8001017a004c07180cb001202c419f834d06960d145e68bd717be2f3c5e583ab1dc63b0c0068bc307b6414482381c9178e44841f494070b620c3c2f48bdb0822194c7af400d80f62f041d58001068a2f2c009833f179a001c02d8b2d000a2f140bc80e31dee00ec01c8bd1178e456c5ee400780b62cb40fd800100b62cb40038bcf06820d3c5e6805d17bd0016009903900b62cb40818bcd1c9a00041a08bcf067a2f2c1a18bdf067e2f241d88e26800704140094001800202fc03d8bc10026038c02d8b2d17ae5204a268bd3099613345ed8bdf0c0e01aa000c001000a2f24001800787620aec00980cb00b62cb415b8bdd0c02059a001c07b1782016c596817d000e00040028bc9001a01ec5e0801301c6016c59680591d76000c01c874b178e0e94076400d8012020c0408bcb1786094c005400580b62cb403d8bc102fa06cc000800d000a001e009807b178207c45e2903903fe2f6c02d8b2d08f22f44a2a8bd31ece2f62002c007179a06cc03d8bc10026038c066805b165a01647758ebb22521ccc002851d053a11742f48aac801b01ec5e0801301c6016c5968083010202dc5e58bc322861cda003c07b1782004c071805b165a040c5e281f11a65000603d8bc10026038c066805b165a) (ReplayFast.packedGroup 6 0x171c871474d87d2245405e806910520f8448383e511fa045c02983b9120a156c5d7874d0846229412b812d27a234bc5d9c3032769156e1f9855a975f1d6471292f3034a4f042b2909b125102f61f483e511fa489c1f4892507d20d2c48583e511fa0f8448386b112461ab42e6838f12520fcc32389e504361b1c2418817122a1d6c05e874a975301c4172434b80d20f941f488a50a8a23f41e088eb077224141a5892100da244c5d486b112461454220861508da4b425d4c3e9105220ac036891306fa16f4346868b0b8a15b43088639045e08dc49181fb1c061174492892909aa472491647fd8a8a4fa2034c7fd00d20d2e1a5877584f63f921a5c3e907ca4922034c3e907ca23f490f83e907ca23f41f089070d7a1a9c35f83e912421ff448e83e511fa0f84483838f0d7a1a9c03689130ec601a4493877506fa248c2e38b53122a2ea4979924d034a0d2c7f3842f124a2ac48724ba9920e0fbc1f9855b12092d4e280856f1e552ac622e87c30f6e497426a406987d20f84483891d07ca23f435386bd00d2472a330c3e907c2241c2e489250d5a19843188bb312091ff61f4891d12161ff449083e900da244c1f0890707ca23f435386bd0f82205c1d3892915621aa44914ab187d20f8448388618d7a14ea3fec3e9121601a448e83e511fa0f8448386bd0d4e4b9c49383e907ca23f408fc4c9243d01a608f80688eeb0fa41f288fd243e18440ffc37d0d19047e1f4891d07c2241c35e83e511fa1a9c0368913100a389420c86c90d5224a2084c00d243d01a61f4891d07ca23f41f08907071e1af4353806d1226248c1dc83c1083224144758069122a14042b78ea91e561e842e387bd124248ac13d810880d30fa4036891308ba2474112888d042e0f9447e86a7105220ac1f0890703fe047c490834b085e49bc49284951fce4fc40d28fa903324bcc034875d0ef611f21a5c51906964fc4492847f13ca156e3568928823f01b41f0811e83ff0fa448e83e1120e1af41f288fd121614ec490827b0bca07fc2b185690ada0694915919925e507fe23f827b07c20fa448386bd07ca23f4353842f1cce3edc493411f888e503498541099fca242a036c3e90ab601b41dc86b3120901b6036855b02121acc9254109823e156c5d4925f023e0f845d48a1f0ab62ac4091822303fe04243ba8a3883ff095c13d87fd087229ea084cab1023e0f845d48a1f0d7a21840ff80810446156c5a98a8309e204242dc8a7b0f7617943c9842f24812d4e5588ba90ab6048c111811f06fa3edc53d843924821e6c39381d9011e2d4a5d4c1ff0ab60f840d48ba88e43048c84f41ff87c2047c2ad82231562048c0ff87210f2a1aac84f8a1f0ede2a12558c11f0ab60f945d786b3156206a497b4ab19562045c3b783b90d5628325d7c55b07c22ea61dc86b313c52e9e2e384390e292e960d488c696ff1a8c749455b823e0f941f483e111fa27044d381a916fe156c1f283e900da2dfc47e8b611389156e3d4855b0d223a4a5bfc3e5023e270403689c50ae21aac4eb4b618f7623ea5abc4fb0d7a3f825aac32f066e17947fc863496a706b43454b5184f617925a2c47f09952cfe07f8f789673005c9ef4b2d89e2466a1a1c57106852ac68f29085249d2abe0d487e2955b29a4091892893cf1ebc40e8e9693c30fbc3b049df810e0ce24eec41106ab0d5490a471d97fe20aa372c3f31d561b9438e480d8c7a425a0a5c02d003a052a332c6650c5d1d860d484fb0a0f1d849e9434383520d0a036c6b3023e0fa41f283e125ee01b441681a9249907f61dc88fc80db20342a183e113523d6408f83e90386336403683310a0d01b6406854307c2047c1f489a903863d6466c806d17ea0cd4283406d901a150c1f089a91eb2047c1f481c319b2333c1f28ce124460aec97b85bd0ada17140b9851d01d600fc019924f215606440c28b57191e01b41d481fd221526a62a19400933b09bc13c80308357073c0d548e5881a2322451ce7d285921760729074901b0f9442e4507882e334a08fc50707ca20342a1885c8237228c08f811d023626d2451c8bf111a048c451480d901e141a3b5c53f0ed642aa283c8e50a0e0f841f486ab0d6610341f292ff25f6479435b8541210a14549f88139085211fc40692f9133a4cdc2758af8933b0f9497c842f2446399c0ab84c908a5239635983e10d560f948d192ff0d6e267492789a9100e15b42b281a513ba202c39288e5044607fa4eec3e507c20fa497f86b72346489c47249a987ca0f8499b92fe933b0f9435992fa925b269c1e188b0923f4c244e248f19ac21fb46bf48e59346275c4d387e39ed21f8a463c3ef27a520361f2924f23ca203491148b3a3ea2752452c8fd07862232449c9570782272242dcf4d21fe130a417ca89151648b4548482d9b3a269a407c5870b79200e4018562901b43b41f483e10e5e421c1f28541210a203428a876b1006008413784bb0b361674407833904a60bf478d82e490470b648c683389023356c9e8480f86ea0dec50c480da10e1504842876b006e1cca404ca8f0446249a401c5651f52397a3ffce1f05720d8431847fd8a22426421147f5878224fa3f5c7590e951f7e84c839e8f6b13ac88b47b3a75a161c3c7cd130b811dde2f18ff720051dd621a84eb0b723a7c92047739f5215923b8c9dd13bd1dbe8c98fbb0e95)))) (q (q (ReplayFast.packedGroup 6 0xb9c0248f829c5303f40564bc1812a301a010c0211781022601080888dfb008437e499d80422672399c0210e651bce01086f288d3008423448ff804223fa083c021020d07ee01081fa9c4f00847b1400b8042002a01cc021007128660108a189c0700847014d2f804234ba097c021025d37ee01093009ba300847994d65804241326b0c02120610dfe010837e8e5300843944d5d8042394a699c0211c75038601080e0806300840184b618ada2d82698c2df0d15348e11187bb26fd343e2c58fd89a17194c5a04cf98e7a1ab42b2901d024d32c62c5873d0d5a049c80e93c0992f171c9864c95872a1724179821a8acf3e842b34c938b1616f260bd0b30bad2eb608b83a288bf0084840859706fe1a2c329845f1c052dce0fe8b73014d03ee2de85c5091603ec15a81fd16e7007472d4b5f8352305c599cfdb27a524664028a8d0f4e10bc2ac485790ae429a440c74510f7386c43ac2f10c6121a67e0931490c72d7c12f836b10af324c3e648539aba045c10b808f03d521362e3922087b3125431a83d91fcd0176220844900b921161ec8568907b02bc861804b0a3120de05790c3009a1792418c3d5024d017601084531fce06f402e48299d4623ea412c23f23751e6e17893768ebb162c2df474f8f0a1222313c69d0c4d1d3635d8e368dcb110428a4529821e05aa19fc33f166511960a18516848311d46b241338b9a46d2078c75d192a325a06bc4f90bfd035627d8158818f11d468740b38872171c29491ae80cf18ec95b40658aa6127a031c63b13a1018631c92b6806f1aec3fc40238b8e423a010c06100ce00dc01080d701aa031c42283bd10620f7c205884d07de24645b9847508ee1d34078802308ba215c2a1886907ce447c11f8cfe80470194031802310ea183c23280b281e301940318cf91939018691c8020806f008491c806300c2019c01b81a080cf21141df8824806f085c01b802100c601840cf8233022e04ec033903b0ada161c2c883df1052218c44086e51099019e08b802110ae20a442984f90a1a0f943c8879b106e1d6439381d90742211406b80d507be102c42683ef1c420c6c69e40378042018c030813301aa031c0318061048202fc4124021907a47e435680610042018c1e188250342067c08b806523f20edc1d286b10d6621d442b845d1102085c1e183ed00ce01940308bad1ad600dc74b88171032207c3a787a10eda37e482b841f01e24a541cf403780c6019c65880651ad601845d688810ada15fc2bc8f2510c636ac36785648043018c03291f9076e0fb401086ad264a1ac43598037107a0f0c412888110ea215c2a2845d10a6342c80a87911c4a1e7474b86c70e7e15b431c864710c621ec7dc8565203618c2685c06300c2045c0918199046620a248cc06700ca018c48c4cf98756356248cc919193d2dce032806300c22dcc1d58b4a96cf0b0c5b34b5b82f62d6a670c5cd04351d3603280630e9a358266cc43919a713e438a42cb85962df260dcc1b1949333e35191ce996f10dc04a84eb28092ede04a84eb086e12e25d5cbab176e4a6c6fd4c8d99a20eac6464bb1806a378a5d5d13917562ec265ac6bb1cc532ae23f88ec9953117470245f18be24ad433e4ca781fe065ca15851a9897378c6e886231afd116622c931497cf2f9c6254c65994e073c0e68c64994f00040e58c0497ef381c99f40898112467a5f3cbf703a2072c5f34c938e8e0c7a5e1c5e308a91b7e6f88dff08e63822169cbc317d90ac6023824f05a601dc06594630d620ac2040c0810dbd323e0d492f08367033c0d94c6199f2308c0e68cd498bb0dac1b8899e988f1a8c3528a549837376c28f8dc697ff27e41de894a97fb070c08a4bf5805a451a5f1ca01077a255a5efca0b07de28c2433c8eb077a241219dc86706762f8c2588cb497bb257c1b7892e8413171410485bc97b719942624bd98b9a18ec7844bd7a28250b42f24bd580d6137c7dc4bd381ba127a5e8c071046e04125e7c8e1078627525e6c6b70d7a28ca5e5c54f25092f261818630978f05f40bb8b42978b310c0c08b4a978710641f6841717fa31725e0c08b22e11d761d58d22856301dc06582b08e9b0eac6534661837216742b2441384ca45fa01ac05900690d2e34684bf01fa07f625f914f0979047e28081098352104a05ec37d0c221a1a034c3e90696248c08f8921021202f44858069122210e433085c9124a3c54328849503fa2454961875c8cc30fa408f892100d2244421c806d122613e41f288fd07c2241c1c786bd0e290d2e1f4811f124201b41a58912823f0f941f488fd023e042223dc6830c61036673f80d908f5156e1a287b90b6504261f48069122201b448984f907c2241c35e855b12ca0fa4034891107ca23f421c81091241156e1f48069122201b448984f907ca23f41f08907071e1af44918be112424a2c21791ea869701a448884f907ca23f41f08907071e1af45f040bd87d201a4488806d12260f8448386bd07ca23f435384fe80d30fa405e806907ca14542a288a483fb0f841f4890707ca23f42e48661124a24a431883f324c502f61f483e511fa487c1f483e1120e1af41f288fd0d4e20143ac83e900d20d2c3a68553178207f448280bd07ca23f41f08907071e18d4178855b07992f069ec919505ed07f61f483e503f91d361f283e900d21d3486288a4975f) (q (ReplayFast.packedGroup 6 0x7f2160cbe7058226fa5cccb9908e62e6a65ccd1d02f632e265ac8cb196a23626b7ca01120a27f45058d6f13c5234e2fd82e4916f11dc619474f8e9e1c0a45ac8b711a613b445a46379cba18da89ace5d209218ba88cd203093d3c069e683470c61354e50e8aa5152a24945168d5314fd355e53d857914dd2e2678089a096b72314465857911c52d3e5ae8b5b02f644d45a7424184820b0c6ab8b8b171e11cc5c44d538d462aba45bc4eb09e222da6a5c5e51a5e18d231bd0490c6d34de70c8a4714ca4c845474d27a2b218c25b5c0050c610b2e1ae830a858b0b2c88c8b6b058a34da165cd530596349a5c8c05308a92e0e16182c717052dbe5b782cf1a952df65be82c3058e2e425becb7d059e354a89bd049085944be530843514892dd6623880b14e629845458fa3154909061208b748ec324945308a2d0ec229fa894ca6125664d5a5ddcdf1177611e4704511d805a00740a24d698d4a4b9a690c32725512e562e6863b0fe12e364c1911d132d2dee16782cd058e34825bacb7516f5116622c90a696eb2dd42398b7697072e345ca86231705355e1638241848211e423b8d62848309046b44d4b9a96355c6a84caf88de03b25bccb8908e62e2a5b7cb6f16f12d360be8caf16992d6e5ad8b4c995f11e423a8cae988b06040be8c44a21313c48844e05929611744ad4df58daa1ad26c6ce051bea188c6c6512194ea2a0c2bc8aa68cf3384c6da86791c1135be27886a31add0546525815113e9447e4a18483129928563db879092ff2854179897ea23b10e44f590e695bb244445f8a51043e2b748e55113918a29b410f8912a21b0bcc4c1510b92422894500876114f5027604e84e50b55442695f8680a20f0d5c3375105a04210b2881c6a50ff61f2421c85d70d36259287dc4ed21ed43e6276843501b143de21a90f388ba0362877c8ff1f5d43b625e84a71cb63e1a870c5bd097a082477448698f8a1f6c43490e4a0d7122c2de4b31a0d610a42b442f585ea2cc286fc4f10d7a3fea86cc4170cf93ae675c85c4a16b105c18f50af82763fc284dc4ef1c452dce2a08514901f150c2e2880f0b7a08dc5b9848aa13306a4747509586fe1a2a3c4c7890b891d9647d87652325424647f868aa11f18f45f2508b8e323e0a83ec6131eba0d2c342868d09be23fc253822f1efd41d62e48fd10bad136e26d8d5ca0df3d7469985e2a0d74da42b25063885e4fd2830c2571fc9179e88e85e6935b13ac4d6505f9cb6026a1ffc5cd07fd417627880b0a0a70d4c15c505184fe4322827c16f279e08142e0504d8b9a245a825c45d1b1940f635392ac8dbb1a9c36e445f8b16117a81dc6b913a11c4e01687128b631af42d8434d8d72422a15bc6bd056d03a635d834c818703a4061428984a20a2274ec6b91d390d463518350a0730b64a0549178d4e4982467c60f0f55172e21985cb0bad22264678889044a245a81bc4ed1c4540c66e58ba108ea370278ed3f1094203740a68f1ca05f0dd41734cbf81ba3c3a0d9c0d10365313631e87dc87170e1c456433386660e2a5fcc5010af216c25f4c02d09411cde2b78736940706ec2b4497192e2280a456c8ad05d926fe6268be917f232fa49ec6bd0d7224f2336c2ef05da26fc336460b8c1648cc2b1502b887e1c52453c1a92541221e44388a699e30bcc6785029846e0382813c2230d954096730903e9d230e54748420b84160ae280cd30f0b813af62c98ebc9ff31504372873321093fce00a83ea9d670e547594fe385e6259434d908a88cf1964233860a9fc3093c1594fdb81b640627e4c0cd070d3f061ab82ec9f7718c431a8667093d3ee632e86849027204c3ee4fa7850209cc0184f93832616f27c7c5791d153e1e25585c09f071ccc8624f8181ba139493f4f7f8b1a17027bdc22f03313dde34683310bc53dc6838934d0c613b269c78ec89ed7195417b440985664d342044f6985664d3486c4f6782c2100c1db48d1a65e0eda445c88b043a088c4684f63a562026a7afc0311ebb110c2f04f59833e2cfc0ce4f558a824fa27a4c0cd01ba08fa7a3c4f924893cd61f9920493871a144e1834a9e671af44b24f31824617fa795c8ff0d193c9e78581fc8b6b10642da4f258aea088c8054f238a2e15946628fa91a260682790c02f003a0a3278ec56509ba4fc263ecc7d0c653c6e0cc942b0a313c3e28c93d50ac93c2e06492d49e1319443424ef982c20eda200c4010806038276ac1411da93bde28b851508821cca778c5ab041e15a226dc4db0d193bbe11781a09dd74f8c28b4ee59d1a1712771c05525393b8608881c49dbb1adc91a4ed5826200c20acc4f902b13b4e0da81149d972cdc7214a978d6e1ae454b4ec9821e315a3efc4f902461f7c2864ec584fa07a2761c11102890d0e1fd83429d7f14fc28a4ebd8a7e16f275dc2f3234d0ebe17883ae9d670bcc73c4eab84463a8e04a80e29d331a8c8484e9185e646ca3d6c1a90a021eb273cc4830a0206a4748855c9cef3d9c3054e758b2e239a22fc59508bd39c624190629cdf194c34247ad8f5a4272736c7c30f9e4b9272fc42f1cc5394e09d83a283e704540f980309c930dd41bd80e0966f032c72444af8daa081c7ce44ab819a037411c433fa27e08fa19dc33b02fa0cfc25784ab09622cda726c2f30c764a048f492b69c774a142b14e3785d63e0c1734e2b85d6) (ReplayFast.packedGroup 6 0x440c56e5301a51e130a975c19524610dce1b983a2997f4f441a08afe9237246c9e38cbf22f135ee6bd8b4ea33f151c8cf4dd982e2066245ad39705c90dce1ef840d06e628bc9b68dd923721abc45a4dd98cd600d45818dd9100a38647128aa7225a282a1b9c373116a178c30786b4916b0f7c20688b50a8e4db48cfc44f11cb481c6df48b587be0f9c09d8141047a153c9d991e9233e01d408088e486e70f7c20683e525c61abc1b98461100617940298451253e10a494e48038c2a113c8fc44619ffe470423084c486e71abc97183df081a0f941f3813b026208f445a85e30bca42dc22285131daa4b942068dd71726200c2b68f8d173a2384471889f11ba0dbc1b952e585c623226ebc0df019a2dac1c3825305c922d611e840d0c2a375c682924d11694b8e1ef936ca4b7237c45c88d924b622fa961d2c3141d4b7616e8c2ea5ab2984534906714b533be64883ab19dd2f1e08280e0978b2f1c5e24d819af234ec18d8c248ce319c46c04c4b811a022c206887d26da312a6c0c08b081a21f441c884f110621fc9b68d80a58727a44be9131148942fe85f8a289afb151c6df92bf1af942fe4cc8a9d154242fc50252bf88722962886d34514652e8e6e68dd908ee2e8a52ed3f5153917662e385ef2022176252cca61221a285a52bca5d14b2295a954c43914c147e66e591f91bad4a8613f85e499b7289454d8a01132e336c52a45098ff64d5c4b287c90a1109261249140a53b131406f915a8ce7032c0668672a5372f343e08e63102e44ba1abc357070d3f269ab89f49f833f241b08fc09f9319cc7e488aca52b0b845cc497f8d4625fa533c0ed05c21b7a531c62d062129765338a5d14c54a4e038823703413b9e35b8ee69bab127421648258a8e20925d0c1a92119284e5d08dd708ee372a486c90d14252e7e5cf8dc908ee37526d0ca650c7a29a2683cd07083a36825c1ca211705234e46982eea4ff185401a866b1be52ec630a8bb0a4d3151c2d1829d1bb5481e931926914a9465e8328a68957b4db455e4c758ff2481c63a512f944a2a6454d9329152527de4fb83f307ea2762829c1a91221294e910897092ff1a94573897f14a53f56177905305d53d1e2788fd498eb29845228f4714e52af65128a01152a0e5463a4761979a311c3b087f917061f1c8cb8a5114d227d45278a1706862442508cdbf225e35f24bdd017207e2a72484c6b70d7a2af44848a11012a25ea6bdc44f1c3236f46bd912fa25e498c934897ea4df18d4165862ea4d310d421c8a3ea4c710dc21c8a349a6320e4179884e99b742fc54a40a1943602844c44c75944a330c4cb4c2d9a621a1257fc29d0b462bfc66d8c75185a073c4898929240a2452930d307234e4f4424b91788e3b506c38e525f85c21a32631c8e111ba318c46c525d94ee29a40ac8928a4b3237c45888e1113e36044714ad7847a2b5a926c21d232548e61df8a0a9aff2fb48c94ad78d46222456b4ad9847a1adc4478ad8985f35fc6cf8319185d48862e391c8a42f194435a51d1881a08f46a9936d23a1485685b920383f618c28fdcaa1151215d453851f988e6370267fc3bf13d1327e64f8cfea3db036c8ca8615115940065f6888c9ba71f24800433b8676371e67e890a996b10343d6936d173b32940be8b9c988b374c5ce84771b8d2d2e206936d196a03de5e380f7188a2d2a882c5c1259a44128f5c5ad0b8147a694293f095f7103411e8afb173a060c6804afb877e0a8a503c89f116222ac46f8afb140d354e45888ab072a002444f88b111b2237c3518cc292d3144c2618117081a05b42988969173133f650789e9082a28e264fd193193e11cc82a8c24993f33f40bd8c9e99ff328c0bd8cfe82cf002446f889f111a238447188d50c7a088c0b34969847a25a499b8d52a3c7032c15c4c3b98762e728e8d1d1030605ec5a551d1992205f45ac51c98d46485a8e0c46b1f223ffc06f8c7ca36b18449988f150ca24c8a8d9cd2f12ed469e016914ea33f10342a780bf23330024460519581b603241c35193877e24128c6cb9d08ea371a460c5a31182376a31bc46f26c218da8bfd0a7202e2a723d6c8df111a231446588b111b222e43d6889ea2eb45b42ff4a418bba405c21f8a40a217442c52a51718d761af450f5169951615d453946898e5e1a24018515b86162daa8aac911149e285c51a811f1495453e24e93d09907299447089271506320c518514394424d5c5258a691222293c5fc8a169c2300d47085141892618d289fd01711b13f2e50689f513f63f2c4fe4db9a52615922ccc49b0b31035649188dd14b6035453e4d93948602dc4914d539252223c7518a4899cf29f484f8a5a991b13bc7fd4a278d7a289a5c1cb8315351cd670a829d9c0e0a7439a8c858ade29da5a7c99f154628c45058a65217e2a9a526cb4d169d24364f78a4d121a06a46464b83924229ec5128aaf14011d86552876114112dbe5c18b6e8ec347043b0460185de18041724b2f9aa628224dfc44f17550b1e59782c7137d30e670c8a4709d62a3a45bc8b718710b061608b2e9877374c23c8dbe835736d46738d931bba32140d58c3a973336e45cc847508f237126dccdbd172e11dc6dc4b9385ee13125c3c47908ee368a18bcb6d17260c5c5c3513d897a3ffc5d5513b89e223525c6cb8d133544e6187825496c72d8c3424be7819a))) (q (ReplayFast.packedGroup 6 0x42ac9b6840d08fe10a46978e5d123612b41ac81f303721ba430085c11dfa03da300c8d911c2237c86988e286b34e041ac8564895b10a40bc8f87094d0cee06880d30ce1059e01f91b902ce0cec1d1844f085e311c1f383df17221cbc59793f517050cee1d1833b2372059c62383df007e4db41f28a2f081a0f9c3008eed0982481c6dd8c250d7e1d8c96184ad1b7918061f283df07ce045c8dc84bd1732481c300928f273636045c6433b87460f941f3833b1dda059c007803f1cd6130c2e285c1032a4474958433b87460f7c01f936d081a0f941f38b9924664c043004167a37200fc00783e702ce0cec39883a30fdb144c37c473187460f7c1f283e70d5e04ec9d993f10a2632d475c84be8677023421483a30a260cec37cce6b0b890cee7e185131daa08242e282a91f360b920b3d1b9007e003c1f383df1d7e059c1d1814102764fc419d83ab80ea39ac80c433b9d7e0f7c1f283e7022e050409d93b327e212f4057833b0f59059e0078ebf07be00fc9b683e5081a0f9c72e8fc31732146475f93cb1dda39749b6840d028209b473580750b8204a48b99157193e496201fc3df081a0f94a0e8167007e09f414f86af1cba4db41d5824908aa2bf21d5d36d1cba10342278afc807f00fc1d1426b9e8217020f8cb3d200100fea0e816707be0f941f3803f04922e44136897f1c624c04412403f87ce0f7c007941d02ce4db42d7840d07ca113c1358137015e0eac61286f9055236fc69d803f0576064c0c4819519f632745cb82e503e246540a690548df302bc35786f91c62181431846f98c3e17a415d8d590df20c2c9c9866505ca397497546f99b021fb46bc43aba83a481a135d41d02ce113c1ef936d081a481c357854d1b7d059e0078fc307be10341f283e702ce42ac28c826b04e24db414f8e271cba1be46ad848f092a1cac82286310c0a0eaa395c0db045247aa1d5c61f0bd20aec31885f714264b74478429f8cca411431a426b8746059e1ef800f1f8610341f283e707421abc0a093b311a60aa414f8f6502ce03c45cd826b25c634ea135c43713d1059e1f383e5001e0e8435783df1f86050446982a9053e4ecc2f4840d072e0aec0b392e304d50a7e0a08fc312fe144c401862f1682123c2de8f450b8909ae12280af1eca309464e8d59007e0eac14f88870e62464c39589e9012a09aa0b3c00f1f860e840a083df07ca234c15483e7085e25fc0b38b9b94020efc46c4167886e059a4bfd30104da0b92469c8030c6238c41859393019631fa401c6050bee38da0b3ccff1171003e1f2800f04fe234c1ef8271062228bc12b840d26da059c4bf8cdb0ff62d3c3e490a72551059e1f2800f04fe234c1ef8271100642041d0825707ce1464217851726da059c2a78173169e2a6454d8a8724ea2dd6278865e969f28bc73141679ff2059c1df8d6e96072894179899694a728bc8128abc91a7200c007827d04fe09c41f283df11a6294c5818b4384921152581d36d08c2103457e48f78f961a5c3cc88f694a70f7c1f2800f1006234c13f83a104ae0f9c9b68517081a185463b8a530a822bfc2d1829d1bc12bfe24a8f271fb1294e11e8c6302fe3412469c27107be0f94357926f092a168c72e83df081a4db414e8b9f05c23782401c3df07ce0f94007825704fe200c51783a104e209f483988d315fe294c3b84aff8cd610345d848d387ca0f7c188840d07ce4db46bd85191236114c6ad834124c21abc57f480387ca003c13f827d04e20e841ef840d11a627cc28c936d08c2200a57ed29523f11186230863693e7356c697929c91a709fc13e827107420f7c20686af26da467c28c8d5b1a5e18d43328e7a801f003c1d148c1881a27ca412c8d30c610dce6378c7108ee2d0a007c3df081a20940078afd06e619ac2a38549806a4db46ef437395fa003c412837321020f7c20683e507ce1524095813711823bb47358195098609240188b9125ca3cfa460c373104a0f7c1f383e5001e2bf42a4812b11820b948ca939702e2390c2a381a08a9308f49d9854906460d2458180bf008a01d4065915a960710348cc490d9dda01d413684bf019203347858441029a1d9a136ceed0985003e57e882507be10341f2800f145e19ac01a8b4f26da2c0c40287c11c4a1f9c363867d06de2682007c37321022bf41ef83e5104a11845ba85e50896110c1f385e326da329409580310ba612a4206800f048a0aec69e8c451dda0b8c615826d1b35003e1b9882515fa0f7c1f2846116ea179422583e7022e178c217936d194a04ac4609081088600c40b98e4b0a6606546eb82e5098a4a3c8ca847f092a053400748c19c3e2302007ca21081a0aec8ca82d90b522e7c677800f09e24d5c486400f9736328c6148dc5001e357a677c40d101233bc7e54ca5881a08f42a8832322b64e5c4644b75904a0dcc1ef840d07ca0f9c30a936d194a284a57ec82506e60f7c206813b1fca050430a8e371c3e230433589f3a6da2ec2460c63106c22daa412c37307be10341f283e723721abc9848547188e4db457e882519b62dd44f98da1232d2096206854723724db44608825194b3bb42618249172120962a3930b104a46ec0818ca4a6174654652c60118892306206823d27660d246808ca502f62302984c3df081a0f941f3813b047a153c9d9936d1a0232940bd88c127e212540b35303847a) (q (ReplayFast.packedGroup 6 0x1dc6206936d15b2398c46c470783ca03dc00787070dfe1dc4227929f04fe3f523b8c00f01ee2004299876b0ee1200613f93bf03c11dc600781e50e0e1bfc7b28d5b0a664b8c1f3823d07ca079486180f7001e0f7c2068fd506b2389c4bb8d528e0f079429980f7001e184c22787070ed742ac35a47078a6607941ef83e526da0f9c861840d047a0d64007853303ca184c1ef83e51ab63d946a983a304fa46ca1acc35902ed14f64b180ac83cb003c828853d01ee0f7c206936d03ca1c1c25e8fff24611c1e9b6840d11c907961ef83e707ca03dc29e81e50e0e130c776913c8e0f4db420685a9a40e37020f2c3df07ca03dc29e83e7001e14cc2d481e506770b841d141e5a6da10340f2833b097907969b6840d240e31b45cb85d703020794612888d0b76073c5cc8cd71ffe080c7d045d79c5202bc3458b99003a3e420f2cc2518da33ec0bf81e48b53103411e855126da31cc6df8d0102fe222444684390396074445d88af211a22a229ec5190a670f9c299800f01ee0e8402981e10b4e14f43f6800f01ee0e84299805303c214f41f283df0a2610349b685a91eca3ae4a098c448b53144c0988053085e34bc35a936d081a3af47ab8b9d12ee237c9fa88d883c3184c79f81e08a7b14cc1f3853d0b4f44745c8453d8a66014c07b800f07ce0f7c28985d700ea03240668381029a3d5c2d3868b26a2485c29e8f430b5218b402d91e88baf0f9c1ef83e501ee14cc00785d70e0e3d92011c7fb00462972383d36d0a261c1c7ff8be70b4d1c1e2068c448baf144c09880531a5e25dc57d8d528a6720041f3876b064644741d0800f2192045c07b83df081a0f942998eed008a39ac13688ef00ea3b0c2e080cb26e20c2c2eb8c9f0e0d14ce1ef83a1001e432440083e70ed60c8c88e811701ee10342eb85330a9a11b4213453387be0e8486483e507ce1dc4188853317323e4442f852f0d1638a45ce87068a67043c7678f8d0a6616fa3b8d1c11731175e4b889f70ee2171c21c89eb0bad20061f3876b01ee0f7c1f2911d081a15449b68601238248c23b5c0f70ed63afc35a476b801e1dac4b1814107be01d4206936d1bba153c29790308ed7050407b800f0ed62004171935500e920061ef800f0ed60e8486483e507ce10349b6813101ee0b74400868a9007237c46e89e511c52006206936d251e30ec4b491d08ed7003c1ef83a121920f9c11e8141081a0f945e6936d15ae1dac77682e300ea1a2c06488050c7205347ab8e251192153c29786c7193e238a3b5c3df26da03dc20682dd0c5e0cee7ff8b9885bb2e6461d852f209103de007861107ca0f9c07b82dd06760e8c398c27f04fa113c22a867188520d2a19dc3e70742014c88e8bc285bb0f7c1f383e5001e46d407b860126da1844206867106760e8c16e868c8677184471e83e507be46d41d182570e620cec25e4731a40e496c5cb818118d919c63088e3d07ca0f7c8da83e70742258c40083230622045c51782ef251e130c9038d7926ae2962300d36d081a154411e8a07249a340207bc3df001e4db4308840d0c021cc433886ff07ca0f7c8da8611074609fc34286590c7242ac728904f01ee236446f88ab113e32544584731801e146430883a10282200c3424707913e236445c84371b011bfe024896300e9180630086712506145a233c61105a2119c47f467187ca003c1ef91b50c220f9c1d080530262144ca0e89631c56200c03a82a9189600c469786af08824fc49d98cb48c034a0c28a417b9c4e4a720bbc17702fe05ec621417798be05dc648446b841208e42e241e583a22232094c205226500fe72182e4801f00fc1ef812904fe003c0f24461881e11ba152d0211f0e11ba007c00f025209f413f8271007e0f7c1f2846104a60a92213d18d1b7d0a96206936d15f9094e5a1844e83cb19ac460400f801e04a41d090ab007e1ad20b3d0e5198e236a094c03f07be1034094816726da0e8c335803507ca0f9c02981e504a639ac6f182e31a0d094e335803504a62e8c213846b17ce1142129cfff174507962898dde82cf0e8c01f800f07ca0f7c0b3862f0c6a131433983571c6213941728e6b0b81059e0298167007e003c1f283e707be10a4228848f092a079473585c50b820654295854c83cb180419181e50c62094c18382e5232a374472185c50b82150c98741e583ca001415282548c031ffc45a915a82cf00fc00783e507be059c30a90b7088e11141d187ed1daa375c35a876b1725059e01f800f07ca0e8c0a0813b0fda38dc7e08e1f0c6104a601f83df081a04a401f83e507be4a8430a8167238200bc2304167881a4db48fc41298cd64db42f28bb0807f00fc1f283e707be059c12b827f04fa04a462386710c0210bc22a872f14a62cba300c3df07ca00fc0b3825704fe04a43388601097919c66239207169e2af2300c167001e0f7c01f936d081a0cee57e92331ce6397426185870e2e1702094c1670742003c01f8fc30a32145c19d82e10dfe205415885c1025239da1acd3811afd0cee1ef83e7001e00fc1f2833b02ce0e84138827f04fa3f0c30085170a324e149b6840d0ce24f441ac8d5b178a07f409492588ce30f7c1f3800f007e0f9419d8167074209c413f827d1f86180428c90ab0ce2356c25f81fd0e2e4062338c3a10a3210bc13f825707be37ec0b687071695180628c842f0a2e) (ReplayFast.packedGroup 6 0x4d52517c0a7142303f49aa4a07835e129a4fbc56327a216340ae89ed93ba0eda4f5ce8321c115ce08a8573076d279685b88da93b305749de8114930b239446d815d022a0edc5a4820d2036480a4c0cd5b236525fe85b819d00160eda4b9c3e7216e19849a0880088af115c713897692e30b9477684be92d30e8c09883e707be469c76a82a704aa0c1c3b949638c5e127c06e8f9d250d1dce3309287076e084c3b9490985ca11ec17549018d160b6434248f191e23fa422a84bc91e31a2c94782530985239601484551501236e124803091a74c3c2d687291df123067c985c08ed738c474493930ed60eda24ed0b727e2127424d8031054e09541838661076e23bc0b088ff05c922ee018849d0c6922de318808b1b5200c2444c6530d160de49c9802f111122d67c5865319f216842cf9090915f003c454c65318592226964849f0daa03747ce48879f1633e424d85a111fe2ea4070485f87be003c42ec6530c624e4c3454825854e483c408d39b04a9203e1559397241d20068a78dfa8ee30d8c1ad86308ed723bc172417b87ce04ec28c817b1e76070c06d915a8ec3421c8d380310c823f0c57f8d5a8e6309b498082ee8e3b4c3c2354707874604ec0a082490dff3b5415386f98c2a38da376c349092a0e8c138926e8dc3139426246718c7e4ada336ca57256e25cc4c09329130919868d691f70ac9182628982a5085916a668785a88c0b324c00746038eba0e8c0ed93c08c0327b44ec8901035215722a8c5511c4117a609f93f08b53162c8d385650d5218542d485d783b606ba2d4c5191e1e3d9422980db232a0ae4771458f877e227a2a8c2f100b514f694293f2844b0874112891c8a672a5451f8a9315364eac53d452d8d6e1aec54244d39ffe158c29a901e818f2d746848479018d119e28a8eeb1e05118e12a8d4a881f497447143d194c2260c50b913113e90dce08e898286b3025477d433da2da1adc4b2433b8a26169a18cc0df05710b8e27285ac855328c44938a0b11c229945af8a8283db236452a8a7b144a3f1449041e591c6223445888cb16b606a41e8417f9a6e481c6f5415b92362042060c8b71675003e00780b9018103962618d2903f9030606080e50d6903de824868481cb0f7c1f383e5001e03dc0ad817f26da10344d481e5089e16a41f383df081a0f9400780f702fe26a40f2815b26da05cc060854301ca0b8417183a30a86103473588c881cb113c0728bba83cb150c40790810b8a16f411b858f030307ec84840e58cee0aec22785d7084e14c4207917b240e00bc0148c25172e0c4447f885d01ca35e46cc86ed067a0c6437040c187be0f9c1f2800f02b64db4623840d0c2246d451780c11dda060439893851c8e130c34392070c7235e48328974830303dc0bf80c10746065437c40c187be103400780f702b605fc1f383e526da06048da86110bd20aec0f28731270a40c472e8b630c1212f4014846305da481c29e860311fe30945cb8d791b7635646e181ed01ca134c06041e587be103400780f702b64db41d1861107ca0f9c1d0813705d61824818844f0ce22f0a0c0c3e507be46d430883e7101e481c2278dc082ff056c00783e507be02e4623936d03ca28bc66d87f90f8e05fc96a90bf0872331a0bfc3df07ca07940ad83e7001e060405c840d26da1c7466d817f0c220e8c12b827104fa4e143b0872f0d1211546be866108ce1a320f2c3df07ca003c0ad818101724db420691b50a620e8c13e825315f906061ef80f703020654735936d081a4b946ee41818742003c0c081e50c263cfc7ea41e583020f7c1f2800f02b64db407b8137081a311c0f28a2f06b1079629882530676109a0c0c3df07ce003c0ad83a126da03dc09b812b02fe103430882eb05521a24357926882ff0794007817f07ce0f941ef840d001e056c05c844f03024db42eb83730a622e620c0c44f081a18440c041e587ce056c07b800f07be10341f283a1026e02bc7db844f188e07940ca852d26da24242998531246114b6227840d0c2246d4346939b26da28420f2c1e507ce0f9407b8137015e056c00783df081a113c623936d121214b421385310a672af490380228a633ffc8e0852f805e25da296c3df02b64db4227840d06770cec2a34373881a24246238359957a440c96a433b8a5e2e620f2c15b001e0f7c2068611283a113c0c0d36d0b51056e07b8fc301ee04ec007815b02ff05dc1d1415b81ee04ec84286b501ee04ec0bf9307001e0f7c20683e507ce18448da936d0e3a0e8c6fd86850cb2181417688ff1de6056c45e81b9022905fe00780f7027602e484283e507ce0f7c0bf8fc3030246d435a41819ab6430c206891b26da32fa0bfc13b0a3105de723925e81ef05dc00780b90e0e07941f283e701ee3bb4024942481ef003c29980b90e0e05fc1ef83e501ee05dc0f283e7030214dc25f842903e3115413e83a2830342049b6840d0b8a17042a6852d0b1e164c2c388ff03861a2c0f8804f014e1154124935082ff0f7c1f28177001e14cc05c936d03ca10341f3823d0aa218046398d0102fe22340e88c2b009e094a0bbc53301ee1dac1ef800f0a6602e40f2842f01ee10341f3823d02ee1bfc33683a304ae3bcc9b683590ee105de299833b07be003c29980b903ca10bc9b683e7047a103428b83a30a9e095c3b881770a620dcc0c0817f16b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec09588b51dc24fbc2279207143a194c317863116961b5459d802f10bd2b2e51283ef1401287630a8c310eba33740e68d0d032606445dd48b5a54222d494f8b2e815b1ab4056491b952a2a6454989bf25010dce111829a82db2a545128a01283e265a056c16d06e63fb448d8c4717060f942279207015a151c1d18257270a361452c8509137f2c0c54a40ad80320dcc05690a5074606bc6168237045e380a302ca95144a265c5378a9305e611746c140ad803205b41b98fed12360f940bf844f0c2a18142c592070eba02b46188c7903a234342b1819727922eaa48dc15b0a310dce0b683e5123602e41b989bf06a245b450e9276937f28fc54a8a251242280453d89971d6629ba48dc16d07ca0dcc7f68a1d188e0ba41a88ba9100a1d643e792c31876246c21f91cf14522e9453e491b952a289489889968c6f296c2e6915486e705b450e83e500323f0c7f68b8d06e505b6356816c839f3754018416d839e3fb40b688ad02ff113c2a3817e839f3fb40b683e5003222b40e786050746113c30a827120e6481c3ae863718f230c40e88d0d032e26fa0e7c01902da22b47f683e5039d22b645783a2839f481c2278615015a31e4618875d03a2073c6868cdd045e070a3aec92312262444059892082db3fb40b64373947e28944908a01150e29ec4cb8095174105b61f283a304e209f428c8d5b1a5e054631a862f0cd2411208ec197166e390c45640198d5a00640b6811d0a960f9411e811727de0dcc2c7919319fe08945e0411d803205440b6811d1e3a04c40a093f1005e34bc9324373847a2e8a0b6c151023a2f0c0d7401987ca04745c1875d047a020c2a58fed17362b2c1b98eed015e00640b6475d82a204745e183a30eba09fc48d854c96bb0ac416b8c0a81c71eb411e8a1d044a2e5c3518805180e2fa43e780e3012a291c5218a0f044e29125adc87d1056213c41c885117d621920a8c6ad16ba054408e8bd307ca045c9f78b5b17ce1eb25e9c11704fe3edc5ec83e527de2f9c5ad4b5d82a204741f2823d0b1e3fb43d69193044a33fc04a83a320e64e145fd83bf14120bcc4f1430f8d4631120a8c3e50d5a054408e8a1d171a2e6a0a8c3e5017204741878fed0d5a0542349ca1d189645d43498a61149e292c51a8a171222296473c4151a23a129408b82e927660544625430f87ca0c3a20ac45d1b190c3e356811d1fda09fc2f285130b7a1b342e28117082a0c3a45ad2a11f7610a431a445398a6201208ec453023a2bf445a861518552bf613f92a1219e0e8a229c11d07ca2bf4229811727de1ab445a85a9047a163c5d1919317a633fa229cafd023a469c1d1851904fa114a57ec11d07ca09fc7db913525421dac1d185130c0608f44138e191bf2345c444d11308ba222a08ec11d022e222488e8b5d22e2311c0f6880b0ff21e643e38ce724c6331a444c6ad023a0e841f28afd0ca6049c444862e95fb047408b83e516b62bf49f781410c2a2fbc7ea8e3705ae387c0034bef805e3eec70f8e3695fb04741f293ef022e2bf4950876b16b6144c59d85bd047a2f9c5d14b59a2e2311c3fc87c703da405c06a411d8d5a0f941d18b5920e609fc12b9171188e1fe43e38bef2326047497a4b59874609fc1f28b58973b3b346214b59973a2d625f7d13f11b900065f78c51000105463528151117d312e8df9175100a293c5308a3514b61f3c95c4acb959622aa61dc9e3140225bc4fd909d14112b2e458839518750d468b889f5149e296c52a8a1707a248641ca876306a105463528a4f14c2054451a848315953116730897a9887398c5cd4c3b9172237446288bf0b8e13e48154bd991c222e446e88c51196235446f85010ade2f62615c54d089e30969038df0980f0894489891d241224525f4c989131a48244c9458f8b1e25ba5f3cdc7047a464c5e9c2251d450dce67f9193044a301c633809506e52f0e2c584ab2782158c5f48d12823b04740008b5b012a33f25d4c8f3124a248c3888920861f16541148d65061d2e8e44f88b9111a3aac46a491b8a32162c48d42e99546291c5058a75133e249c5418eb3146102b68398e291dda02b405782e90196006c15c4b5996b2146431a845309320bda5cecb590a32356c7b28b2e972f28fc53d8a6f152a39c454340a981521712187d3ef022e076c18793c116b50c3e11484af061e16ec6054b8d8d461afc3fd87630f924b0c8718baf0b922a725c1c6bd0d7228b25b1c99b27ea265a48dc91b0ac52d3e54e8a731562331a0b6c16d169d2d767da92a095fb11149504827a4722382154cbdf0551071e9be81c7041e1b52231d2a108c63ed494f842915f910564158827109e212420a886496b725e444f896f11e610544c64b59803a2cec5ac862f0c622d2c36a4b59803a006c33486670616127c31a4b4f8a9645925a5ce8906b6102c0178bd2969315b4773471d8e3a16f23b5c27f07464a8402983e707be2d2409d812b253e1dac6a54b4984fe0e8c95086ad00a63edc85b83e7219e25a42228ed51726033403a8dd6807f19a47db86351c3e07f4064807102e200fc0d04b43888a3b5259dc6cd259218ba597cd2f15fb0c2c334862e95f71aa4358800e95b3005c4724ad7870207f255ed0dd22712a063728ed494bb04ec1d1930707ce37ec0ae8f3b185a4d440fe918509be0664170870a94af28bc0728a538702) (ReplayFast.packedGroup 6 0x39ac17245d98c2a153c68e4533924a28b453f8a611f8a237a258c615164a4c0a0b3c8d911ba23145588166892f08a433784ae88ef08f4413917122ea2b72231c96f12f223cc4c1889f131a0fbc5af401987ce00620bec0350cd62ef40be8183197643d468f442786c619821aacbb925a90cee4df816d15da2aa423b8aea80330f7c00c40e38ee2198203ac00f210e04ec8d381311bf625a200cc01900ea02b6359800e80eb006407183e500ea3b1405780ad0676481c62384270256118c1aa8257270a12c49e8435588c601d4213812b015a006400780e306763b141aa82ab054e481c227927f27e2421c01884970cea24021aac019001e038c03a80ad0676481c227846324fe109c9f8908706aa0edc7d488ef02c2159417284dd11fd0d561aa866088c701d4213812b00320f9407180ad06763b145e6853304ae09c423188b70c72195c82288bb10b221e4438845d0bb114ce03a84270256006400780e3015a0cec76283e5093a1854407817f0cc20bac269c8ef076d109e00c800f07ca038c03a80ad0676311c9038ec5015e2f341d1825708c6109c9c282d1096215a42b193d11f5227641db80df13ee01ea258cbcd279231142584427801e42dc1d1880104e23cec0dc815d07ca25dc24d88ff084e003c4b983b70cae4514318433b9d8a09fc7f6812b110d02b60718019027602b203ac019179a01d42a6833b089e481c2698117223a11b46f293570a53292c22e8a5a89a701d400c83e50676311c903844f0a9a2f341d1825708c6134c9c28c75137e3612269c54d0a62299a19dc07515f90ade86785e480eb038c00c800f09a60cec098814127e214cc8f48bcb0a26181415b807505620b545d540758a264fc423f87730196036c11480750a524a1c1f68a4d100512c651f8921132e29bc54989bf012a117460a42b781c64fc400c81310282181478e8497001e14cc1f2863705560ec433a86091e3a00bc18891e90a264fbc30a803524fe2ec47068c3f056e12c482c46378ee61be4065807521b91816843800f100225a2299c0e30032003c1f2827f0ed63c74251c4450bc90cee0718019015b0e8c056851904fe056a16ec6a514b22bc215bca4912ea2a9c2768d8e854b28a449182b714f9038e00c800f0d660b7400c80e304fe0a92187c63920c9038e16e801901c60a963d689090a65038e7db801901c60b74187811723ae00d451091750c6e44a2071c0e307420c3a071c2dd00320c3c0718fb702760cec3d682a5053a168c2a78dee854b00641f282dd16b60c3c0718fb70f5a0cec09d84a30a2a0a9430244a3861e04ec00c82dd14a6128c23547ad8a662884351897f0f821f4421b8a43148a23e451b46059d0e2424302460994a622bc48044a3861e04ec0a0801905ba294c03a83e5157a3b5430491050956128a19dc30f027600641f282dd01c63edc3d6833b1302089614e85a3047a08924c0c01905ba0c3c0718fb702760cec529846a92ff292429d8aa092132884011c6a30045038e00c830f028204ec16e83e5121214cc08b93ef01c600d433586150df21c746a48c3f1d0e144c6cb8df3063617544cd897d131225e4479811f13192426007813b07ca2d6c2f2851316861c741538255053a168c11e881105263692187c2dd00320e8c13f8909061d258e1d38a72861f095c903830e9213006416e83a304fe095c28c842f061f28841878532915f3e0433a45338e5614ca24cc61516564a6a19ed32f235a170216ec019001e0f943b582dd09320cf2349c29d1c1d12666238117240e450a22bd11912ed0cf600c800f07ca0e8c138869312ee1dac16e8257115e0cf40168f3b093e03740e1433d8032003c1f283a304e21a4c4bb90b70ed60b746fd8499067a0b46168842785aa1a3219ec1c504ae41cc457853108ae109c07c830b0c62481c5d58071242a0cf40b0897e867b065c0008929067a2442213c257115e14c451082e11212067c1d99207084e398c3954909915e151c4848f7b13d924262a388af02c206348f548af944207b49038e628d270b7400c800f07ca1dac1d182571442118e62387c10ff64a6c40b87c9285e405c89743ab8d463d3a17dd15b01be2e4a16ec019015a0e8416e4225844a346a16ec019001e0f943b584630a6202b40a0813b026242dc3498031236625dc28a84990a9e0eac71883b5076218c416e868d05f62eaa16ec2db05b20b7223cc5791dcd0b7600783e50ed614c451082dd0e561a8c20b8b8f0ff62de43e48b4d08f2331c46e472ba3622a6a1d5c72b06160eac4844693805e0a9c7b28255060e258c71b85150d06153c1d582e488c700640568141001e04ec1f2876b08c609c430a85d782fe456c06593972625118e00783e50df205fe15382ab22b502b600783e50ed60e8c138827d0a3226044f940198d560f9400c80ad0276118c0bf80b90d5a311c0b68b83171905fe35685d708c60064056813b025604dc08b817f04fe1a4c443c5e527e24a7c69745d78d5a118c00c80ad0276045c2eb86938d260ba242fc6a522da4732231c3e50d5a217c00c80ad025604dc2318653115e18c445b8e1f060e221c3174b039452286c5078a250d42285a50eca6f202a2952231c85f003202b4095813b026e175c0bf827f25424a7c3ff84628baf162c2eb856490bf1ab442f48b59452248c53e8ba51409217e00c80ad026e)) (q (ReplayFast.packedGroup 6 0x3940bd81f103da04ac09b90b702fe09246fd861504a64c0417341ed988e045c5e6834903da1fe4402840f0f2a38946738a5f0c7e424c5c441f1807e03940bd8019254244d42178349022e3b8423b914282f7006400783e50262050485b89e504e23f9438340e587ca006437680e5007e0e8c13f825716b2003c1d1801907ca42dc0bf82491bf6059e0ae857281cb00fc00783a304fa09fc13883e50a32185407287610bad039601f800f074609c41f2827f0c2a05ec2eb403f87ca00fa06ac6531f16424201fc6ad0d56039408b803f0032059c6858b8301aa02e462381f3075a05b2072c0e501aa00fc00c81671a1602e40f98c4702da1cbc2a383a30872095c13e938508aa07c20f9cc471706285c4fa8a5908a507c65c18d850a1229620b3c167022e039406a803f0172311c1df416781aa039401f80b9115a0d448b681f322e249da06ac0d5003200fc857813b260e1464236842f02ce342c84383a31bf64e148438c2d0c72197436685650ac606e423f8e0311fe01c419d81e1a1a22d3a0b3c0d5003242bc01f813b02ce45c428c842f260e11b41d19385185a197445e8eed00460cea0b3c8a90745039606a8019007e3f0c05c81670b1606bc46083a3046e09f438b80e482cf42040b388c10b2e16540eec8ff03b71b343454167915a059c25e84c31dda05bc016801d139609aa0b7ce5b094e170406f865d095d059e05c8fc303e200b421484bf1dda14dc13540d58032059c01f8d0b01aa07845cd92f508722e0c011416781aa00fc0f0917117364bd48b6927681ab00fc0f08167173600642a780d51a1614545c1842f004503560b793b302ce00fc00c854f03c22e6c351823d22e2035435f81db0ec610bc13680bf111a22ac5d288ca83b745c435187fb0d7e1f243b18cc7116905be0418167807e00640b3816f0a9a324a0b7c54d0959059e01f8019209e42040f0816f1a16162c0d785650ac608a42558203095e07740ed808908fe23fc205863909860e8c07f842f04ae059c5e28acb08b22d3a0b7c01902de0e84256851309860fbc01782a8895b03ec235865307021a2a1f7d0ed0986194c948416fa10214641d18271185a05bc32980c9095a07f20f0c01904fe1bd40f0403f87ca00fa1dfd1710ff2176440541f394f629bc2c7856f150d03564f183bf116100fe355803e80cf45c43fd86bf0f921d8c258403f8d5a00fa030d1750b5100fe03083a100c2095c00c81f3007e019c06a811d0d7a2e0c4838a25144612546278b610ac5047662387fb0f92047435f87630c060fbc80b8a9e87df405c4918a0513322a241f7836f204d180e500855102d90476514901714490356033806104ae00640f9872f007e035428b85190c2a11b408e842f07a21af456f8601920e088c51143d19cc624845498a9914de2a1c22e8b0f1659019e030825703e600fc06a80191f86343c6238b830ff61afc3e487d90ec6246c1e8843912f5018606a83a3022e006472981f3007e180403386bd170625e45188463092a1e5c31786e300c1019e62387fb0ff21afc37187950eda1d8c2f484630c06019c80a8a7480cf019c1119015131227e41f78e6480cf2a244c989fd00ce1544545460393ea15441e8460181aa180c2c581930b8117663ca87af08c617642f4c911202a244a2ecc5a916ae405453545a99496293c9968a5088c7285c80a8a1a83e707cc01f8c4722e21afc3b188b522e21d742318ccf0872285c4fa8ba5149d12c645a84b1202e24822c7cacb221514ce3ae8c4722e21fec35f87c90ec612c645a901708c728945008ba514f507ce01f80d50276394c12b8fc30c2a0064983846d22e214642178e6312422a640f98a871596070c1068b01165900fe06a801904fe42bc7f681170256118c01f8b830bca10bc9ab8fc9142e296c5328a6114b20fbc1ca863b19c100fe68784951682151c01f446381aa0064857827f1fda17947708117085e4c5c23b846322e21fe435f87950ec60f4424bd16d0a1d118e21782a507164c5c7708477022e118a23bc6a5142e296c5258a4f08ba414c5684463a2e21fe440586bf21261e543d787630c7218bc318847f05e233ac90c850f19ea1802152c92714ea28c45ef8a6514160a94541438b92de25e44798983131226341f782a59cfe06a459941f3944a24845498a7b14de06a422e8cde83db249c470821d1905035635686ab01aa07b44138b9b03e6152c25841f383da035400c81f304ae09c4152872f210e3b5404142a597361a8c8b891c9173a171c08b888b054907ce0f680d5074607cc2f493c9047a18542a785d9111237fa0f9c1ed07464ecc06a8b9b0b1e08f48b891250fce209c30a854f197244ec71141ed81aa07cc30a854d164a324c0f642a99dda4a3c02582e523c6029a0f6c1ed22064bd20f9c0d5003207cc2d4858b281e125c0d741f3855209c400c80d50c2a07cc1c583a102dd0e2e06280d1102a0e2a0f9c0c9102a47b20b7d30702de070c0f942a981aa0e8c30a80190e62144c98b87ed22450356355801904fe3f9406a88270552163c00c827f1fca08f42a6846317060e8c08b8add17061a9440287cf01ae29c450d822714e5118e13f834907450aa62a6827f175a11da06ac01904fe3f942a6860322e2118c15486050a664bd406a86a50c1318ec8494605803209fc7f283a306461ffc2e282291c86) (q (ReplayFast.packedGroup 6 0x95c025800f00ea42bc0b2816f0282004c5188a0b14ca0e54352801880270dc41de896f140a278c0098a0882df219c5ff917102ee0ef460089fd1a4627ea0b2c25702fe050411240a1870a0dc443383bd02f6278c4fa89e904461af46b44075814204c41d1804b001e01d42a38f5902ca0a2203ac00f0c3602841c28131074602d412b90870a3210bc0b7847f0ac61364801859f0da21b349c2836502fe038482180ff00ea2a8c4048bdf146233c44cf416f801e0e140b7861b02fa09f4404829b148d05be007895112860dcc47540a18746003c1438131070a095c30d80a102fe05f417440a1a0061ddc99a80a08263012c1d18131001e05bc2c5823b0f1e4f020f8c6a300cd05be12b90c50a6504c61d1804b001e0a1c114813103e2094c0b7858b035e1234152856482df01840b74253805a10a42618f29056a09aa0f8c4bd0bbe0d2a098c00f218a04c42c58cb10aca158c8118ff704fe00b468981bf03320324722413184a6003c86280b501724d2c0f281f112221a940984253a18a094c14b858b035e1594a0782a5846e1c5c04484c30bbe3c5a14bc00f00c22e0c4ae895b126a24bc49f89470b9a0e5489886a522da3d82129c00f20e6094c2c58cb10ac64e149e4827184e223aa129c00f0172094c4974229801e0e8c05a804b070a0a5c15282290c363d748218eed167e3de40668a07097d08a6152800f218a08a42c581650ac508a612b82e903ca0dc41de8229140a004c4f142a5801e431480182a920060e1486280b505a6186c2f09043085e12ec59f8f79054a0e2c064836d0386318443342d3a18a059480142978746095c007829702ff05fc4af4297801e012c86283a320060a5c154cd0f02c90a5e1d1900308fe003c02590c50c36178421781f285133ea42b4427fa752128213ec3bd13f9078649e81e1125d05ee4c989fd151205ec51e427192ba24bc49f89431c0a0bcc04a8c1484db088c9044225929a25444a5856f044907b61b581ed04520c7c17987410f4e1d649618e2119d627f485889f884a725344ae88eb129624d449f8eb3128508a61de8a08844b25344a388eb126a278449f41f3929a251c4759099127d04c68b889151216241c4918905124a4864241813083e307941b5817703da0ef44f489fb141210d445341ed9452278c50f8a0f145a0a5c24180951aa238a460841e59aea24ba0f0c95d128e24d449f82f30d4a114a03ac07502fb38640be417f92ba256c497893f17ba004a0bec3711b6105ee14b8095181d05de4fa83bd128d059630d8ff6828b4c1428c4141892a400a098c5cd1d2103969ca868a817309dc42e40ad98ae219a050cfbb25920a247f486d480eb003c30d4061824e4ebc822404ba676003e57d800e808b2e3c5c38b78807f13c4879400f87be0f9c007402387e63aea00cca31133e2f7c6618aa2801f00fc00786b301720e8405c811700ea008c022803f001e0f945e6801901ca311c05687f9100a1e543d384630bd20284095813700c21a24153825500962af2050cbcd188e1fe43ca8463081e0d541f985ff01ae1a7c05040ad87ca0064056813714ad03967db8044817301d40118019008a00fc1f283a3017209f452b407580ea0e8403a80230032011401f800f07ca3edc072812b026e127447288db005e0a9c478825481cb008c0228fb7188e00fc03a83e500320d24056823d0a96168c14e8d1b258e223a056c54d0b4e1e2203ac0230032011401f800f07ca0e8c05c827104fa094c298807505a2261203ac54d13d62bfc11e854d0b460a746fe88891a35008e011803f0159008e07283a100ea146421781311f8600fc00783e5003205fc0228bcd14ba008c4384131807e003c0728075008a0b4400c8519085e05fc13e83e50a2e153c4e18a53145e0b7c61681fd0c723e0423f867526e608a41db8fa903c20b4c49040e580ea00fc00783e5008a00641d18131028203940a28165055605dc39790871da905de48093510cea07f406e8f2c82cb0b941c0928f03fa34bc2614145854e2af2072c13b028224343f6826c80eb00fc00783e5008a00640728131028204ec03a89e504e20a9c12a8e3705e207940a2868b251e130c289871d04490516316868312e1039600c804507ca0e8c13880e5092a25da072c03f001e0e8c138827d00321464217825707ca0114298817f13ca05dc616865505a215cc0b289dd0b5a03945e68e6281cb2a6c3958d57173d011601f800f0d6605ec1d081ed008a00fc00780e507ca20941888bcd188e2014712912f006a19ac30a8023257e365a022c03f001e07b40bd80e5006a19ac1f28bcd003207c43978045025604dc0a2831100620b7441c909310fd0516153881104aa0b94025c29309a5011601a866b179a0c8c2a68311081e2c9c6a28d95028a012c0228c3d02fa0c6c44f4145828a2d2466241f1807e07b40bd811701ca0f945e68ee10bca10bc98b84770ff220143fd87951c4a1b8c24b866d14c907b60bd83a1003205fc0bd8141027600fc00781ed0e5e421c37f41ed82f63b8401f800f003205fc0a0813b01ca00d433583e50c2a1be467482a71c621cc46cb83b10a262ec4a0a8a8082ff09fc7f2417b81ca00fc1d1825704fe05ec6238bcd0ff220143e38e2522fe44ba0bdc0e5007e0e8c13f8257006a19ac28c842f0931039601f800f0d66006401f800f07ca) (ReplayFast.packedGroup 6 0x1adc57289d704ca268248ac6a3115e473c4cc45d584ca175487189ae91cb275c4e289bd074e269a01cc3e90071177653e8a4314e213ac07440ad948647ec91540398d5a02b4472803904ae1772486c9891342263479a89788bbb04d474d851907c610bc4bc8993131226842ee8ef5074d00e674d86a3132626244d086b70aea00e44c692ab240900e674d8989132626842ba83e300721ac44cf88ef1331242672f851891e3168c2e9829d0c2a351c13289d713aa27144e788ef89e23a02472c135001e14641f1842f179a1ac44574293954a258c51641b1a2d22a9201cc1350a3211244728039054e3a6c28b81b105263a9c12a83b72736484a472c15d1da50a4e09a85190892145c9ce856326c600e424682a711fe09541728293031e0eda0d8cb411fce3f6432a865703623c2c50c46e19fb2125437040ad8d5a02b2457c6a31376473c4e74823970622ba056c6a3104602b474d83e3132626244d0897d179a3ab2411c00f0ba604d437f8518815b208c05648cb886e290a411c00f026a1a8c28c842f07c62f348e789bb1046273a056c00f026a1a8c28c842f07c62f344dd89d506de02b245bcf99074522d635b88ac915f26ec4e848ad84ca223a454ce6324f6223a453c48f18f9223e351924687b71f141ed927d2235222e31c909291133ba40fe48878d621862431c5451dee17142de823703fa041c86283eb030a40b242ec5150a32065498082e4904f145c412c2e705d61c6c0388f9f076d208e1f181350c220ab435482eb0a2e1a3428c804326be063c1bc93bd03d5205679484c290230a9c13782e684f3027c1bd8bd080af09e402b480f855640ba02bc06f00ad20269a6906d0d15200e7b38161076e4cbc0d0480181b6037433a47ff91a617021aac2a705b6421c39783550d121ccc04f815d1e7646140cc40a3832a146202bc0a30272112402b44938882454424991368fdb09bc4ce873302ba06641db8b37265d0cb68a0844109260cb42604235a10e503c070422d8116277a044c10301110606116823503ce12fc046848f03011b86370862e8b3f167c68c47ada75e041a3c7c13128111e262a285c48ee706a484442c38586404a3b8cfa9033d1dae24a8f150e0d1bb635182651c5915462a88b410ec618e437647618b8e1b723aed2110d091d0632891b726611cc624a84bf065e016a02ec05d1d051c7631c886888cb153c2324707892a18641a546ff9eca4d7237cd3a118111bb640f912c8d3f1adc513468180da0faa336c2230d7642ea32ec545077d18de03880e08c670fcc1d7460585e2230a301c6b70ff117a62e387c70fa6477480b45d9812a120c61b45d78b8e099435e91c88b63099451d45a98a0216c22d3c5c713a5163e3528fe28ae71af455745338d764b12283c6a31d8d13660668f8089a71a8c64b44b18d762d4a0fbc6bd199d02060fb8080895b037c5ed438b9cd6329a1aac2d51045056e1aa815b071512ae714868c893b4c3c8b144999a5e158a23bc6e308c72f9415e92d688b3117461944558a2a1464399854e88a706f4598442b854e10aa207c6351ed618c21f7c4f90db905ee692817b16d10f460159286877f4fcc28b851508523c721d6c4450a290e2e1aa851886e72ed46dc4365885e385a1aac1551e390d4635e8940869312545a0806b098a139406e856686772d043668fd88667165c2e08209045e1532191c22f046e07ea174d3971dc90b7645d8d2f108905c60d1819f040a05c2169c495168219cc0fe42bd88fe0af2163c53f0d690af631c862e856b4e1c34542a99182171475c8237054b041c25f429b875e0f3214bd39308f50a2651a8095130509fe1de8a0c84fb0fec0d4850684e30dac6b8426b98ba2f72129c4351d1508a61798144844b42dc09841f181ba12820f6c6190d0d0796064921a83c308f44428d1c80271ab4009417f9ffe3e44319417d91d6250c04a892e82f734945bb82bd1715004e1ef801282ef1864612416d825604dc01841459cda429a098c6690cce038208ec04d066504261de8a0480270f9c00940b9808e410a009c6ab002502d635287fa815b1f043f38e190d01028659689fc80eb0bcc74e40138d52004a033c5cd0211004e1f2801280c306a44a6404b858e223200cc989012a28da009c0190026003c08b8bff00c20ef44fa804b13c5018649f894700971af406b4019802604ec0254013801e012c1d1813100260064623806700c207840b683bd12de28144f188631411019e6238257001e01d4033811d0d7a24fc1de89e280eb311c05a825720e62c0c35e87fb0f9201d40508a6514822a6203ac9471286256c4ab86a112950066007823b003218643468f171e26391c7468dd88033003c790823b04ae185c03a846d003214649e8842f092a2e0c1e840199e4211b405a8257070a185c00c90431dda130c217917107a101d60078144803307c44ab401382620e8c025800f050e004c00c80750a8e3d645678fa90172159409480ad02df11a42ef84c282533ca415a81a28173003c0b7829680eb0e8c0988013003202e400780b504ae012c03a886720e6151c7ac8fa90512315c094827e80eb07849a580748033004c1d182770262003c05a8257009642bc99a907308da00649c2827f04e201d428c85630bbe0596366868480eb07940f688668033049c28c830b0bbe03e2009c1310746)))) (q (q (ReplayFast.packedGroup 6 0x1eec40b83be8323064482e450994e20efc55044d989f2499c06b44b78c7e12763fd858320c9124e35b863f212d0d561aa8a5088571f7c494440189f2202c4028f310f7e389449483bf8aea16d436440b18c7e02c21dac5750d6e4b1c91a43878d464c6c1b9c5090d2a1a5c85985da86af1a5434b8c1686ab2cb448842ef85da23dc66342ed8d464d5c1ce850885cf1adc31f881285431af472b4191a56a04ca058d0d9234102b61f18f0c80e319cc1ab4039807215140078071274e02b477b85c5054e218c1be826f05ca064486240ad807201c49d386ad0a8a174c35980b107c20df429e81a1015a0ab416b88e705de15b416d86870c722f343518ee712fd02b61be80ad02720bb20d0c4d90d1502b6056813985424312056c61107c21ab45e6837d218a045c05640b1807201c405882ad054e174c00793a70d5a15148628139025a145469782e703410bbe0b08eee85af16b42de40b1a18a0a8435886ad0a8a02c428a42a18a8a06442e240b18ba6003c37f82e521ba0e0440180e127120682038c039016201c435685451dee13042e986b10cd600d430a8e1280e31ab401c80b10d62151435185d307d218548628139025a0b5c1508515085e34bc03882e70a5a202c3e091cf27ea1e343f38a43153e118c54e42e78556151429e8e3b1406162407083b5252501c62a2800f0ba60b9c176825700e21c6c1db82ef0a5a398a177c53d1c76162420042d79eca1452150c3670ba61a8c28a842f1a5e0a8429691cf14864c9c54f42a18a7a38ec50185891c9102c601c80b10d5a174c9d386b10a8a3bdc15390c5022e003c30a882704ae0a8417680710e3614541db842f05ae14b446542d7a81e0b4c20088228543151477b800f274e0a9c2e986b10c2a209c12b86b306ce4654150849d070e0d5c06f93970a2a16b401a842f1c2a457489042a18ba618542a2940f05a638fc01a8e1281631ab401c86b1218a4e9c00785d30a8a18540d0853d0a2a4a1471d80b10dfe280c2c4882505de0aac31b41a18a5a1752058c545001e145471d86ff0b1220941da82d70dfa0682056c00f12f60b9201cc6ad06e60d5405686b1016206c4359812d027200e41df83e1053a4acc35182a110ba2014712882f245a1cd21dfc37d07c2003c344826f054e0b9438d8255076e0bf433043558d5a0dcc05686b1016206c4359812d027200e42e9866b0c2a00d41f085b10d1209bc1538811065209520d8c6b3092616a2058c373007202c405686b108561ab435983e10d46003c959880b0f7e201471287f90ea20df4096811711ca12dc1df93d1032a11fc0d8890f0c724434211825712020b92058c5d300720dcc05686b108561a8c30a8c3906aa2c7c9fa87fb086e1b8c52180b1148d10ae2d486b30d460f848d385dd085645c429d45a9825a1ccc4ce8bb2815b1ab4056442b946e28f44858a0f147215bc2d44355948a2a2c4928aa309d62c7c59640ad8a320dcc1f0842f085623c405686b300720d549fa82a195162a944928a7314fe0a845164355a60e0dcc1be80390a2e07fc2248355121a0b843f6490d85ca063c1db86611d4e0d6c2b184bb067123c6056930706e610ac359837d0072146422483e11236168c14e84c100623cec0b381c30762080c67b485d92462a845448a71145229f4150c2230a0206a41504735a4d624a225bc6a30bba14b435188050f4e14ec4a0442b801e1ac425b866b0ba6185401a92b319163b3421545b18b461cd225bc4b70a3113061378bb2896f0dcc05683e1179a174c84286b10c2a00e4007842f0692168c14e8c8908571a8c73191cf073a273a056c3730d621acc76686a307c22f3440591cf0f7e02b454441b1948a06c49158a8a86e71ab42d8800f0d621acc47883730b4614b442e8117085612dc04d890d097912de29686a3100a38943fc8751053a12dc472842314664434773442b90ba045c2d886b10d660dcc29684c10856258e24987328857003c4bd842a921b10bc48a485d8d620dcc28c842f0a5a003c48a44c18072258a25bc52d0d4620144868e2504ca23921b9c5b111e200e435886b3001e25cc09c891b06e626544b88f0b0882124425b84c086e71a8c00792b30ff61f240968139022e1acc34482a706e621744bdc25711950dce217851312f60dcc12b80db227125ce2d886b10d66003c28c842f12364acc48a4971801e47fc4ca80311e160a9c7b38db90dd207f248dcfd91682016c7f38f0b041e0082478c5b100721ac4359800f123625c408b86a30a5a232c40282571c4a23c44c989a1133e2624960899892e300e42d8891b0d621acc00785a30d46174c296829d0c2a1fec64487c912e2405c491926b151125c612b839d11e2259a48dc6b112e20b4c08b800f2566232c12b891a92e31acc00785d3260e1464236842f0c2a245435b8b1112d34e945504963801e0faa2d8c6ad0b61250651b8a3d141e242c9968a3890474fd42e9882316c524f64e289af284223f2465c6a30ff61f2480b888f139d16c601c800f127a4fbc35885d50d6e16c44948a911342292412b8cb68bab24542ea88ca927b00e400786b11279175635187fb0f92245480b85d5086e25f22eec5dd151124f62e98519085e1bfc86189150b631adc49489d7134216c4524491b8d66174c30a800f104a246c1558915085e14540ca82ef070e03342378baa9237) (q (ReplayFast.packedGroup 6 0xebc1f08260879f0fcc2b889e70ee5098601c922904c24cfc1e7806d075d0f3e4d383f30d46271c4de42618d5a0ebc1f483af07c200e4914933f0d6e1a8c1e78f1f25b21f041308817102217521e7c039079e4cfc35b86a30f821afc319888e879f48a490f933f04c20e7449f876f07e606940d483cf12991756340934e879f1a8c9768564875f00e41e785e90d5a24c44b3825f267e17541f183ae8d871adc3518e2d0f363b9a1d7c6b704be0dac35189a707e6215c4e88c4f1c5a205c1d745e98d5a1b0c1f180390bd2200c83d8f1e90230e9c49f480380724cfc35b80390bd24c643518c4f116a1afc319c81707361d8c1e086328d8700e42f493190d861d96356933e8d871adc45a89bb24fa1b0a2f4c3c1125d175635b8967138a1a8c47e92d9101647244e887af0d36171c4e78f152662194423f82f1219a02dc2ea43cf879e17a43b287f587c2269a3b2c3cf138a00e498f89d50d46437a319c93f0c66230a1e7c5e907d217a43b283e100721fd401c86a30d861fec3fc82610f921e541e74765807248a42f483e10072487c3b287f58d7a1fd23b2c4c707821a8c35f87270f821eec01c893f100625343b28117073a2422401c6a310161ebc35f87270352508c788839d269e150445447df91d6251c2d8894a879f0f3c4a345e98bd200e4498896704be27541b685d305161a8c96c8c4f13a21f9c33e8639070a2b8444087fa8bd3174c01c828b263217a2361c88f26720f0409188ea8d271adc34c8a77085629a2326c983024623ca2f4c38504d6177630e8d388bab26bc5a089c0898f00e487542c9a00e106475242c38c7e17a43f4867d05920b0a01ecd39059e2db4794818f032a065c6068007193231a401e8cec86a31adc1a8405d80ba2dec5b38b6480bb0b2415f82cd16e100e600780390efe0172232c1a925e5112673191c90b8e457a1c3c0e103f646f463e43738b1212342b342ef8cd638420adc0cd091e07f2097c5a30d2501d635b84b680bb01d4355803900ba1ac417740758d5a003c01c86b1027a0f0c02e863723e201d43ef90e7202223e203ac039001e47c4358813d0786017431b80751f8e15e422e864c80eb00e4007805d0c6e1ac48f886b7027a14ec1b987311455017635986ad00ea003c01c83c30d4647c4358813d025e01743ef864702b6003c8f88647001e26542b686c503c720643e988f880bb003c1f0813d23e21adc1e186a30ba6078c02e8fc725b64c720f1c00f23e21adc2ea412f8072003c35883c3025e003c01c8bcf08ca04f203ac0390d621ab400783c3027a1a8c8f881e30fbe191c03a815b88f23f1a03ac00f0fbe47c4323892d0ba601d40ad41e3801e0f0c09e892d03c63f1c00791f1263a2dfc3cf41e3801e04f449686bd0a76078c515415b8ec20fa40ad838711f104be00780390fbe04f48f883c3179e19ac224800f00722f3c09e8647078604bc2e984c71456503c30a846f1951131e32385c72181078e24a873103c60faa232c039001e47c423284499f8e15e422444658072003c8f8863f0b8e11948608a2a88cb47c47ec856d08931174263412f825e112435980390a96003c1e1863707c6051c08d8ac901ad11260078039025e1772177c00f027a003c1778636825f1acc01c800f0d621124097801b00560f8c23244498d661ab4224412f878604f448f812f1456146e21b86c3175d04be1e1813d08ba153c48f812f0dca08f4452846d1a21112600780390d6204f42a78448878726f41e188c488932f343518fd1239d04f646e83c3139d04be372812f089204f428d47dfa3de27423b0c89f0786259a31bd311117d177649685dd0d7a440c4da45dd878624b445f86bd220500e601c86b10d664204428887901a600a435185d308e2216459c845d086e2c148e74413886e4fd2187d08710c900e6356830f07c200e21c3c8690fa100e63588039001e0dcc5348a5b136a260c35b85a886e710e448a85dd0d460bb435b837313410c3e3568039070e1ac4209830f001e10e45e6871a861f2f3435185d314d2285c1f9830f0eb9104e35686b10c6e104a38dc6a3239e0bb44e74413807229a452d8a650b4e1acc5254305860a40121c3c6ad08260e1c01c800f179a0ab43b0871b13691d8601c838708260ab43ef86b30ec11fb627c8be08ec32f3400784390ec222bc4c4476188722f3427c89bb235e26644bc87610f211f7e5e68a5b130616a62e385a88cb34a2c4de42ad8c220ab4342868d0cb223fc0b0822f076e08542e0473589f24762209c039001e104c39a86ab0fbe26d44b387ed087222ba3efc0390d56003c3ef871b0fdb1af451480b314351f7e52d89830bae285a39ac6a90827003c20989d512ce275c4d383f30d621bf44e74413979a00e400786b108261c6e21c89148dff0fcc37ec63f0b69104e5348a5b14ca260c50b83f3082518de5e691028b6b42e495b45b189f23cc2284c6b71a550dce132837285df10e435182ef0bba473a1c3c6b3070e10e42d843878d5a00e41c386370d6216d45448a7115423e8c73f881d0f261eec28446378c6e1ab4534463794a2292c2ba83e91222088c80583e117710e1e2d886ad0d62003c1c385b5801e16d417785dd8d6e275a2dac6a305da202c4e289bd1f46275a2d8c0390d5a294452586a3076a29a22d4c2652391169e2d387d50fa6206c3f480b08b07) (ReplayFast.packedGroup 6 0x3aa422e82010f3d0a3612580230a5a0a344af8957129a258400a88eb21d6088c2b886a711f630643dd89430f260a3c3908946851f111c7aa86f7129601444ad428d8d4e092c146852d0d4e0a3c00a8613059e2a144948223183229243d58a6909f63cc2167c6a7059e0ed43598a6a859f1a9c29687c10f76184c00a857124560a4c3d586b30b46151c7074293a4d6242a147c6a7154e0ed43598a74849f233c127428d8a5a008c53d802315de2a6a028d31d0f4a0142127cf55049d098631889d0849f111c8ce89630a31092e12589c50d5a2a4407186b1151109365258a610322296a125c6ad0d6213c412586a713ae273c74085750d6626f2125c4f1049a26641258aa0849b13c412289a11c460dbc3f78ffb0f7e2f341f1912b1251092e1b79190848b13c4249423b8b663b6c3de86b70d2e1e845508ea914ed087669a82cd057e2e2c6a78f2920e2307c18d8d728403080474540618aea0182102d07f259502ee2ba80ba840310bc0f6c7a90ab1042e35284b681c71a9c03a40dba62e178205dc5b32012297a039c6b709f23cc41b789650ff6136406b843b08621d1408c839d1c360c9412686d70dde3db47fd40619f462efc028c81d0f421ef41df4047871e0fcc10d403985224d7402840278d4a1a9c4d940238ba600e41008023004e005c88883df109e004c44181b307ca0fcc37c883880471acc358820107ca018410083a100c208041f380130072174c0238205004607b477980728047174c01c80610402004c149823b07be011c10280db0176032c0118f890c323de482140738ba600e41008013052601cc030823b07be011c10280db0176037c5e683e71e42095c35190c501c64f4425084c3085e3112071c257117a112205dc0e303da200433a841109ca0edc2e080bb0b79036e127821c808f08040308073052600e42e9804701b6195c9cb81ec81b7004c1ef8229179a095c73d90c501b6013402a84c30891036e2e982571a4e0c8c32a87ff00b61122023c0390402004c1f3806107be08a430f85d30476095c30b826b070a181463590431dda011c611828f22b2349c1228b6b1aee0d8c06d8d9f037e042c66a4229849e3dc2030c0730526080400980390ba60f7c1d181e907ca0184102822901960984011861900ee092a011c023125d0986157821c8453038c0f6867509ca2302071d3870c321c2a030c07304020e8c1f283df07ce0a4c00980390ba608a4146806101c60edc87a81890b89018677082cf005e0c1c03083530762195413043b198fa07b49c3849e86a7056c46088d3261e0e0c0f640618c2e09ac1c28c5b19aa23ac030893e859f3a2418583b701b6037c87a91ea851b08041498073045207a41d1812b002618c431a8255279234bc26f80311baa098646988c08453080403983a307ca394c1f38293002600e42e9907107623dc4318802f055e00141918619172208a490394268453130c947868c8173226405c88ea80e71ac4359820107ce01ca0bbc3c5117d01ce039820107ca00e4100801305da0f7c011825f02ed08769a682b306a607b2011c96112b6257449f86470045081630b815984d60e142d3407384020f942e986a3007208040098073022e0bb41ef83a102b2081477f8229043a00e4100801307be0e840ac8eff05da174c3518117040a097c157861916da0b3c69c8e8d271a33b420c8d3e84533dc410ec619049508165e6889912c223ac4a5893f043a2fe44a6876b24ae250a0acc2ed0ba61774135838504c2097c4b0895b0dfe24fa039c201002600e41ef83a307ca095c176807302b205de96c871a82b325844ad895d127e191c11440b9929605644a34073807208041f283a30ba608ec12b83df0526004c302869b00e602e400d824f1a4e195c19e9287076e081410985c081730a340268055098615340bb40738c2e0e14039828d1ee202e234dc201074600e42e983e504760f7c009869b0036093c03c861920863c4c9c6928680e7006c1278d27208619cc039469b851a015428c4605979a1a6a149c20107ca0a4a2f4c3c511710bb62f4892e85271acc358820107ce00e4176825700260f7c96c8bcd0d36181489291c9102e171c1498aa123f60dac361460591e6264c4d08989201a25e2176c6b30402181472983a3022e004c1ef8bcd007218cc3b7825f0d620bb23b7c9931342262416489828c0b1acc302471b878a237a34dd22112b5181610083e70c0918ce4a88961128e0b244a546058402004c01c86050bd218cc12f8c4f102e0f1447188d5118a0e9c458463387be0802302c8850d4625444b08edd129517a61e2889e8bbb257c1e288e08b4f19ac2d3429385262a2a2d3c0351b6d131e5118a1b076a28ca176c6a323921fe434d85c70f2a143452d420180722e0410042c3a7de068a130c6171a710806356826105da275c35b86a30586131c4da843927ea274435f8e990e361d8c34e8201266218144d344c78c660b0e01c82ed13ae24c44ea82c305171ac44e7426180720bb4498896704be174c14589d70d6e0984263836b0bba17a42d345dd870a17722d3d04113690bb601c933f0b4e4ce435b82ec8b4f169c319c2610072131c2e985e88b4f00e499f85a723e90bb621c82ec8b4f0f0401c86b10d66256c2d3934e8bd315142e285bd110e11a22eac2f30d7a38b420b8cc2875f07ec34242618d5a))) (q (ReplayFast.packedGroup 6 0xc47ae844305c21792039c6b300e5042e29f93e880e71ab4358802700e6184c0b180512346036c00a810b02a6076416789bd135e275c1a5c4f905a31adc95e42cfa346076400a82cf131229dc51b89130d6e10d404a8123101649548c0879908fe06942b48496859f468c0ec80150c263edc12b81490d6e1a6421541d9802a184c25580db1306292c294891114d228d41448ac10d7e1c9c0ec8c03083a134412b8fb683b3244410b846903aa30d40d285790aca293a0a9c61320fa0d2c3428fb70646195424a82d10ffd042e1e1813d0a9a4b42039c6b10d5a01cc0b189b513ae1adc4ea810b139d04662178e8a815b11742ff84d90ff2049408c85d10b9e1e8436d8bbf0a4a1c242bd815280e71ab40ec816300a201c68d1807100e608cc55386b714ea299427c8a9f08ba100c16780af0dc219ac01a8d15083a10646d78dcd232a02b2201caa70d6e29d453284f922423302039caa70d6e29d453284f91e62249a038d1a300e226645388a5b10ee21cc0398aa080e301c40718a7680e301c41614401a03e4f242b1432188324b7a161c45d01c629a487c8a4880e30b0c8d18321046602bc1b7845d00e2100c37083e30801100e534852d150a2a3435f80d7085e1d1c1ce89cd098501c61b7863f0b6a106468a807119e50c8619082d3256600d48494321a6ca14b403a89291e6229a2161c0e313410766356816323e20f0c3b08bcf0c6e04f431f86b709f2153422e81d9257a28aa0ecc0af1c0201c41b78daa815f4f240574163804e01440b186b10c264efc3d58f3f01b61c647c1803107861d8409e8a2b08ba1ab400a91f1114a12ac35b809507d62afc3fc87a10e7e3f1c91d858d0b1243ba0b1c6b100a2058c4b389d506de26f401389cf03b215149f489af274e13b447e8e23012a1f9c3f487430f0e1f4c19084b502660bc423f863513a107660b189bd139e27544b381d90d5a275a0ecc45d0c7e16d495b83ed07e61fa43f2892d0f421f4c1a2873f01de15b47e382950aca06ec91d928682c71ac43568162823f18ec2e6811e82c7014401381d90a8a4fa49d382c30d4e058c5538929134229241b784ed012a2b1499341638d4e1adc201816301c629d2201c999153e290c1b7932682c71a9c35b816305861a9c35b87fb0faa038c4cf8a47012a117447c8aa3226a30ca0ecd1f1179e038c09e40278d66008c02881d90806009c4e4802314de48044818233077e1adc52a88050f3a3ac45df41ed89f215e439f8e8b0f3e10bc0f69206880701440ec802313924e9c90041d980462724537892103b229541df84f90d6e3cc20ecc023139248044908997230601442a286ad10c62a6c51f86b7012a1afc393840303b2045c28b4403842e106497685be877f1ab454d41639246249c494890b0c7e058a0a3c54d0236051c1df4401806a468c5e689d714ee2a845348a33154a25a427c838f0b9a1fc21dfc0350cd6321a0c1cc0303062cd2147c56f051d09b635d826c85873bb418e82c2869b191c773431b954a25d405b8aa0860f184c79f86f51ebd092e24a93d0815f4c5c25e40518d5a1acc028824b151e1ac40579229152229b435b89c500462a1c309891f060e052452843078c263cfc54886b70d4e4efc38c873300623cec8ff81a514460a363f58804815f0144536824b151e2a2422e92290b460a740118a87002a184c06d80af0a8e37f2057c613123a264c9df87ab015e28f404a8c34816f17341a640518d5a014405b828d0496275435980231392005447e89d7057626f42ba86b1139e078c47d8f1f0f7a1e84754891b0d2208ec61041e383c648b2028c6ad051a0142149d1a324d50a361e080b6851701344e540b78496008c14580b7139224c44ea86ad0c26005447e86b313ae1adc4de8575051a468c18d89b4851b3cfc4b38719077e11544d7842f09d648ac7f78c58816f1ab4353824b004602dc4af8957002a0a3435989610d6e1f7a146c24b12be0a2c359802312ae00544b0894b0aea08ec4a184470dee256c01d84bd19563c7a11dc4eb0a1102de145823b0d661ac4146824b052600542088547060e1a9c21880b72566100c40584010e4a292c4898a3704464b7a200c6a70f8210042c18a688807184c79f86f51eba00c40ae81bd1b72100c40093b90d0d02de30980db002a151c3538fb71236178412b8ff711461a4c31a82f11b26112448980b7146d1126353845d18f62ab43e085828863184c06d8f3f002a151c21883110ab211240b084b70ab2151c2ba8e0f1e1635722acca7714e2286c9ac8a728893151c22484b792ea362c55044498a8e15d470791231d4e3bb45ae83b68877200408644318c26246c8f944118c9a1dba1d8ca6326850a4e3538aa7076a29d211dc6b305160a341df86a704960ec43098015277e1c6479f803108aa10bc20891ff179a08ec2b6856308fe0a4c4c48a371322244a149cbcd086215d44949255149108ee3098f3f277e1c6401891ff179a1ac400a829309d608ea218c9a112f225f42ba83f30f6910463b091f1145626e445243b18d4e2a9c1d88a74877f111c8ce8db308a90ec661c850886a726fc54a85cd0c8e0d3218dcfa310150a3635386b300462a6c1da8a6e85170a34356805193821acc4eb89bd00a20a2a146c6ad05190c1e31b823d114a051c8c542cfa57a291a147c4fb0d762462100c56f09f6) (q (ReplayFast.packedGroup 6 0x1ac4549845d00ae29540f684f914f61cc42008a3f240e113c9578e8b1b461e441f0857f0afa105c20e875900d228947b781230186431a02bc545274e0f8477b89212362289429e8c8f14f5011e005801f0992008c1df8023001629bc0118a870aea1b040118a8707d22484111900b07c21caa00fc0730016007c02b807513aa011c5a8842f14ea299427c82a112c9011e0068a9f01762a8c2e68027276e0bc43568301154e00d40238a3080eb02dc0058057001a09ec03a82e100ae02c45a8800a8163002c05b80b1085e015c13d800d00ea1ab453492b3251501d607185e5085e1adc03a928b14b501d68d18074816302c417080b10016015c5a8842f016e0034100824d14b60f8427c8f331451093635682c313ad08065a8842f001a0f843568a6904022f344b240b18016015c00680b101c726f40718a708163002c02b8b51085e02dc8d1800d01610806370936481631adc3fc88050ff61e5471286e31cfe02c452d40b780e6002c00f8057001a02ec01393b705e21ab405b824d04021a9c4de40b79542275c55280350d4e02da126c00b00ae003400f80730a8a145498b80bb0d82016433582010d4e2c4c22e89ce8403002c05d800d00b21adc24e40bb8982009a00fc01f14ea007c05d91a30016015c1708a6d001a0914538401f8176151c0058057001a007c61c8201148e29945478a9f2642117498b8df88403151c13d8c3916320034100810d1486008452d42018a8e30e458c91a3001a44d45a88df9085e14a47ef8e7e803f093400f80bb0a8e002c02b800d04f629944ea8a8f153e0a845538201154617342f2845d085e4c5c66983991a8108060068a9f14ca0cec1008a8285d711740998d41073a2742126c01f0176002c1758056821b17942a3842f262e11740868b0b25162942086c45d021a0932175c00d16a210bc3568a69152225a4086c4f101b1007e05d800b00ae003400f8a65151e018454f401f8d82002c02b800d003e19ac05d91a304f6016408683b5151104362f28547262e3a5200fc00b00ae2d44217800d0176007c52d8f471511007e005805716a210bc00691350d8202ec31f83e906921b042d185471c0e007c6fe881723fa14a205dc0bb021a0b863568a76821b02ec0058057001a04343568aa0821b002c02b827b1fca02ec08642d188ba37e2086cb51085e0f843568a9113ae29245198e170efa3d4a05dc00b00ae003405d8a75137a29b453886a7048902ee005805704f63f9461c831501762a3c32f83f31cb102ee36086b70016015c13d8fe51872003405d8a89139e290c8fd810c817702ec07189c483631a9c249410d8d4e42f202bc023077e043402b86b7004629bc52a84f9257a28fa086c023077e0434039854500461ac45378a990c2a2a4c22e863f1bfe412470941478ade443a086c02300ae2a6454383bf00461ac40864057828e008c0398a6f02e60aec02b81b10d522a6c35b89c9124216c452a41b18d5a008c54d8a99152629bc00583e100460e944e48a55144a04f627c813c80af1ac4005807300ae151477b826f09820a9c01191830c2a1ab440782eb15362a5c8628187076e0954180866105a1051e1f4800a827b117431f932907e6205c40c875b0f421f4c3a58f6f0a4a3d2c077405780160fa40118a87153213c402b85470d621854704405780460efc0118a6f150e1ac43608575004601cc00584f1028e18541f08057098206c409e930701ba058401884c51c16454c08a42d194de24845128bf914f5051e5438a6f1526064454a413d8982015c0d8930700623cec1a481c280e701cc0a38bcf145613b45e7800b001a04f41f086ad125a47c41f98648828f002c1f4807300160b44356800d028e003409e8bcf23e218fc1a483e1114a0f0c4968c411f8d0b463ba800a821b28fc5378a9309de02ea039c0230e91014622e8252804f15141d68f8280171ab4005402189f24af2005c6b3001601cc028810d267e4d6c35b8021274e30848d184ff26710086039802700160054358861b015e1eac99c861b04d60e14010842f151a369c2d384951e31043603990ea80171ab400540c19e3e308488f848307822702005c6b10015008640a804480171acc0398051004e43ac005802126b603043c48c21021a4ce20eccf13270e16b2086c4f905a24cfa060d35b267e1adc92485c50b8215142b691a3267213e406086c50c721a2c78993870b5a2d0478f834d1e62273a060c4f9102e20643c987a10a1a2efc46b4021a6b64cfc35b85c50c3615140a493388017009c028807321d6076411b822f24924de4005831d18420254010938727163cbc1db818d1caa11bc0604021a492025410b935b267e1a2c824832300423c7c99c810d086a0b8427c90e885c3048c1b589bd139e117460f40218d1a1a2c11b822f0a8a16f41c581a101da008407084450bbe0d8412a8f82821b252c498895b11f240f43e8400b846e08bc0fe800b270e4e2c7978dd105c20eda005c23703fa08bc34591bd0016043419183b71e6e0b860ae818d07d616f48a383dc83b34de41358385046e4cfc35b92490c36076418e8c21012a308a0ecd2490f5607648d19339098610bc40587991cfe49044de4101820250aa167cf7524a2179401691b283b3029c02685e2830723ac04a894282c72264475895b1286117404a818282a74c3c444406f80de) (ReplayFast.packedGroup 6 0x130c517828b1de605040ad87ff0d15018600f803d000e002c1d18277004e0f941ef8013001e186c030877701050186003800b007a003c30d801307460f941ef906f00c2020e30d815880c30b4c1148166807b007c005800707460a1c1f2803d0a2e0184041800b001e0e8c12b83df00260bb45e680b902ee17a435283c5111a0dac26840838b7a17144e5816e80c30f94007804b8c360e141358db4807b153400f800b000e0e8c13b83df00260f940078519266a177c2239317007a1024025938f076e4e348fb83630d0d012e00783a307be004c204907304620bb434680610aca16ec04183c5009501869c380610e15020e0b1894a80c303e473d8456807b41cc1188257070a00f48218f7104d6169a01ec35105da09ac4a188eb03062b1c268401f807a002c0038013003e0e8c143827707ca0f7c00781291eb205840ae8fa91a660ecc6dc8061010602c49c285a3053a2c8c6c88ce51bb60f2c26340b18bc20a5c29888c9167e03b2041c0130bbe04ba030c3850c3617847ae82fb270a06aa01ec00b000e004c00f8547074609dc1ef800f266a145c05b815d1a65007e00580070106152c11e83a304ee0f7c00983e5001e08c400f803d081207845be8f131de64e3494383b7029e3b24061892907e6241a01ec54b0462177c0308c490462152c11e803d01620edc5be83ed110a226c44b900f112902c675a88c880c3177c11883b30a9608f4464803da70e32ba00fc231070a186c06d81e116fa04e47f0400780160f94011801f14aa002c0098a9b14de001c35b811701ad001e011800b001e265c00f800700260f7c1d1895704ae1a7c623892115262a6c5378a2506d613441a98a3f0e0e039453d86391881007e00580130162003c1ef83e51f86008c4cb801f12422a6c537872b150e0dac36482232229007e4a4894f11d22564806893a800f002c1f2800b001e185c00980b100460e140608997000e007c09b89571e72410c0c383b707da2a4c54d86fd1531007e00780071e42008c30b801301620f7c00f803d00c2470c2368f59136e062c2e2406180460e1430b89572086063c7bc83b701960cf201ec02300260f7c0078007132e0e1430b90711e723ad4026872b185d007e6238013003d001e011800f132e0e1430b80b1074a0e8c030895718b641c40038eed1d720c5c166803c80c30e8c08b802300260182060c00b016204ec862800b016204ec72983df001e0e1430b80130046145c28c805528ae03048218197031e07b2060c9491256253c4ac895312aa15d414c40b1801e008c4ab83c511b101865438a93153628745378a9911ea1e4200fca8715262a6c53782e71531002e00583e90d621acc35680c100c2007c9ad80b126724dec22e80231126002c99f83e101c6041c61084351d623a2a083c45d267217042b68bbf0f461f5447c8f1f16aa046426140e381c6018411b822f003e4cfc9bd845d020e308421a92af1d161e5c2b687d513ba16f447c818d1e3e0edc8389202820f038c0308237045e007c99f937b049a16f42b68bbf0f461f5447c8f1f275e07ec083862e849b0184071822f0016007c4ee8237267e4dec0c685bb076e41c49018f1f11f21f5c3d2931d1b4e159c1b9843b2129030600f80b126724dec9ad8023112622cc30d85e1085e01cc3b240b180460184071801f1126002c35680b107c21e24126854526f611842a2822f07164fa49ad845d0542277406042a18a8a08bc5da82370a2a4fcc79187ad1661030699f935b1b4e15e415081a10d060ca42de863109ba3c7c06086471bed0a861bf85ad1b5a105c6e4424d8c3602c6834908a80e718fc27c845d1cfe3a2c06c87970f2215fc27a877d0faa38943ce847d01de46848e2852480c3002c1f4800b00da1ac4039801f26b64dec35693392452018499f40738d621ab400f807326f648a4005933f016209d4a0682a68163007c039922926b64cfc2ba937b08ba002c05893e9184213ac91591170f7a1ee41f687a11c4a149c916814f1e3e3da41db40b1801601cc00f90eb24524cfc05887190f561ccc1268285006205741f080b7816e07b2126c2a726f502c6039801f016248a49bd933f00160a8415385df050a308427582ad05623c7c126857526b50ac60189229226a073c2168da708fe3f4c9ad42ad805a1152153cc2126b615d491587bd0ef60d942f242a1a67e43ac7f28447050a14640968733065a3c7c126856d17ee2654344424d83c64d6a058c6b10162002c0399069003e186a058c6b1001601b4005801f00e6038c05885470d5a22cc30d80db0272448c1c486df285619cc33c413981961b7ca159122800300045f8847318ca04e4664420189e2443a09ccc6517e6315205bcb37031a0acc46840b18c3602c438c87ab00621ccc79d815d0bc602dc35683e1065607b4359813883db066478d82b1119a0eda09ccb371e92416c1018b6b22f23e82071c01f21d5030e48e891112523c1448940bb853a0bba05bcf590bc502c6142844d0bcd01d613a85e480e7008c449801f801601b400f4047808e3fd202bd35706aa2992023ce9f213d007e00f800b09921ab400f802313921d24005804714de2a6c0398a9500ae295427c802307d20ab44908a93024623e450a850c80af0df40118057054e09bc09c82e480e7008c00f8a6f13921d24005804710de0df433b82bb0982))))) (q (q (q (ReplayFast.packedGroup 6 0x2d450540fd8392343c50280bf01b70d2416940bf9f4a27e46878a0d092a1cc425e84bf03fa25bc02789cb01fa1704345856d0c72117427b834513ea1f0c7428a0101a2405a05ac0bf016a036c50086a30d5228341f082a30d7e278c3b1811913461d2c7b781a905e2016c4fd411987ca02d64b7836f017e02d450086a301a238b4178810b911618c205ac0db12de042c05a89fb07be004c5068677001e0e144b7836f0546103457992050d5e27e2085c9a3017e488c467860f13ea1784091842f26ad036e00680da817f1adc05f41078d3a0a6a05dca0d13c6072408380bb0ada3f6408540bb81760f9c4d1838f03924ccc178805b021703e4034896e820f278c1f389a30d4e283435e89e9021615b408390bd13f9042e1f389a30d4e1af42b281a50519041e2b6858b141a0a8c977807113e902d600980b5141a03e41ef89e2816b003c33b8315070a0f9c482893506da004c1ef840d054602d44f48837012a307205ac9e3062a283433b8495021e02d207cca0905e618f407c89e9023e041c4fa86a5259e18a2083c1291412047c31e82f3025e280408380f913d20f2418a811902164e1425e847f1cba18a4575868f08e63eb2094ca090252041a08fc63d05e604bc50080f913d210bc223811f13e904be06881448253282408f89f505e618f433b83c9062a1b0435b8e9d140203e408c89e9270a111c5748d891b0e0814335860f1269047e31e86b70b1d041e179863d13fa13c433d863d0fce1f943ad87db1c4a3554362869d0ada15c41e9923f13f502d605a89e90d6e17947f2842f13ea1a9408389fd09e22a3484b80bb13f5041e05a89e91fca27d42f2842f0d4a1adc40587991cfe27e47d2914b13f502d635b80f9020e282408c89f5086a02d43c5847682330f2418a811913461a9c7f289e9023e24149d391e4823f1adc27691d721ad046633b86c10d6e003c7f2826b070a27a420682a315e64c9a087c635095a4112083c10713fa13bc58e80f91412041c2f0842f0bc627f41e483150d6e399c122847f053e2812083c9fd09de03e4504810f020e003c8dc8118820f0f2436086b7126a3c0494c810715c5043e276810f001e183c08cc9a303622812087c2570cee24d430d836d27d61f9c3a19297063e0bc450485f70c61041e49a836d0cee0c5420682a3070a0afc6a640f98c7a0bcc07c82f308fe120c4fd85630ad23fac0d288170eb61f6c31383d281f33f743ed87e7211d03b656a831d156d039635387fa81c70f944b740db87ca488a068c26504be268c0078934818b1c7434540c384ca3e1205fc6a9141902ee31c863d015b2d04504407d84ca0e3c179903f0f861f343ac8747216a0f32038d3a707ce4792012c5f92091008e4998936802f16ec8e340078d62001a005d3a1011620d4441884f107202fc1f98270800f002c0078007002e031403b83e5274242dc00980d301a2033c44e8675011a022c41a8b6f10f9002e35986b1000e008c4388b810016132430990b7004a1014069802908e2022c43c8859017e412a012c0071702034c01188710c2642dc068867501a600a4238808d011621f443c841510b1002e35880070016009485b8173074a02ec0388405214a212c8d1807d1042210443c885910aa4d94056886480e302ec0038b81057605cc1d2884101860f8403840c390fe210443c88591106213c09e88548177001c0118871216e421c2a290a9274e02ec202887f10fa21e442c886510a220ac08f884e8177001c06980cf05ad0096003802517021ac405d40bf9a6221f205dc6ad000e034c01188710c2642dc06893ba804b1ac400390b710f221f442c887f032221aa005c00b0d62003c00380d301a2033c0628025113a4a1c00981b280171dfc003c6b30d62002c1f380068173168c05d401f94d2292c52785790485001e00f800b0742001a030c94712c224fc4ad898712b900f6773831a800f007c005800707ca00f49f7801307be2f3408b800f00c20adc09b85e30c36179416780b91eea304c217831127e2217c041c9110a5229641448c1480c30f949f783df0026003c72982ed0bca144c98b804b0bd20f141b588e3118a237444688b108ba0fcc04a821d271a309a025c95b129605f422c403d8016001c1ef801f022e004c1f2800f1fca00f4095906f0bca10bc98b84430c3605b402580610b8a0824154818513ba0abc1db40618c3623042b681170312018404180bf0f22144205fce250f3a02fc53b8bbf154102fe3628e970c720fb41f9868b076e40e49a240838ada186c52d8a69149614a44c181e306d6298410e815b1e261a0c5a085ac80c3251c4ad86071295012e2178bcd26ae29a45288a4b12222ee4792403d9fca045c00983e5001e179487f844b0a9a012c45b8ec3021e00f42de85c508d608240a98f9b1fce4d5201ec633047a05dc05f88d511c60b24462401f8016001c009801f007a018404183a304ee003c1f283df20e6009c12b8bcd016202dc12b80c1979a03040618a7700422922061c6a5179a202c3cc836b0186244c957890a81871a943fd8745064a1afc3b684d1146e283c06b83f303a2107a060c989004225f205bc0b714d102e62379049056902de5e68911146a2ee44c1828906d6134455d938d156d02c64a189470042252a041c3a3050e09dc1ef83e5001e202404185df20de270c0a081668107) (ReplayFast.packedGroup 6 0x88c21780ab13f905e600380d10026283435b904082e305cc05a410f807627ea05ac10f0169056e5fa815a82bb001c0ab414f8d461d3209fc45d1225047e4a5817d113223ac22e89f08017004c00790b70366002a08ac02f003a0a4206cc5cd0c8e0362086c00713de0ee41de89b1001e2512077c63b06e217c206cc2f3072a04fa05cc20f02b607ec317407389ca1b4c9b9406f9de2168a021cfab07d2010a02bc6a31009001613d85e304f61794077809f01b23f945aa808f000a00340369317045a10bc264800f00ae01bc2a3854d032e16ec11782e501c20d84155835f0daa01ca037c21700d20f84036800f0212468c0038157249e058c27c90c702ba1f44175405784f61794006810901de12ec7f28b5500da0f841f484c9001e01bc7a681150b8a015c0ce8fa90ad202e4356810d02ad0456036842f0a8e17042b68115021101be13d85e5001a04240778fe516aa01b41f0842f07d21324007806f00ae17042b68115800e493c303816280df09ec2f280d9001a0424077809f09763f945aa800507c201b4116842f001e468c1f4811500de17042e2856d0a9a047c1728199029e084c07082ab02ba1e7c291816282bb1e4c2858a6113ea0ffc50b411f8ad24d92037d317001e151c0d1806e822b4c5c0078fa9022a151c0cd806e822b3ea44c585c481df003413d80d90672001c70f80ef0bca01b47f282e5022a45342a68cb2822b03bc13c800d04f6036419c80071c3e0b9400285e507c201b41168443234a0fa400786b5023e0574735822f1caa038417e835d00621b5408a858b0385057619c822d1d42038417f835d0daa162c45e411f80da1ad498b8d6104d21bcc73a8195021201a45f8811b88ba058a077c00704f63f942f2806d0a8e003498b84c9001e055c6b6816325f61174066c4f11bf1001613d80d907c201b47f283e9001a003c06f80cd01ba001419c80ef062600ac0df8bd7000e01a408d823f0a8e315a08dc3e101ba037c205806d06e6122c0d68df481df123c25f406f8236047c5a34057970610bc8d1811700ad0016077827b0bca03641978fe516aa037406680df001a0f8411683e9099205c48a682db00de102c464823f0b7a1654002854880df037406f93b700de0574906417184f60034036800f05ca001c06f82b900562f5c0b880b481df09ec2f284bb01b23f9406e800d00da4c5c1f0842f07d2132400785470a9a0dcc0bc863909ca17040cb82e5052a001c6b6924f02c64bdc0778a15229505e6007800d09ce16540bc410d821a058a0bcc00700e7055c6b6924f25fe01cc0b140d981b20cd425f40d986f609ec2f28375085e3f94264800d001e0234036832902f22dac31881310d5a1b340ab8d6d016a493c0b1845d01b213c497d822f0b8105e6264800d02f2137c883417984f6179403683e1001a110c05f808d06ea062436a817909ba168472441898da23e7406e820d0ecd04260038d6d0212003c4ad41878a021c3a0c2c3fb131d042600381088307001c5f1417f8d4e3a4a087c00f021d05de2fd83611fc105be003924e82d7241409189f482d3001c84141678aea3b643ee4163800e05864de83b913f1056e2b092c882b3154c2d1404b858a012a0a1c6a507690506003840c827f0fec10d411fa24e31ea089c683064e18c2004c08d23c20024252849f019a03741d740098d1a478409e811f027e454c2f180090d623adc0898651273d044e25084df0c1500260048ff682030a1413a80308013178c09f813d023e454c8f0808d1142002491d83e1037634cc0188fa70bc2026c128810102fe4e5c74681130282050c0c491228287421405f41139f9e48ec0898143138a23f449e89d7135e088c3dd86b709d62b6c3e04143800e066444840098bc641b409f813d023e454c04686851e2e137c33a85e11eb60022089d3dd028500267238f17208e22840ac88bb198a06e408980e102060edc0cc8b3d0012284a0acc33104ee3fca0a9c283028b001c911413f827e15920a0c16b0d6605a209fc5610bc63c5c34283310db2023408f813d0bc210a409f8331001e0e846998383022a14e4785413f8662047c00a8138827b047c34686851e2e137c2f082f70852128404493ad1e1202fa044c5610112170209cc3dd07d5047e08f81378ca604bc342411f823e10a42f0812f8c2604a600380132445047e25092b109be1b5208cc3e707ca27fa087c0072675032e09f81350169030e4ae895b223e23b205fc0070d6902ee0038170816b001c8f240a18142003c12881ef07be0c2c9c286570d15028606583df208901c61288291001e456201dc3d900e200ec50580a1092a2d0431a83b1014b00ac12540718076282c0508d0b141a241403889fd07c201b41518f2513f1028601d8a0b1a160724034896f07c6278c24a803b14163c5450280151402171c35e80d1075610bc7414071892a00ec5058f15140a3e9439884bd017e27e41f3896f085e01c41f189a313ea278c68584f9002a280406185c70dba1f0a01dc0a10076046405a40a18076046448283e313c61af4741842f14021a8c24a84cb239e281201dc677092a0cec050803b0bca02941f1810e81430cec05080b5920a0f8c05d40a1888e27d4352833b141a1adc05a80a08233046419d8a0c8233280405a86b70d82374c741842f198e281407ec6af123502d607e84951e2a)) (q (ReplayFast.packedGroup 6 0x1dc42b44017803e184c0308001167e0474198938709424e640ba802d07420f9c1ef81190f66005c05d401f811201dc34681030d0a3c5c2dd8061000202d411781970a8a150c0708e0309c6137c95983310ac64e1c00f800f0292058a044c0770d1a16ec0308001010e0234840886d06624e84007877f046601e203bc0610b7a11a4346833100ee4e8203cc839105621f442885d910c901de007816880c3028400780b500260f7c1cb8009247a00047e183bd00c101ae1de80c312c10176002814480a701c41f5404fa7ce0512026c9d70097001c97e4049800e4be200dc001002a4d544008238800342dc00d81150096006c0818001275e42dc746800f0c264f9c0c083af03120fac10382030099006e00090b70b82006c024800f06fa184c9f383811cde0ebc3948015041e06241f5804d8c5a0f72024c01b275e1bac00d93af00920e0c025cf77065211ea024c001097e12542e080f902524c3a00dc0010b8217149d790b727063ebc024801b0a86164c42d8bc680370004345801b009212fc24a862d08fe17942178fe50d1a41dc00a85c11f5e4e0c85b930f0b5a50ac394820f07ba07cc02e8007068d0126000801b0bca3f9483b80150d16170425d8b550c6a07f407c930f00e20294165401b80021a3483b80150b82177c74184c3066e013405380f9261d0006000801b05020a1c0a2401b808a000400d8089215a01ac9c1846f216e3edc2f28f710092013c226868b20ee005402983230a9a012a029c06b011242b49c1846f00023edc00d8f71021217940249077002a04fc0278053003a42dc08280770172170203bc2c11c0a2fc2022c3e5008713240a240018116184c0bd808b0c2605141ef8089008a022c309807900ee03fc3c4811304ee177c12b9077002a010c856806b270611bc85b936b179a02c405b800112260084485400181fe0324095800102b61702064c0ff0192073c0df930f000206542de411387be0b3a063c3bd0011011609e808b0c26044c2dd811f02a60224856806b270611bc2ef8045018e41dc00a868b216e20dc082872908362e6208fc08b011204f40899077002a1a2c2dd8613215a01ac9c1846f216e17940848199106e04140fd858d0a5a103c838805d01621e2408f41998116063e309817b87ca051209fc8eb027e05ea089d0b7031e044c2e0418f81121a2a09ec5c5011242dc08ac68b02270c8c05a408b811242b40358779017d022604580e30112178c2f0813d228a049c318840f0d9e15940038f5081c7184c0a240a19f6e0512045c08b0142006c1ef83e5052d02861ef808b0d0618c4009860d2072003c04490470bca10a422883e505d23c4c9c9938d0a8a0f44163408b801e178c1418089027a00448f09387093e06bc34283df084d022685b86350c5e195434185e3064e022447f80a11e31022631786830bc618d4193939701920e0c78a862f0d06178c31a9047001e01ac2f085e300aa10bc8ef8653216e001c05a80271cfa493c97f8d6d02c60b7422e8f8f25ed01ae85b808b01c60454044862f00d619543418f1911fe26a405a4089822a4e5c08993ad0b320222089c11501c6022c0898bd50caa4f9c9c34113893e0bdc92991e1022617920c6c5870b8104560458faf028903e62e0852b0b89038e35580150d02022e04583df216e4ebc00783e50b8a08241748387046e02d2045c543016901c61ef83e300e20512039c5df0c1a130c0268a2e80e30f6404583df07c203e408a818d031e1234374819905be038c2cd858b00e61b440388fb311422cdc31240e387c2022c1ef80f9022a06340c786e903320b7c308848d01c601ca0ccc18d031e022c1f083df01f20454374848d00e60944055418f87c206240c683e1011618440c586cd185906361ef899481f303e4436923b060d03e61f0808b04e6184c0558613210e0c1c0de856907ba123410a8f2a8117022c7db81648117022c02d80f902c9062656b868c81f303e41f083e315ae0624346418b897e28440fe41898c2203e41f084bf097a013c0c48a1121f90626386908107be26542cf81dc81a3034450040f981160f7c246809b0ac201ce04d808d07ba085447f80f900e61a2a0afc199016903e63088f2a81170f844228495091a057c07c83d502ca022c30881db01c7123424a8f370d15022e3088e87011623fc2d080e282f317140b6c545016905961ef814482bf211424a80f902ca211424a80f9091a1a1438586390ada0f7c35891831dce4bfa07cc3df0135038e109859d231102ae1869161231d00ee5488223125100260b880071156268c49a8013141a1adc0558a0107ca25bc1ef936d081a278c1b58009141203e41798a0b0076419c7169279021100ee579939b15cd0026003893507ca25bc1b583df002610349b683e70076038c3528af313ea0e148578977052e002201dc00713c62414009840d26da24d401582770bc60e8c780813b1eea00ec4fd81c50352334415f8ccc81c7001c49a83e512de0dac1ef80131092038c2f2815f00a60e8a0afc5e5074604ac0b68d2f1a9614bc256830a81c7004c50683df13c60f9c482936d12de1adc4248257050e0e8426889e9215e236c01d89f513f60f3c0d489fd25e227e40af89a917f902ae00389a302e2038c00380d10d46004c50686b7126a22ac1f3890502f227d409d83df13c64db41b586cb1cc6) (q (ReplayFast.packedGroup 6 0x2724917842f010d055e00989b502ae440a0d1c73513a1067e4d383950d7a1fb2087c10f141106764fc85b11209066e3e885f28333186c3d540f58a8a03d428a417d8026003c4b0825f153503662f2842f002603647f286ab23461fe43ca816f1cfe058a06cc01306de0364993804881b3004c2f2842f0d1e1a9c4d784ed1c461f9c3f487870fa64b5c23f84cb0c5e042431c85ef08ba4872069c14500020424007801312c224d41fa80d3002a063c4978199129a0f7c206893f01b225742a88c9b02fa20dc6144199801e23ac009896112a20d0c08cc3df127d034e00786850c72004c03081190002001c0ad8935010a0fd4896881f0eda107c1b3868c819f033c06985aa823f3f942a340e387d2014a043c013026e274435c808712c9014e00980e3026e1eac08f86a90d5a04243558001002602ac0b180530272030a08fc7190bc617843d581370026421c0358453023d065e009816e8327003c0b7418d831a4522063c0c71da1063606386da8317031c36b4189818e1bea0c0c0c70e0105ee30c80010c3505e630987aa82ef0e5c0b1417589de19fc3fd814b0c721d1412b887a82e718f4130416789e226b20b2c6b70fc5056e1de83c1057600220abc43906ad054e366862e829713bc2f2842f1cce0af484b41498d4a1afa09fc9af11fa02544b3413da74e02d202ad25300a904e62b78e1d0a0211743a9412f8d461afa063c12f077220fc00780c7106504be00388468257003c0ae40df81be229a07cc013015503ce2e68f7d20b902b607c89c8813b1794049c27b02890216475822312a1020e236846f005e0c62040c2370f1101ee2ba86b7010642f404184ef02ce191432185af0a3a15d404e86c1015a168c2a98093043e088410c808500f616ac57c820f04260fec56980811599021626e84e1162a2c24042805f084a1d3a049c51d0d8216bc05685a30aa6020c34884ef02ce19143218575013a07242db8adb0f761ef43dc91e701e61c7c3c387a11c4a137427081731f623a5c39d8b1516120ff402f842509121e0c3c28edf0e06024c76b8522815b020c27785751635027633b86c10c3e18f47738b1b013a2c82041c12b0aea2dd41fd800709e2020c0b385b30c721eec3d4932d015a27ea095c6770b5e30e432f83fb000e27a208fc71307d5024e049822103a904761fd86c68233004c00a4115800e2412089c0072449031e1e080c680ab01547b14107800e2ffa082c00710cd03fe003924a81f3001c8d540d1800e45da064c6632811030e00392f681830fcc08340bf88fe399a05dc5cd214502e6371878b086e118a05bce1b0f364ada055c00725f5029e353880a814b05741cb800f018e257a045c08b134a001c052408b801e24e4003808a814b0ee44ed408b877a276a016c6a9005a06ba00cc019122502260aa8545029500b62c585bd005a064c05a402d800e02d43558013005a4314084816f02c602cca01402d8b16158c2c580890daa4f0480e8631016a00b41eb84ae805b08cc00980df080e344c01684a100ba0faa044c00109be022433780b5046e08bc112408989be19a400993c101120fa41f08d13005a0174250408989be1aac9e086690212004c1b0800122d602248bc815725f205bc87d81628113004c2c581df07d648ec044828b0a6e1792044c0130b16130c225849904aa09cc0a2408789f24872041c63d02cd01e62118077800e278a031c06313a901ce068896e80ab01c482f401d8a02134a008c4eb0972436c5d74001802200740d780010c1a02fc00e80110319005e22e8a72800301cc00e85630b16007403985630b1216348438077000200b49e885e307be0f848778eae8003007400b80730ac6162400880010e1648f437b805502f21142039d1e100e501de00a801d002206ba039c0170022000495885c080d73e9c0a2406192c2001c13f4053a5ee4be424191a8809f0e34669401f8a8a16fa00ec01d0022170200ec01d0c26005c00092cd0d0a1a34272837d003e164c2c888ff002a021c03c401f803a184c34280010d9a184c79f868d06fa02ac342800f05c600541078215027100760bd801f0ada051400981d90d1a0514009800722ee005c000860d0039007e00b80010d5e16442b6801f0289002e1ef800a803f0e5c00ec06b0011006e4e8864713ad005e00b812f0022005c0d78ea10b82420400084da802f005400b80110b8a170491e80010036284400f80a70316007426e8fe5094e06342a681e9000200442e08017247a007c0c5801b14221374053801d00a6129a012c16b1345007e002817a8037005c00885c10002122c0c6923d017d005e00885c12102000400b84bf0986122c21486e909ba177c7bf80710d1a357438588ff0662233435883eb26da0e845f68866802f000419b8ef300e61a32008c061003e177c00887170985004600f86130252007c30981450022007c306868b000220041ef89dd0036184c0308177167e177c00b8b990482008e0038022802f00942a185350b79004600f861300c2183412b80011a42040c341811d06623c4c0089387002e16f436a801513fe0cfc2a1846f256602c40a283df0182020a00bc01f0c2604a400b85bb003e184c0308b3f06624e1c78980150b5a27fc02783eb074214e40cf404f8d060f7c02740178b76005c00f861300c22cfc198858b002a27fc0b283eb0742) (ReplayFast.packedGroup 6 0x2dc2e08ad91efe15b42c48e9711fe206434687a10c2205ea0c1c397016a02b40c1815c83130e5c05a93a702de02b401692e1016d060e003936d072e01342a2854302de058c1a5843900920c1454683b9021d05de0bb89c882f73aa40844177801e060a0b3c6a71009055e8b380b682ab13ac76d40ad8306003c05641478d461fe2099c00f00c1044e01680b6821b1fe43e388ad20ea266a014c02f0052009a081c155266903ce3fe80b481df093c05a40d98b1a06e42b240cd8c7a2742061c781031102ee3788188816f030c007815b129902ce2a28ef71cea02043c7813127b60382057ca33146218f451640878752148a028c103047d013e1b4818c807f059c05540218f120c8c3ae4005802e00b4009803f13821aec00289af0d5626f40108196800b00fc0288197002e004c8d186a90212004c00289c90d5602cc4de4005805a004c4e086bb0002004c0a2907f0026057400289670ff603643a28257016d00fe01f80170d56065c35481090002013c009816302ba43ec024404f816a005c02890b7009e1b343338669015e1702027c6ab02ee0144317847f0c62005c3548109032e00b4043835b009e1b52043c0510c5e123c85b8017010e02be1179028810f0144317847f002e00b43548109032e1704027c56d177e1e7c3d48f95022500fe3548051002e1aac04386530c5e00fc342848f02f60ccc06a403f802e00b435586a900a2021c329862f27921ab40938e1f007e4d940848197240e113c22e8d63160a39fc6f485eb0f22245c02786a113d1021e01f86a90212065c35686ab1c8211740439207089e39fc6f38b070f2e412404187c91be6359c66385eb009d021e01f86a9021211747208197002e00b435580af010e10bc22e8b112201021e0098de7087202b2027ca01009e29ba028c6ab0d521ab400b8197005a4d940288087021203dc8df8013015a10e4283838d14121cd44fc4087802626f40d189c880a3014400b800100bb004c0ae4051802e00b48df86a902121ab400980bb00a2021c02e89a312ce0014077893080bb005c355802d26ca1aa408486ad0026033402e896e819b17348d1838d0fe61f4402e81331311021e3568013141227444cd800507762572028c6ad002646a400b802d0d564d9435481090026468c356802d237e014406689fb010e27a2066c5cd237e1cb2028c63b005a004c4e08051135d02ee00b802d237e1aa408480010026468c0d68017005a46fc35481090026468c35683b90c122822043c63b00a33efc05d401780a2005c0668553010e004c8d186ad13ea043c35481090b9a1ae435586ad13f213e40ce83e31e7a278a066c08702521aa4084801323461ab4355805113ea27e44f480cd21f6282a066c6ad13d2033450086ab13f248bc09b842f14124b4c73f40cd8d561ab44fc86a90212174c2e3843f246e1e5c3c887c907de176c4f183e100e501461dc8086807f1aac0098162802f021c35481090d5a1aac3609365007e005c7278a4b14d628dc21a81af254e142c5398797026e1e2c371846314e9005e01f86a902121ab400b89f513fa27ec4f4856f00a1005e066803f0d564d9400b8a4f146a15bc35481090d5614a409c8ea90e6e11fc3d08a6124161ef48b78a64802f033401f86a90212005c51c84eb21ed005e04380cd0ade0e3401f86ab0d52042400991a301e612c42e68a45002e094a079c0cd0d5204243558547226a055a066c087007e1aac9b286a90212043453c8a3d019a171c2e68a87151604dc2a3913518720b42066c6bb071a10d438a403f8d56021c35481090d5a00fc066814701e6043454387351515051e9b281af149503ce3548109007e033407b80f30d5a27d45008735141103de2e385cd152903ce043838d019a00fc8df86ab26ca1aa4084801323461fdc3cc84b1149e46bc53d40cd807e1aac2a391bf26ca021c09486a90212004c8d186ad01e60334309922f01ee064c217850b0f224b444fc904d14e503ce8df936501e629b44fe8a8b08ba0e345ca40f3a37e4d940a389f914e60e34079414789e20644530814714fd03365518a8f141629d454185cd071a12c201fc6a902121aac01f80cd0a8e44d409b8a7515062a3c0abc45d0ade04e423f81531bf9033601f86ab010e1aa4084801323461ab40ab8a8f141629d454c80cd1505055e0ab86ab26ca021c35481090d5a194c09385470c5e387c23f93c9035e11740d58b0b1ad638044fe819f150d06be4fc8a6b14de0e3435d8ba68357117409c8e95161635ac53d89fb033f17ac21c838d0e29055e04386a90212004c8d186ad0d56043452589f5149e2954066c38d02ad00fe35586a9007e03320abc5c70961033608685470a5244d4066403f8d56004c0b1803f0026468c35481090d56151c89a80f9051e263422e84f106de055a01fc6a9021202cc094803f000a2a1a01fc6a9021202cc094819f007e29ea0cfc6a9021215bc10040878d52042400991a30d5602ac4de89b5010e05740d589c90d4226bc0cf89670e22274419d828f1381067e35481090d56004c4de89c90d5a268c1f0819e8357004c043815d136a1aac4de80ab02521aa408481ab007f09ec2f2842f007d06ae043801302ba1aac35481092346259c0d5903b035b018c84941ab86de26f405581092346151c89a845d09e2055e5858ffa810f004c4da812902ae)))) (q (q (ReplayFast.packedGroup 6 0x4aec06940db908201c6a068071016900b64eb8841015603c405b80db281a3fc401687330169036e4da804302ba275c055802f033e1adc6008817189a046a017c3e911fa275c35b802f0002063c05587ab01fa0a4a017c3e911fa275c0ae83e1134e00bc05580f100f602dc4de86af01b500be1f4884107c2269c8d288fd13ae00bc09380b6826f0fa447e812787e6323c08dc06d137900be24a80db0e5e199401740e9815603a407ec56d0ae2064a074c15d015603a42238e83016e03c44b388ef02124424467836d126103a60ae80ab09e23a0408486c101d203f405b40e989e23a04084918301d21abc4de40ef824e046c09b88412306468c0778198826f05744d386bd025302ac3e087e723a9049e08d93fb05e205744d386bd015613c41b791d51ff61f9c8c191a30e864fdc7f2411b862a0be44d386bd0236468c4028759024d046e0ae831505f2269c35e811b024f3884069411b8ebe1d8c3a2812f1c364184056410d833e269c4eb8cbd01a503de8dc8108807b00040018a330d4e1ac46e7910d00790056001801481e3034c1f488fd07c20d0c4d340dd934e0474069c007134503161f987f480a3000c8ca801311fa04fc1118e2900a23012051c6a7027e2b0a04fc39702dd020e0d2918680e3151477b405b801e0412029c8fd00730ee408a4031833e0424000875d015a1c2c31c868309aa03143e8402f80b6027c018402d888236ca00bc22311e500460ad893e8007001c00883e3000500460ad80070006005c0388039005a004401780131262184c0bb402d802626ba008c013005a00e405580070006005c038802b010604fc0084039800e00bc35480390c26034a01cc02d000e000c00b80710056020c00980ad24862ebc3e5878d01560ee40c88bb7022900ae3548108802f00b4015800700061aac00b883101ed00ae05b80830026001c354802d00721cf40154039814602dc003800301061aa4016801300a604dc32981c30d560f7400b8309021218bc01c847f09ba169410980ad0b8e460c08680dd01e227f409c89f8821b02ac09c89bc80a702dc0418013000e1aa4016802b8d56005c029802a81ef020c02980b70106004c00386a9005a00ae084819f015a460c07b92d900560376056807304ca0e344c984b11311028e10781c123b600bc01686ab002e1b340f2823f02be1a2c7cb85188107001c1f08002805f00bc0038002805f0f8401686ab002e00bc06e80830146153a06ec6ab0d523ee42378bab010700b421786a90212005c02980ad1cde067c35c8cce805f00b473783e3033e1ae400b80530026460c05686ab0d0a1b344ca80b70a2e045c086802b815626f413688fc800704a4041811b033e06d4001812700564e4c83b402b8ca618bc24d81271a161aac7c58137005a0944015873d002e168447f8f6503164a12015c6d119f1000e0da811b033e194c00186ab024e18bc015802f2592127c345873d01ba40d2015c02d06163a247ed873c800706d408d819f0252194c7c5802d0026482c247868b0d560e041bc88ff002e049c18583eb005606ec0e380030196145c0f5822b0a9d06ee0169273000906d608d819f02520df483b419b8322259a08dc11b0026066c0da918303760e3c0df896f00e617520dfc3b90377004c0da91830336046c0dd89a2836b046c02980048337004c416411b80da1aa409484c9015a042400991830b9a1ae4041802d00d2058c416811b134627f4421838f233649ac7198805199e472427984e90aee140c2828759087a096c17a80c682370fa405686a90212004c8c1837d0b9a1ae4016839519b20ee405589b50a3612c466789af016e02d4217872f210e046c13784548317153c08dc5150a32065417240838252004c3548109052a06d4056918303862e0c041806d023505861c7838d13c5046e00985c702c2046c2e385f30faa03920b0c9bd0f8211740cd408383862e0c094816105aa0b6416d86a9021206d405685c70026460c70f8295037e20ec4d189a712ce0be41ca86ab137a020c22e85f31a5a35cc5c287d104ce09640b88e690f8a1fcc37385cb0a0a062a0dfc1c3037e067a0e1c6a91c3e049a0dfc129036a02b4354810903221ae42d441bba83e259a0b0c1290026001435581bb025206d405686a90212171c14a802d002649cc2178cc70f861edc2f9845d02c106ee0ff83ea836b1aa43098f3f041503ee0ad893081ab166c05b402d805a03540da80fb0d56067c00080ad002602d42a2936523b205ba0dac1b50373004c4d783b90d5a27a207ac00101a10356329800501aa00b407a40d58ca6000434282470c5e123c06a85971d42081c36a41b5837206d40cf41b98002104c05641b5800a12a4016865301eb18bc07a80b481f716f42e2906b08be079c07d41b3a65602d20d8c6b7009906be0ad8946835b3b6c05541ab836a02da0cfc007033e28220d1c8171d2d067e0ad83b912ba003c4e84011886e0042066c9d7019a05720ced39d016d038e071801483273f6405b40d988da397478a4021a1021d04010405b8606016a04fc49501b212fc04f8234831b11fc0c4c563016d060e2b280b6825704ac4af40d1816a08cc1f193a70312001c9b68397009a05bc06885bf0ada4bba068c00726da0e5c0268bcd01a202d42a18183031a058a0c8c00725110636056816f087213e49228a8d0092) (q (ReplayFast.packedGroup 6 0x1fec37186030f2a1d440e1825712d903561ef80a111fa468c00f856d029a164406a866d0155053605091a3003e15b44da810d93ae1adc60088170271028608680a0827702ac278815c81430284003813b016a3a6c03686ab036202b43518e6300e60ee40e9413b885e2dcc05a40a18142150405a40a18a2e02d45b98445025a04ec0508007029a420c7d3414d82760512050c14d016a04ec050414d9fca053405a813b009213b40ae414d816a001c35586af02760424026815d0926192435381c0822304441a081f10299074e4eb81c125da007a0ccc96f04ba24d20bec39f02b60e3449a4103802605f44d0409b872e0572021c043135e1aa4430810880870f2404d80050086067c4b3815d1c9a00aa021c96701de2104021409b8d460f244b386bd13ae026c1f986bf0f821d8c40b8007020603044d18199072a155409541d1800a259c1e480f301dd073e4da91a310161efc3fc87950ff61e2c40287591c4a19dc25481cf033e4aec4eb8113024e02ac01f80b902ae03c44de847f202a214c81940b9834a02e446389a6839f468c402875907c6269c71082f11c4a073c4eb93772259073e4da91a310161efc09388050eb2044c05583e3134e231c0d280f108fe10d4733401b91fa007c2b6801a839b24144fe8025034e474a0dfc8370d4e001c0ae80ab00720ee40c88223037e069c1b78ab31d962ae20e3c15d0156052c02441c5815615bc0b14011801e00420e1d1b90ce20422094c12913f103a607489d683830fd44d1406589be01920dfc96f141606fc4fe419789f6065a0dfc17513d106f69e381b2830f27a40c38a36825f2924097912d13d106ee27c850e836f18bc0cf41b582b62584007804c834f25bc04a89e88333201c4eb403380663b9a0c7c90508ca278a0c0c9d7137a00b44da41738136259a0b8c15d09da26ba097ca470c7a2922094d27114ed043632080b481a74a346428a9081370334086401f8236259c094801f027e026c0ae836f02be1afc4028efb0eda389417880d31cca085c00380b5134604bc09b89d6825f0574896863902e5034e094815f01a604ba0afc6b70d76044c4eb412f87da026c0ae811b12ce0dbc00f813f11fa1afc77d872705e207540d283cb07ba269a04dc09b0252034e10b85c0813704a400080ad0236259c00f89af11fa000c4eb86b7025e1fec3c58727224a205c09f81d5034a001c4d1917d086e49b423f855701e1007e094801f02ba000c2e0800113ae085c05686b7224a1da440b800713460fd4896841f0c720d9c345401f8252007c2de80b50a8a0012021c0b30169007e08d896706de19dc00f81a511fa20ec4eb86b70d7e20143b68e250136069c06980cd0c8619149bb82f11df607340488e6503020fd40b887570085034e89680d28137275c35b88051c4a19dc4b3817701e200cc4e8847f021a401431483ed05e20f7200fc1290136007c08989d70d6e201471280d30257275c89680338c72033406e862e803f04a404d815d0256085c05a8033003e26d2019c129013605740958217016a04dc4eb80330af226f42a185c2826f007c002412b91fa046c83c87690d7604a44b38ccb1cca045c00380b513460fd44eb90c50009026e094811b11fa000c2e089d7042e1adc35f88050e4e1e9c0ea81d3011e045c26184bf085e11fc1f5809b1d1e157c4da90ab137904a647e80ab044604dc4d3815f031e06643e086bf0f761c9c0ad8ca1011e04a4095800313ae3fd425f809b81ba026a094c15f0236063c0cc812912cd066635d86b9032627420c7c8fd0156046c4b389af1ffa1c8c39386e30d7e1adc4eb8003213605720afc0ab0236259c0d2815f0d6e1aec35c89d713a2000c0ae836f02ee26bc277818b80a22bda0bbc0dd01e1057e0d281830236259c055815f025205720afc7c1102e000c4eb8571027345f4069413791fa046c4b383c90d7a3a4c35f8769102e1c9c3b1813713ae001c4d18e21225a0bc49bb82f8826f1af41e480ab0446000c077815d135e39941b7835907963ff2093c1130156000c0ae856d22dd046e006811b07c2269c001815d11fa3a4c05582230f76193a08dc00d07c2269c35e88fd022606a435f87630207231c06940fd8aa6071205bc569016d03c62b580b681bb125405b40db893602da062c491016d02f60de80b6817306dc05b407ba16e093a01bc6a3006d00a6014810280ab0f8402a400b87ca002a021c15b078d00b635284788037088c382400d87c2046c4d3800d2306275c35b801b100a1d643e0881701820fcc90280b70e6226bc4eb86b7001a460c3fd87c921c602b200dc02d02ba010c31c801b021202f40a24043801a460c4eb83e1134e00be1f992a4805b275c33b802d019a003435b9183005d00b64eb86b7001a460c3fd807b015a00b405c89af00860f844d393fd0d62268a016c9d70d6e00348c187c1102e00b203dc9d7001a460c05b80c5240a046a017c7c107c200ba021c6770c722d04066402d821203148d0400d87c2269c4eb86b7005a468c021800102ba1f041f98817234204240068144805b00b4021c9a707d223f402180ab13ae057403d811a805b04f44eb80db134e0fcc01689af0002057442084ed01ba02d40138bc90c72121206ec65d0169036e4d380b7026e275a017c81701b900b64eb802f033e010c016815d0d6e036c8d187c1102e) (ReplayFast.packedGroup 6 0x5403f80110d4e007435e87fb0e8a20143e7803f07d20ee44b782f31c36095c18a822700e603dc0cc403f80221a9c35e87fb0e8a20143ac87c10fce001425481c9033e0ee4421803f05e2340c7b781f907e201741f4896f06de098c77d8e23212603ac04c84cd0175017670d83e912dd00fe35e86a707d2042c4b7401d9b3a004600e83e30022269a00ec3e707d2268c00a91a30d7a20143ac8e2105e21f0440b83c912ce0be401f801d036a4ddc08e401d800a074400e403f87920054055803f009a03bc002403f82ba468c35e86c1030a04ac0e789ae802b000c02e91a3007e00544eb80ab0d6e1f0440288170eb201b41f189a7000e268c0c2917d0172019a036c9d72346007c2b68138802b001c00a805d234602c435e86bf0eaa03041dc80250845005602e91a301621af440287591ea61f240bf881700da02fc001804d033601f400a40c180da017412b814507723edc03940b180da00fc02e8003039a011c026816f01fe050c0b1406d87d201b4058403f80ba05bc05f805d234600fc060800313ae269c1f988070ada03b400f40c1800600340af80470cb101f6132807d0bb603040cf403f80ba000c026803f0d7a02fc02e91a307e603d40b3880b0eb21e643a581a5012e4d1c9768182807f000402e8003009a034435b80bf00ba468c40583b90f32001c08a89e3007e0f8402389f881cf001c9b64015802a02b205fc05d028a02c42178439245e02b2058c05d02dd01b602e91a300060f845e687f90f2a02c480a806d02c502c602e91a30236025e091803880cf15b40c1405d801e0e5c001815b0012251c4b083f50d4a1adc1f2892f00ba05243b192a50c72019c49f80470161019e89893e110ea067a02ec3e7001e056c1f2892f0006258435b89470d4a0e5c00483f5020a201c35f856d0ec604641ca8165272215cc0d28177033d00fe09181ba8057001c505401b82220702002c00500ba06e4277802b014216bc009801b0d7a00fc4de8067012e11fc72e80bf0f7650648b782230ada23f40c19273085e399c584851f159a1ab481140bf89de02842d787870f821f8458b8b09085e11d42a78519032a2aaa04bc02b000a004c00d805d0372028401f89bd00ce1af40c480b70ada06948b790bd0f761ef4348875b0f42231c29089a308ba1ac4084406789de1ce42b785011fa6067c8b7847f0f7a132c3d0817a807f001402e81b900361af43538c8d0036001435e81b90d4e017420e92e68057004c00d86bd000a468c40587bf00ba00ac4d789b5254610d4093818d1ccd00ae00d8013234600142d786c100ba000c61c802b033e01240b786bd100a1d643fc87950ff61e2c951843525ce42f49ab92411cce12e473f81f501ce15b4092847f090216143d880f10de206949ff80968057004c02480132346001402e801b07921af4015814b02de024c21a80bf02a100ae00285af000630e4009801b0d7a468c02e844f240e37b47338b450c290016001801302ba00fc00280f9002601241f4819f0056044c241801300361af431d90cb0fb23d4c3fd88fd0d22019a028c37127d500fe00280130156004c0cd8051033e044c00d82f300263d4c3ec803f1c5e0122028c11300360f24009819f135e0be4241862b035223f405a8113002608cc9d391a3032e38e42b68136807f18ec015400581f2001401f801b003b02b408986bd0026066c354810900860e3c3558265003a058a021c0030026010a01fc013000a460c05680f90226006c35e83e902360e3c354806d021221340b1400581f2004c01f8145216e004c05a80070d56066c00280270a8a2f2473a85f5252604c201fc0f9016a0c54002801b0792004c9d383ea8037004c0288113015601740c581bf03b20f8c01f87fb0e8a202c392801b0372064401c8095024100fe0df83e303b2004c353803f11f90146028801303b6069c47e41db80a200e40d3c3e3037d03b62c080b480a3001c0d3401b8006004c0ae801b135d00fe2d781c90006004c353896702ba04fc01f836f0446014407641a7802607640e481bf008e062c00181a712ce05744d789bd06de14040ed817103ba38a457a41dd8026028a0edc013000605741b781c9003e0d642b682f10e9a38e423f81da834f07640c580030d4e0ee44f4896f034e282c1b780a706b21e341788fbd08fe120c0edc635033d06fe00981d482430dbc09091d28317004c0ea86bb02260f8c0ec8003002606fc4b3815d015600fc1b7818a837f0f8c01c81d9032201740dc81bf015a099404a869506de08420dfc6b9033e1aec08983e303b2000c00981be80bb000c02e41d980260f840eac9a7039b001c6ce41c1816e4ac40c141b18d464a920d7c04d0e4e26aa023c3e3008d04be003812e829b26d404dc00f035d011e06a80070136011c1dc8001015a000c1cb80a1004a283403986b7111d02f634e83aa80ab025448e40478136000c00380d5072e1a9c050814d141a1adc0238fd70399011e05080d5072e001c04d814d004a24144fe8223000628340a281b113ea21241838047021e02f430f8055016d06c60018a0d0d6e27d4353807310161fe43cc875112d905361dc80d48137053404d80d482fb037425e414d800e03540c886ab01aa0e5c02680a101aa0e5c35386b70c061d441dc802502fa053445680ac82fb06640be414d93ea0e5c01286a70d6e))) (q (ReplayFast.packedGroup 6 0x17c00480b50a8a0824040805b00424204012802d002e068434580e10cb600c202fc377066a0a9202dc025002e008c056819b016a009400b8007009a017413286b700c20022012c025009f04f40044025802e0f8c027805f004a0f9c0168017001202844eb89bd134e02ac17c83a70aea205c40c875b0f42415c4614025802e013c02f83e30012016c012405f87ca003202dc0090142005c0698159009e016c1f180e7005a092406c81411b91016e00483e701d1013e1f180d1009e0fa402d40258326009427280de80b70e5c00b80090142001c0b1819b01564db402d404f872e013a02dc0ad00121b241ed8816808338e40cf40359d2e15b42bc8182805b00d41f18017015a1a8c0048007016a01041f393a700590106004803507c6005c003936d01422f34056839701a201340b180ab0d92449440b40358012001c00b8023015a116c02181d507c2066c02e805b04ca013435b80a102c602d43518061015615d40208ec10b8e1724084819f006a05540244041815a1a8c00b8023009a1adc004845b008607541f0819b0f82205c0508163016a001c02e826500c202ac36487dd069e135c35f87270072017c34e839307220e6c1d591d3084201041fc8091018d018635187f90ea215148628515022e10bc05e839e80bb005c05686a303a5016e00480a1002e008c0b1804d0af2140422d804303aa0f840cd80ad0072099435b805f0d4614cc40387fb029e3b9c0fc841707ee1d1421284cf0dda13441928623090e024406140438012028400b802302c6013400383c926da016c0218c8f0071016e0038017079210349b680090142008c0b1804d016a02b402d854500ba15b40c18fa918350176003801726da008c02681a3002e008c02686b7224a02b202dc0090142058c35189c70155008e00480a1016a056c00783df020e25840118fc3010a403c4a8404f802e0132025c017134202b4132810313ad005e05686a90096005c00480a10212004c00186a3014a058c1f4811b071e11740ad80070d7a171c351814703ee0ee43fd91c91c661f4c219843d10861b8c12d8505009e17ca00bc017037d012e00b801d039a005c00e86a9021202b400985d70335011e518808b0c02472a00ec0050006004c00e89a6802f02d41f08013000a002405686a301421aa40848017216e02cc02386bb02c62014055845d0a021e74974404781ba054c0c94017815a00240cf801720c6145200bc0090a8a000c00983e3015a1a8c0cf86b90f821eec3f380ab02ba13c42dc8e23002d010e28089d7134e23f44d1857904f900fe050818927ca01ba01ac0c90049006600480a10d6e142400c90d4806700240508aa714ea1424547402d8012028401689bc805f00240508a49146e142451e402b951e28c42f6802a805b275c05589a30bda269a012c0a101ba01bc0c9401588ba3c1a008c0350d8d002600a80a50022002435380330086009401683e1179a1afc1dc8755012e01e2016c025008600cc00880090d4e0e5c017861f000e0ee401c804d033605ac35b860306de13443a88e2d13d201e4178810f008e4ddc0168162804b010c019800904ae00fc0258047072e01341ce802502c5012e12b86a7072e2f343e087e7000e0ee402681450336070c039403f80121a9c02183e1179a1f0440b86bf0ec600bc1cb804b0772001c0a2936d13c63dbc8d082f102124ddc8dc803e808700bc30f8007000a00241dc810f002205ac01986bb0bf900ce04f8009829a00440048032804b1adc06b4009804a004c00786a5005e010c5e686bf0ec6056c0048961127e4ff43cd8e2080870f7c012c6a5005e004400a811b003e15b4021805d000a00744d380d5137a13e402d80250f2641e4285842f02f9009600886a502360054002801d134e03544de84f912ce007c2b687690f3e39940038087004901764eb86b71802205c03640438d4a004400f856d021a1a94008801f0ada046c00a8005003a269c06a89bd008620a4055404382be035a017c011002a067c35c802f002600148d18043136a046c00e89a701aa26f406b802f033e0044009804311fa26d48d1811b002a001400e89a701aa26f427c8967003e15b4956879f0ed2001c012805b010e399202dc013044602ac0e585330225010e017801302de00bc00880132346067c35c804309f213ec089805b0072058c07f808302ad016e00880968087004404b9375033d00ce02d88fc805f0054021803300ba067c352802f0c7a04cc066402f805e04cc4eb402fa55a205c896802f00ed01760cf804b0c7a039c35292a4807f06c4056403380220174007805300861a940cf8015255a205c01f812f00ba003c021819f00c20044352801507c24ab440b80470d72019c896807d003e06042b6803280fb0f8402386b90246035c00389f880cf29dc2d889d680c3003c0cf863d009901760cf805d0c7a018202ec01500861a940cf83e1255a1f9c135867c807f00fc021c09b02dd00fe0cf86a5036a18f401f8043255a205c8968076808706d4352819f255a205c802819f07be004435292ad102e01b41f086b9002205243938191064200e201fc1b50d4a067c956881707e64012008c00700210076009804303a202b2008c3e300220e5c0b7801d0022058401f936d07d20ee450686a712de330c0cf86bd0d4e052495287630c7221d47b7403f8022) (q (ReplayFast.packedGroup 6 0x35943c440058012003c001800702d201c2000c00f000e00240798007001e000c00286c1001a1a9c1f080010d6e1f043f3800b1462283c0578be4801700143608003000e003435386b7100a1d643e088170fce003c000800901420fcc049874b002206948dc8035146e29d4028894a800f000c00286c107c200240508007011a002c4208859019e213c3538f350311001e00183e5016a000c00780450012004c28b8007000a1b04001800d0d4e0f8435b800f001204d40968015088a040400b81c70035005e61c80050d82000c00686a707c21adc00480a1251a056407e8ce300d206a40234015801e02740014013800e003c00180090026128c00a851300ea1cca00acc39002a10bc00b8003000a1b0400686a70d6e00bc072878b096611fc0c4856d0359005e00286c10006003400480a1251a05646a1839d1901005628c80088027000c049800e800f000c007800901420052002c007000a004c07c8a90800b003c00490a9000a220a009c00f0012000c0da80710009001e00183e90b5e003c00180090142001c009801587ca4fa4049811e8027001452440078952001400b40038006004c0214003801e00640008003000e13b40524007802a0122001c0150092000c02d80068007000c02940078336003c00c8001000e0dbc0524007800e00540048003107a2b0c35b800f21aa1344217802280330054002804d002a000c004883d014200644de89af015604fc2758ac3047500663538015001202840b18049047602aa003c015000d000e0048015000a003c07183e3179a000c0278c39003a1a9c00c81090042039c00f4021800a00240508aa7005629d200fc005001e192452489a102ea2a4200cc00f0032178c3078144803b001400480a101ce26f40ae80ab16ea275a001c01507c6002400780e3000a05cc00181a5027a1a9c0028c39003a1a9c0cf8bcd0066340c4068974803b00145e68979146202bc8494003800600540048183037a02da00cc009001e006422281b2803300240018015000a028400c8517003a06ac0ce80b709ba416c0f58cad027a3c2a00ec00f00060c3c03540198196002200ac00f0012000c7f890a9088e02d40a28fe5025a3e9c06284bc800f001402640038006001400a86bb0012028400381090032007435381670ff61e9c371801f14ea2a9c55a85791dce11fc31c862f00b1007e08480050ce2388c2768a48803b002405089bd13ae05742bc829880330024050816300320f8c0018015000e0074024800901420014007800101a60564084801f1f9a067a00fc00f0002042400480a1226a20dc22e8b0d186a08ec02a401d800a003c00089d7152224a4353826c800f000c00a800500321aec0078007003a05741b783e302e220dc0518ffa803b002405089bd13ae15e400780010c1a038c0ac8b29003d001e0018015001202840b186bb0d4e1fec3718005001e002405080070af2034c5248001206e2a9a003c5010d761a9c3fd86e302ce1e9c71287f9000a1d3423f8007256e38d45538a491e2a0102003c47f0d76002405086390c5e067c8508621000e061a00ac005001202844c4896712fa268428086a70af23b9c3a68e390c7211fc0db40038032000c00e819a80070f8c00780090d760284001800109fa05e4069810901f61a9c0b387c10f3a1eec00a8a6d11f6244a00ec021014a003c0048447003a008e12b85e480431aec3fd86a7001202844de800f02b624c405a88cf00f61ff408480ab038a04ec22e80630ab500761b7800f00121d14192808f27450066010804d000a006423f8022803300740ea80090142058c35d80a70f5e140470e855d0352006401c4023801e3a140044021801e002405086c10042286c4d385010af21a9c773874d100e18e423f936d0c5e00f40574021801202840b183f3001e00246478f350d4e23f4071801902ba13c43254019801202d49d380aa802f008c026400f801202840128017001e034c35d802d015a1a8c00387f902521e84783400f804a0084056800f07c20f8c1ef8049086e00c4731804b015602b421b80210d4613ac00c4031804a005c05680090d6e1a5434c89d7152200ec025896b09d61ef42dc400f801e00dc0188144806f0f9c0a2800f802e003c5e68021015a00fc01b8057021214ec0244057805a005c00480a10d623c54308936d081a39746e5403f804a008400b80ad0d46002461c880b005e1e3421b93f50966067c23f803e806f0084056819f27ea10dc0244025801200941f083e300ae05b40038021002e02b4351800900ba490c91380370a2e145408b90f1035e02dc0d281d700b702540cd4037815a00849218437006e1f1c1dc911b12dd015e1ef8025802e0094021c3e7004500960048007027a01740108009016a0344021854508cd008602b8017009a002401080ad0d46028405580251dba058a012c0250042016c05582230071016e01080250012005c05686a3014202ac47e89d7137a088c76e4057804a00c600b80228043009400480a100b60f840108057072e00c40c48e5d0085015e02d8017004a008c0064031802e009402d83e1179a02b402b8759000e0ee49b6818e8043005c02d83e10282009402d83e1001202840188f730042010c0168017001e039c30e8dca8087010c0ea403180121b9498383e50111008602d8009016a151404087890b7a) (ReplayFast.packedGroup 1 0x307ca000c1f480050012003c0018001000e05a401480b50a8a009c13a8bc9060618d403280db0a2e16f40548339272e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38297 : (runProg 6 (evenMask 217) (s38297,get4 s38297 0) p38297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 39] [57] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 33] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h94 h96 h100 h104 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38297 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R (R Z5497 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,Z6938,Z1590,Z1590⟩,⟨Z2649,(R Z7829 u44 44),Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4730 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z906,Z5834,Z906,Z906⟩,⟨Z1874,(R Z7164 u104 104),Z1874,Z1874⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4956,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1054,(R Z6593 u52 52),Z1054,Z1054⟩,⟨(R u57 Z2095 57),(R Z7457 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨(R u28 Z560 28),Z5272,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1227,Z6817,Z1227,Z1227⟩,⟨Z2423,Z7659,Z2423,Z2423⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3966 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z773,Z5565,Z773,Z773⟩,⟨(R u1 Z1663 1),(R Z6988 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2731⟩,⟨⟨Z291,Z4793,Z291,Z291⟩,⟨Z942,(R (R Z5868 u60 60) u124 124),Z942,Z942⟩,⟨Z1920,Z7259,Z1920,Z1920⟩,(R (R u57 Z2948 57) u59 59)⟩,⟨⟨Z457,(R (R Z5045 u60 60) u124 124),Z457,Z457⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6685 u104 104),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2210 u44 44) u59 59),Z7490,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,Z3454⟩,⟨⟨(R Z597 u92 92),(R (R Z5312 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u94 Z1331 94),(R Z6854 u52 52),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2443,Z7704,Z2443,Z2443⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4308 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z809 u96 96),Z5744,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1743,Z7038,Z1743,Z1743⟩,Z2832⟩,⟨⟨(R u7 Z316 7),Z4868,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z973,Z6075,Z973,Z973⟩,⟨(R (R Z1975 u110 110) u118 118),Z7296,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3211⟩,⟨⟨Z486,Z5114,Z486,Z486⟩,⟨(R u7 Z1137 7),Z6733,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2272,(R Z7548 u44 44),Z2272,Z2272⟩,Z3527⟩,⟨⟨Z647,(R (R Z5395 u60 60) u124 124),Z647,Z647⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6884,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7774 u52 52),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4641 u60 60) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z879,(R (R Z5784 u60 60) u124 124),Z879,Z879⟩,⟨Z1802,Z7074,Z1802,Z1802⟩,Z2862⟩,⟨⟨(R u71 Z333 71),(R (R Z4901 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1012,Z6359,Z1012,Z1012⟩,⟨(R u71 Z2021 71),(R (R Z7388 u44 44) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3326⟩,⟨⟨Z525,(R (R Z5192 u60 60) u124 124),Z525,Z525⟩,⟨(R u71 Z1174 71),(R Z6789 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,(R Z7603 u52 52),Z2336,Z2336⟩,Z3595⟩,⟨⟨(R u94 Z684 94),Z5427,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6909,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z7794 u52 52),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R (R Z5504 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1595,Z6950,Z1595,Z1595⟩,⟨(R u123 Z2659 123),(R (R (R Z7844 u44 44) u52 52) u104 104),(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4745,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z911,(R (R Z5845 u60 60) u124 124),Z911,Z911⟩,⟨Z1897,(R Z7170 u52 52),Z1897,Z1897⟩,(R (R Z2927 u104 104) u118 118)⟩,⟨⟨(R u1 Z389 1),Z4978,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1067,(R Z6633 u104 104),Z1067,Z1067⟩,⟨Z2145,Z7461,Z2145,Z2145⟩,Z3424⟩,⟨⟨Z576,(R (R Z5283 u60 60) u124 124),Z576,Z576⟩,⟨(R Z1233 u96 96),Z6831,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2429,Z7666,Z2429,Z2429⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4114 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z780,(R (R Z5579 u60 60) u124 124),Z780,Z780⟩,⟨(R u65 Z1692 65),(R Z7004 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2743 u54 54)⟩,⟨⟨Z295,Z4803,Z295,Z295⟩,⟨Z947,Z5981,Z947,Z947⟩,⟨Z1924,Z7265,Z1924,Z1924⟩,(R u123 (R u121 Z3055 121) 123)⟩,⟨⟨Z467,(R (R Z5056 u60 60) u124 124),Z467,Z467⟩,⟨(R u94 Z1104 94),(R Z6701 u52 52),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2220,(R Z7499 u52 52),Z2220,Z2220⟩,Z3471⟩,⟨⟨Z609,Z5367,Z609,Z609⟩,⟨(R u28 Z1347 28),(R Z6859 u44 44),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2451,(R Z7713 u104 104),Z2451,Z2451⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4364 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),(R (R Z5752 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z7049 u44 44),Z1756,Z1756⟩,Z2839⟩,⟨⟨(R u71 Z320 71),Z4876,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z981 28),(R Z6155 u44 44),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),(R Z7302 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z490,Z5159,Z490,Z490⟩,⟨(R u7 Z1145 7),Z6749,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2290 u100 100),(R Z7566 u52 52),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3545⟩,⟨⟨Z652,(R (R Z5406 u60 60) u124 124),Z652,Z652⟩,⟨Z1447,Z6888,Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z7779,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R (R Z4666 u60 60) u124 124),Z141,Z141⟩,⟨Z884,(R (R Z5788 u60 60) u124 124),Z884,Z884⟩,⟨(R Z1813 u100 100),(R Z7093 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2866⟩,⟨⟨(R u7 Z337 7),Z4915,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1019,Z6461,Z1019,Z1019⟩,⟨(R u36 Z2035 36),(R Z7397 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3353⟩,⟨⟨Z540,Z5208,Z540,Z540⟩,⟨(R u32 Z1191 32),Z6799,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7613 u104 104),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u94 Z695 94),(R (R Z5462 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6919,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2613,Z7802,Z2613,Z2613⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z5541,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u96 96),Z6965,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2699,(R Z7850 u44 44),Z2699,Z2699⟩⟩,⟨⟨Z261,Z4753,Z261,Z261⟩,⟨Z915,(R (R Z5852 u60 60) u124 124),Z915,Z915⟩,⟨Z1902,Z7193,Z1902,Z1902⟩,(R u57 Z2936 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5019 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1074,(R Z6647 u52 52),Z1074,Z1074⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7470 u44 44),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3430⟩,⟨⟨Z583,Z5294,Z583,Z583⟩,⟨(R u57 Z1244 57),(R Z6835 u44 44),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2433,(R Z7682 u44 44),Z2433,Z2433⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4182 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z795,(R (R Z5584 u60 60) u124 124),Z795,Z795⟩,⟨(R u36 Z1714 36),(R Z7014 u52 52),(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z302 7),(R (R Z4824 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z964,Z6041,Z964,Z964⟩,⟨Z1937,(R Z7274 u44 44),Z1937,Z1937⟩,(R u123 (R u121 Z3059 121) 123)⟩,⟨⟨Z476,(R (R Z5086 u60 60) u124 124),Z476,Z476⟩,⟨(R u94 Z1113 94),Z6716,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2224,(R Z7510 u52 52),Z2224,Z2224⟩,Z3500⟩,⟨⟨Z629,Z5375,Z629,Z629⟩,⟨(R u123 Z1385 123),(R Z6867 u52 52),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2463,(R (R Z7725 u52 52) u104 104),Z2463,Z2463⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4548 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R (R Z5772 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z7060,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2852⟩,⟨⟨(R u71 Z325 71),Z4884,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z997,Z6265,Z997,Z997⟩,⟨(R u7 Z1992 7),Z7323,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u123 Z3256 123)⟩,⟨⟨Z503,(R (R Z5176 u60 60) u124 124),Z503,Z503⟩,⟨(R u71 Z1158 71),(R Z6759 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7582,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3566⟩,⟨⟨Z663,(R (R Z5413 u60 60) u124 124),Z663,Z663⟩,⟨(R Z1471 u30 30),Z6893,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2522 57),(R Z7785 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3786⟩⟩,⟨⟨⟨Z184,(R (R Z4688 u60 60) u124 124),Z184,Z184⟩,⟨Z892,(R (R Z5809 u60 60) u124 124),Z892,Z892⟩,⟨Z1817,(R Z7140 u104 104),Z1817,Z1817⟩,Z2875⟩,⟨⟨(R u7 Z341 7),Z4931,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,Z6489,Z1023,Z1023⟩,⟨(R u36 Z2047 36),Z7425,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3373⟩,⟨⟨Z545,Z5221,Z545,Z545⟩,⟨(R u32 Z1200 32),Z6807,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2404,Z7634,Z2404,Z2404⟩,Z3642⟩,⟨⟨(R u7 Z710 7),Z5468,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 Z1555 32),Z6925,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2635 u52 52) u59 59),(R (R Z7813 u44 44) u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z762,Z5550,Z762,Z762⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6978 u44 44),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨Z269,(R (R Z4766 u60 60) u124 124),Z269,Z269⟩,⟨Z935,(R (R Z5860 u60 60) u124 124),Z935,Z935⟩,⟨Z1909,(R Z7213 u52 52),Z1909,Z1909⟩,(R u57 Z2944 57)⟩,⟨⟨Z450,Z5037,Z450,Z450⟩,⟨Z1079,(R (R Z6675 u44 44) u104 104),Z1079,Z1079⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7480 u104 104),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3447⟩,⟨⟨(R Z593 u92 92),(R (R Z5305 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1290 28),Z6849,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2438,Z7697,Z2438,Z2438⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4248 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z805 u96 96),(R (R Z5730 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1726 36),(R (R Z7027 u44 44) u104 104),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2825⟩,⟨⟨(R u7 Z309 7),(R (R Z4857 u60 60) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z969,Z6059,Z969,Z969⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7288 u44 44) u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z481,Z5108,Z481,Z481⟩,⟨(R Z1125 u118 118),(R Z6726 u104 104),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u123 Z2234 123),(R Z7520 u52 52),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3506⟩,⟨⟨Z638,Z5384,Z638,Z638⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z6878 u44 44),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7769,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4616 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z871,Z5780,Z871,Z871⟩,⟨(R Z1764 u100 100),Z7068,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2857⟩,⟨⟨(R u71 Z329 71),(R (R Z4892 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1003,Z6315,Z1003,Z1003⟩,⟨(R u7 Z1997 7),(R Z7366 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318⟩,⟨⟨Z519,Z5182,Z519,Z519⟩,⟨(R u71 Z1167 71),Z6784,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2316 u46 46),Z7597,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3589⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5421,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1481 94),(R Z6897 u44 44),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7790 u104 104),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3801⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4704 u60 60) u124 124),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z902,(R (R Z5821 u60 60) u124 124),Z902,Z902⟩,⟨(R u36 Z1831 36),(R Z7150 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2888⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1046,(R Z6581 u104 104),Z1046,Z1046⟩,⟨(R u57 Z2086 57),(R Z7442 u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382⟩,⟨⟨Z551,(R (R Z5233 u60 60) u124 124),Z551,Z551⟩,⟨Z1215,Z6812,Z1215,Z1215⟩,⟨Z2413,Z7652,Z2413,Z2413⟩,Z3653⟩,⟨⟨(R u7 Z719 7),(R (R Z5479 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1563 32),Z6933,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2645,(R (R Z7823 u44 44) u104 104),Z2645,Z2645⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z5498,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,Z6939,Z1591,Z1591⟩,⟨(R u123 Z2656 123),(R Z7830 u52 52),(R u123 Z2656 123),(R u123 Z2656 123)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4732 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z908,(R (R Z5835 u60 60) u124 124),Z908,Z908⟩,⟨Z1879,(R Z7167 u44 44),Z1879,Z1879⟩,Z2911⟩,⟨⟨(R u71 Z368 71),Z4962,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1056,Z6597,Z1056,Z1056⟩,⟨(R u57 Z2097 57),Z7458,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3390⟩,⟨⟨(R u28 Z563 28),(R (R Z5275 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1229 u96 96),Z6818,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2425,Z7660,Z2425,Z2425⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3979,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z774 32),(R (R Z5570 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1666 1),(R Z6990 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2735⟩,⟨⟨Z292,(R (R Z4797 u60 60) u124 124),Z292,Z292⟩,⟨Z943,(R (R Z5869 u60 60) u124 124),Z943,Z943⟩,⟨Z1921,(R Z7260 u104 104),Z1921,Z1921⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z459,(R (R Z5049 u60 60) u124 124),Z459,Z459⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6689 u44 44),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2212 u44 44) u59 59),Z7492,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3455⟩,⟨⟨(R Z598 u92 92),(R (R Z5325 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z6855,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z2448,Z7705,Z2448,Z2448⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4361 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z810 u96 96),(R (R Z5745 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1744,Z7044,Z1744,Z1744⟩,Z2833⟩,⟨⟨(R u7 Z317 7),Z4869,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z975 28),(R Z6081 u104 104),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7298,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,Z3231⟩,⟨⟨Z487,(R (R Z5146 u60 60) u124 124),Z487,Z487⟩,⟨(R u7 Z1139 7),Z6739,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2275,(R Z7558 u104 104),Z2275,Z2275⟩,Z3528⟩,⟨⟨Z649,Z5397,Z649,Z649⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6885,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7775,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4642 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z881,Z5785,Z881,Z881⟩,⟨Z1803,Z7075,Z1803,Z1803⟩,Z2863⟩,⟨⟨Z334,(R (R Z4903 u60 60) u124 124),Z334,Z334⟩,⟨Z1015,(R Z6381 u104 104),Z1015,Z1015⟩,⟨(R u71 Z2022 71),(R Z7389 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3335⟩,⟨⟨Z529,Z5202,Z529,Z529⟩,⟨(R u71 Z1175 71),Z6790,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7605,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R u94 Z686 94),(R (R Z5429 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6911,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z7796 u52 52),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R (R Z5506 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),(R Z6955 u44 44),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2662 u113 113),(R (R Z7846 u52 52) u104 104),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4746,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z912,(R (R Z5848 u60 60) u124 124),Z912,Z912⟩,⟨Z1898,(R Z7172 u52 52),Z1898,Z1898⟩,(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z5010 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1070,(R Z6639 u44 44),Z1070,Z1070⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7463 u104 104),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3425⟩,⟨⟨Z577,Z5284,Z577,Z577⟩,⟨(R Z1234 u96 96),Z6832,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2430,(R Z7669 u44 44),Z2430,Z2430⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4116 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z785,Z5580,Z785,Z785⟩,⟨(R u65 Z1698 65),(R Z7005 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2744 u54 54)⟩,⟨⟨Z296,(R (R Z4811 u60 60) u124 124),Z296,Z296⟩,⟨Z948,(R Z6009 u104 104),Z948,Z948⟩,⟨Z1925,Z7266,Z1925,Z1925⟩,(R u123 (R u121 Z3056 121) 123)⟩,⟨⟨Z469,Z5067,Z469,Z469⟩,⟨(R u94 Z1107 94),(R Z6709 u52 52),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u123 Z2221 123),Z7503,(R u123 Z2221 123),(R u123 Z2221 123)⟩,Z3489⟩,⟨⟨Z620,Z5369,Z620,Z620⟩,⟨(R u28 Z1349 28),(R Z6861 u52 52),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2452,(R Z7714 u44 44),Z2452,Z2452⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4408,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R (R Z5759 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z7054,Z1757,Z1757⟩,Z2849⟩,⟨⟨(R u71 Z321 71),(R (R Z4881 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z982,Z6209,Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z7303 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3235 u64 64)⟩,⟨⟨Z491,(R (R Z5163 u60 60) u124 124),Z491,Z491⟩,⟨(R u7 Z1146 7),Z6755,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2291 u124 124),Z7567,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3550⟩,⟨⟨Z653,Z5407,Z653,Z653⟩,⟨Z1461,Z6889,Z1461,Z1461⟩,⟨(R u57 Z2515 57),(R Z7780 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4668 u60 60) u124 124),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z885,(R (R Z5794 u60 60) u124 124),Z885,Z885⟩,⟨(R Z1814 u100 100),(R Z7126 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2872⟩,⟨⟨(R u7 Z338 7),(R (R Z4919 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1020 u92 92),Z6465,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2041 36),(R Z7407 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3355⟩,⟨⟨Z541,Z5216,Z541,Z541⟩,⟨(R u32 Z1193 32),(R Z6802 u44 44),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7614 u44 44),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3617⟩,⟨⟨(R Z700 u110 110),Z5464,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6920,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2626,(R (R Z7808 u44 44) u104 104),Z2626,Z2626⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z5544,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u96 96),Z6973,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2705,(R (R Z7851 u44 44) u52 52),Z2705,Z2705⟩⟩,⟨⟨Z262,Z4754,Z262,Z262⟩,⟨Z916,(R (R Z5855 u60 60) u124 124),Z916,Z916⟩,⟨Z1903,(R Z7198 u44 44),Z1903,Z1903⟩,(R u57 Z2937 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5027 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1075,Z6649,Z1075,Z1075⟩,⟨Z2177,Z7471,Z2177,Z2177⟩,Z3443⟩,⟨⟨Z585,(R (R Z5296 u60 60) u124 124),Z585,Z585⟩,⟨(R u57 Z1245 57),(R Z6837 u52 52),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2434,(R (R Z7683 u44 44) u52 52),Z2434,Z2434⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R (R Z4183 u60 60) u124 124),Z35,Z35⟩,⟨Z797,(R (R Z5586 u60 60) u124 124),Z797,Z797⟩,⟨(R u36 Z1715 36),(R Z7018 u44 44),(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z304 7),Z4825,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z966,Z6043,Z966,Z966⟩,⟨(R (R Z1945 u46 46) u54 54),Z7275,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u123 (R u121 Z3060 121) 123)⟩,⟨⟨Z478,Z5088,Z478,Z478⟩,⟨Z1114,Z6723,Z1114,Z1114⟩,⟨(R u123 Z2225 123),Z7513,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3501⟩,⟨⟨Z631,Z5376,Z631,Z631⟩,⟨(R u123 Z1386 123),(R Z6869 u104 104),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7727 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4582 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),Z5775,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),Z7061,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2853⟩,⟨⟨(R u71 Z326 71),Z4886,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z999,(R Z6273 u104 104),Z999,Z999⟩,⟨(R u7 Z1993 7),(R Z7349 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3257⟩,⟨⟨Z514,Z5178,Z514,Z514⟩,⟨(R u71 Z1161 71),(R Z6760 u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,(R Z7584 u44 44),Z2295,Z2295⟩,Z3569⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5414,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),Z6894,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,(R (R Z7787 u44 44) u104 104),Z2560,Z2560⟩,Z3787⟩⟩,⟨⟨⟨Z188,(R (R Z4701 u60 60) u124 124),Z188,Z188⟩,⟨Z894,(R (R Z5812 u60 60) u124 124),Z894,Z894⟩,⟨(R u36 Z1819 36),(R Z7141 u44 44),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2876⟩,⟨⟨(R u7 Z342 7),(R (R Z4935 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,Z6497,Z1032,Z1032⟩,⟨(R u36 Z2048 36),Z7437,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3375⟩,⟨⟨Z546,Z5225,Z546,Z546⟩,⟨Z1205,Z6809,Z1205,Z1205⟩,⟨Z2405,Z7636,Z2405,Z2405⟩,Z3645⟩,⟨⟨(R u7 Z713 7),Z5469,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1557 32),(R Z6927 u104 104),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2637 u52 52) u59 59),(R Z7817 u52 52),(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z768 32),(R (R Z5557 u60 60) u124 124),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1614 32),(R Z6980 u52 52),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z270,Z4767,Z270,Z270⟩,⟨Z938,(R (R Z5862 u60 60) u124 124),Z938,Z938⟩,⟨Z1911,Z7221,Z1911,Z1911⟩,(R u57 Z2945 57)⟩,⟨⟨Z452,Z5038,Z452,Z452⟩,⟨Z1082,(R Z6677 u104 104),Z1082,Z1082⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7483 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3449⟩,⟨⟨Z594,(R (R Z5308 u60 60) u124 124),Z594,Z594⟩,⟨(R u28 Z1291 28),(R Z6851 u104 104),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2439,(R Z7701 u44 44),Z2439,Z2439⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4305 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z806,Z5734,Z806,Z806⟩,⟨(R u36 Z1727 36),(R (R Z7032 u44 44) u52 52),(R u36 Z1727 36),(R u36 Z1727 36)⟩,Z2826⟩,⟨⟨(R u7 Z312 7),Z4861,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z970,Z6065,Z970,Z970⟩,⟨Z1957,(R Z7289 u44 44),Z1957,Z1957⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z482,Z5109,Z482,Z482⟩,⟨Z1129,(R Z6727 u44 44),Z1129,Z1129⟩,⟨(R u123 Z2235 123),Z7531,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3519⟩,⟨⟨Z641,Z5386,Z641,Z641⟩,⟨(R u28 Z1396 28),(R (R Z6879 u44 44) u52 52),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2487,Z7770,Z2487,Z2487⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,(R (R Z5781 u60 60) u124 124),Z873,Z873⟩,⟨Z1765,Z7069,Z1765,Z1765⟩,Z2858⟩,⟨⟨(R u71 Z330 71),Z4894,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1006,(R Z6329 u104 104),Z1006,Z1006⟩,⟨(R u71 Z2016 71),Z7367,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3319⟩,⟨⟨Z520,(R (R Z5185 u60 60) u124 124),Z520,Z520⟩,⟨(R u71 Z1169 71),Z6785,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2318 u46 46),Z7598,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3591⟩,⟨⟨Z679,Z5424,Z679,Z679⟩,⟨Z1487,Z6898,Z1487,Z1487⟩,⟨(R Z2585 u54 54),(R Z7791 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3803⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4714 u60 60) u124 124),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z903,(R (R Z5826 u60 60) u124 124),Z903,Z903⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7154 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4948,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1049,(R Z6585 u44 44),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z7453,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨(R u28 Z552 28),Z5234,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1220,(R Z6813 u104 104),Z1220,Z1220⟩,⟨Z2414,(R Z7655 u104 104),Z2414,Z2414⟩,Z3654⟩,⟨⟨(R u7 Z720 7),(R (R Z5486 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,Z6934,Z1566,Z1566⟩,⟨Z2646,(R (R Z7825 u52 52) u104 104),Z2646,Z2646⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R (R Z5501 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1592,(R Z6941 u104 104),Z1592,Z1592⟩,⟨(R u123 Z2657 123),(R Z7832 u52 52),(R u123 Z2657 123),(R u123 Z2657 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4733,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z909,(R (R Z5837 u60 60) u124 124),Z909,Z909⟩,⟨Z1893,(R (R Z7168 u44 44) u52 52),Z1893,Z1893⟩,(R (R (R Z2925 u104 104) u118 118) u128 128)⟩,⟨⟨(R Z386 u104 104),(R (R Z4964 u60 60) u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1058,Z6603,Z1058,Z1058⟩,⟨(R u57 Z2099 57),(R Z7459 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3412⟩,⟨⟨Z573,Z5276,Z573,Z573⟩,⟨(R Z1230 u96 96),Z6822,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2427,(R Z7663 u44 44),Z2427,Z2427⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4042 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z777 32),(R (R Z5575 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1672 1),Z7001,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2740 u54 54)⟩,⟨⟨Z293,Z4799,Z293,Z293⟩,⟨Z944,(R (R Z5871 u60 60) u124 124),Z944,Z944⟩,⟨Z1922,(R Z7261 u44 44),Z1922,Z1922⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z460,(R (R Z5052 u60 60) u124 124),Z460,Z460⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z6695 u44 44) u52 52),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2213 u44 44) u59 59),Z7494,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,Z3456⟩,⟨⟨Z599,Z5333,Z599,Z599⟩,⟨Z1341,Z6857,Z1341,Z1341⟩,⟨Z2449,(R Z7707 u104 104),Z2449,Z2449⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4362 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R (R Z5748 u60 60) u124 124),Z811,Z811⟩,⟨Z1746,Z7046,Z1746,Z1746⟩,Z2834⟩,⟨⟨(R u71 Z318 71),(R (R Z4874 u60 60) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z976,(R Z6083 u104 104),Z976,Z976⟩,⟨Z1977,Z7299,Z1977,Z1977⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z488,Z5150,Z488,Z488⟩,⟨(R u7 Z1141 7),(R Z6743 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2281,(R Z7563 u44 44),Z2281,Z2281⟩,Z3531⟩,⟨⟨Z650,(R (R Z5401 u60 60) u124 124),Z650,Z650⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6886,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7777 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4644 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R (R Z5786 u60 60) u124 124),Z882,Z882⟩,⟨Z1805,(R Z7077 u104 104),Z1805,Z1805⟩,Z2864⟩,⟨⟨(R u7 Z335 7),Z4907,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1017 u92 92),(R Z6395 u52 52),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),(R Z7392 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341⟩,⟨⟨Z531,Z5204,Z531,Z531⟩,⟨Z1177,Z6793,Z1177,Z1177⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7607 u104 104),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3610⟩,⟨⟨Z689,Z5458,Z689,Z689⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z6912 u104 104),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z7799 u44 44),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R (R Z5508 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u96 96),(R Z6957 u52 52),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2693,(R (R Z7848 u52 52) u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4749 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z913,Z5849,Z913,Z913⟩,⟨Z1899,Z7179,Z1899,Z1899⟩,(R (R (R Z2930 u104 104) u118 118) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5014,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1072,Z6641,Z1072,Z1072⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7466 u52 52),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3427⟩,⟨⟨Z579,(R (R Z5290 u60 60) u124 124),Z579,Z579⟩,⟨(R u57 Z1239 57),Z6833,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2431,(R Z7671 u52 52),Z2431,Z2431⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z788,(R (R Z5582 u60 60) u124 124),Z788,Z788⟩,⟨(R (R Z1706 u105 105) u113 113),Z7006,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2761⟩,⟨⟨Z297,Z4812,Z297,Z297⟩,⟨Z952,Z6029,Z952,Z952⟩,⟨Z1928,(R Z7267 u104 104),Z1928,Z1928⟩,(R u123 (R u121 Z3057 121) 123)⟩,⟨⟨Z470,Z5069,Z470,Z470⟩,⟨Z1108,Z6713,Z1108,Z1108⟩,⟨Z2222,Z7505,Z2222,Z2222⟩,Z3491⟩,⟨⟨Z625,Z5370,Z625,Z625⟩,⟨Z1358,(R Z6865 u44 44),Z1358,Z1358⟩,⟨Z2453,Z7715,Z2453,Z2453⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4414 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z830 1),Z5761,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1758,Z7055,Z1758,Z1758⟩,Z2850⟩,⟨⟨(R u71 Z322 71),Z4882,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z984 28),(R Z6213 u104 104),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z7311,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u123 Z3254 123)⟩,⟨⟨Z492,(R (R Z5170 u60 60) u124 124),Z492,Z492⟩,⟨(R u7 Z1148 7),Z6756,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7579,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3563⟩,⟨⟨Z654,Z5408,Z654,Z654⟩,⟨(R Z1469 u30 30),Z6890,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2518 57),Z7781,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩⟩,⟨⟨⟨Z162,Z4672,Z162,Z162⟩,⟨Z887,(R (R Z5800 u60 60) u124 124),Z887,Z887⟩,⟨(R Z1815 u100 100),Z7137,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2873⟩,⟨⟨(R u7 Z339 7),Z4926,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1021 u92 92),(R Z6473 u104 104),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2042 36),(R Z7409 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3357⟩,⟨⟨Z543,Z5218,Z543,Z543⟩,⟨Z1195,(R Z6804 u52 52),Z1195,Z1195⟩,⟨Z2401,Z7615,Z2401,Z2401⟩,Z3619⟩,⟨⟨Z705,Z5465,Z705,Z705⟩,⟨Z1553,Z6923,Z1553,Z1553⟩,⟨Z2632,(R (R Z7810 u52 52) u104 104),Z2632,Z2632⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),Z5545,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1605,Z6975,Z1605,Z1605⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7852 u52 52),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z267,Z4759,Z267,Z267⟩,⟨Z917,(R (R Z5858 u60 60) u124 124),Z917,Z917⟩,⟨Z1905,Z7202,Z1905,Z1905⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5034 u60 60) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1076,(R Z6653 u104 104),Z1076,Z1076⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z7473,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z587,Z5297,Z587,Z587⟩,⟨(R u57 Z1248 57),Z6838,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2435,(R Z7684 u44 44),Z2435,Z2435⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4184 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,(R (R Z5715 u60 60) u124 124),Z799,Z799⟩,⟨(R u36 Z1723 36),Z7019,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z305 7),Z4852,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z967,Z6047,Z967,Z967⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7278 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u123 Z3069 123) u124 124)⟩,⟨⟨Z479,(R (R Z5100 u60 60) u124 124),Z479,Z479⟩,⟨(R u94 Z1116 94),Z6724,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u123 Z2232 123),Z7515,(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3503⟩,⟨⟨Z632,(R (R Z5380 u60 60) u124 124),Z632,Z632⟩,⟨(R u123 Z1387 123),(R (R Z6874 u44 44) u104 104),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7728 u44 44) u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4584 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z5777 u60 60) u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z1762 u100 100),(R Z7063 u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2854⟩,⟨⟨(R u71 Z327 71),(R (R Z4887 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1000,Z6305,Z1000,Z1000⟩,⟨(R u7 Z1995 7),(R Z7351 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z515,Z5180,Z515,Z515⟩,⟨(R u71 Z1163 71),Z6764,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2308,(R Z7586 u52 52),Z2308,Z2308⟩,Z3570⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5415 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z6895,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2570,(R Z7788 u104 104),Z2570,Z2570⟩,Z3789⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4702 u60 60) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z897,(R (R Z5814 u60 60) u124 124),Z897,Z897⟩,⟨(R u36 Z1822 36),Z7142,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2877⟩,⟨⟨(R u7 Z343 7),Z4941,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1038,(R Z6513 u104 104),Z1038,Z1038⟩,⟨(R u36 Z2049 36),(R Z7440 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3376⟩,⟨⟨Z547,Z5230,Z547,Z547⟩,⟨Z1209,Z6810,Z1209,Z1209⟩,⟨Z2407,(R Z7639 u44 44),Z2407,Z2407⟩,Z3649⟩,⟨⟨(R u7 Z714 7),(R (R Z5471 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1560 32),(R Z6928 u44 44),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2638 u52 52) u59 59),(R Z7821 u52 52),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z770 32),Z5562,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6983,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨Z288,Z4769,Z288,Z288⟩,⟨Z940,(R (R Z5864 u60 60) u124 124),Z940,Z940⟩,⟨Z1914,Z7257,Z1914,Z1914⟩,(R u57 Z2946 57)⟩,⟨⟨Z453,(R (R Z5040 u60 60) u124 124),Z453,Z453⟩,⟨Z1088,(R (R Z6681 u52 52) u104 104),Z1088,Z1088⟩,⟨Z2189,(R (R Z7484 u44 44) u52 52),Z2189,Z2189⟩,Z3451⟩,⟨⟨(R Z595 u92 92),Z5309,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1302 28),(R Z6852 u44 44),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2440,Z7702,Z2440,Z2440⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4306 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z807 u96 96),(R (R Z5736 u60 60) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1728 36),(R Z7033 u44 44),(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2827⟩,⟨⟨(R u7 Z314 7),Z4862,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z971,Z6067,Z971,Z971⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z7293,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z484,Z5111,Z484,Z484⟩,⟨(R u7 Z1132 7),Z6731,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2237 u105 105),(R Z7535 u44 44),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3522⟩,⟨⟨Z644,(R (R Z5388 u60 60) u124 124),Z644,Z644⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z6880 u44 44),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7771 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z5782,Z875,Z875⟩,⟨(R u36 Z1773 36),Z7071,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2859⟩,⟨⟨(R u71 Z331 71),(R (R Z4896 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1008,(R Z6333 u44 44),Z1008,Z1008⟩,⟨(R u71 Z2018 71),(R Z7375 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321⟩,⟨⟨Z522,(R (R Z5188 u60 60) u124 124),Z522,Z522⟩,⟨(R u71 Z1171 71),Z6786,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2320 u46 46),Z7599,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3593⟩,⟨⟨Z680,Z5425,Z680,Z680⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6899 u52 52),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7792 u44 44) u52 52),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3805⟩⟩,⟨⟨⟨Z194,(R (R Z4716 u60 60) u124 124),Z194,Z194⟩,⟨Z904,(R (R Z5830 u60 60) u124 124),Z904,Z904⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z7155,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4950 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1050,(R Z6587 u44 44),Z1050,Z1050⟩,⟨(R u57 Z2091 57),Z7454,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3385⟩,⟨⟨(R u28 Z554 28),(R (R Z5266 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1221,(R Z6814 u44 44),Z1221,Z1221⟩,⟨Z2418,(R Z7656 u44 44),Z2418,Z2418⟩,Z3656⟩,⟨⟨(R u7 Z722 7),(R (R Z5492 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1569,Z6935,Z1569,Z1569⟩,⟨(R u123 Z2647 123),(R Z7827 u44 44),(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z5502,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1594,(R Z6942 u44 44),Z1594,Z1594⟩,⟨Z2658,(R (R Z7843 u44 44) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4736,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z910,(R (R Z5841 u60 60) u124 124),Z910,Z910⟩,⟨Z1894,(R Z7169 u44 44),Z1894,Z1894⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨Z387,(R (R Z4977 u60 60) u124 124),Z387,Z387⟩,⟨Z1062,(R Z6623 u52 52),Z1062,Z1062⟩,⟨Z2136,Z7460,Z2136,Z2136⟩,Z3422⟩,⟨⟨Z574,Z5277,Z574,Z574⟩,⟨(R Z1232 u96 96),(R Z6827 u52 52),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2428,(R Z7665 u52 52),Z2428,Z2428⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4044 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z778 32),Z5576,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1689 65),Z7002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2741 u54 54)⟩,⟨⟨Z294,Z4802,Z294,Z294⟩,⟨Z945,(R (R Z5872 u60 60) u124 124),Z945,Z945⟩,⟨Z1923,(R Z7263 u52 52),Z1923,Z1923⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z462,(R (R Z5054 u60 60) u124 124),Z462,Z462⟩,⟨Z1103,(R Z6697 u44 44),Z1103,Z1103⟩,⟨(R (R Z2214 u44 44) u59 59),(R Z7497 u44 44),(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,Z3458⟩,⟨⟨Z603,(R (R Z5338 u60 60) u124 124),Z603,Z603⟩,⟨(R u28 Z1346 28),(R Z6858 u104 104),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2450,(R Z7708 u44 44),Z2450,Z2450⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4363 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),(R (R Z5750 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z7048 u104 104),Z1755,Z1755⟩,Z2836⟩,⟨⟨(R u71 Z319 71),Z4875,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z978 28),(R Z6093 u52 52),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),Z7300,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z489,(R (R Z5155 u60 60) u124 124),Z489,Z489⟩,⟨(R u7 Z1143 7),(R Z6744 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7564 u52 52),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3534⟩,⟨⟨Z651,Z5404,Z651,Z651⟩,⟨(R (R u28 Z1418 28) u60 60),Z6887,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨(R u57 Z2509 57),(R Z7778 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4648,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z883,Z5787,Z883,Z883⟩,⟨Z1808,(R Z7078 u44 44),Z1808,Z1808⟩,Z2865⟩,⟨⟨(R u7 Z336 7),Z4914,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1018 u92 92),Z6457,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2024 u104 104),(R (R Z7393 u44 44) u52 52),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3351⟩,⟨⟨Z535,(R (R Z5206 u60 60) u124 124),Z535,Z535⟩,⟨Z1182,Z6795,Z1182,Z1182⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7610 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R u94 Z692 94),Z5460,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6918,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7801 u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R (R Z5540 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u96 96),Z6960,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2696,(R (R Z7849 u44 44) u52 52),Z2696,Z2696⟩⟩,⟨⟨Z247,Z4750,Z247,Z247⟩,⟨Z914,(R (R Z5850 u60 60) u124 124),Z914,Z914⟩,⟨Z1900,(R Z7184 u44 44),Z1900,Z1900⟩,(R u57 Z2935 57)⟩,⟨⟨(R u65 Z415 65),Z5015,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1073,(R Z6645 u52 52),Z1073,Z1073⟩,⟨(R Z2161 u46 46),(R Z7469 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3428⟩,⟨⟨Z581,Z5291,Z581,Z581⟩,⟨(R u57 Z1242 57),(R Z6834 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2432,(R Z7681 u104 104),Z2432,Z2432⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4176,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z791,Z5583,Z791,Z791⟩,⟨Z1712,(R Z7007 u52 52),Z1712,Z1712⟩,(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨⟨Z298,Z4816,Z298,Z298⟩,⟨Z954,Z6031,Z954,Z954⟩,⟨Z1931,(R Z7273 u104 104),Z1931,Z1931⟩,(R u123 (R u121 Z3058 121) 123)⟩,⟨⟨Z473,(R (R Z5071 u60 60) u124 124),Z473,Z473⟩,⟨(R u94 Z1110 94),Z6715,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u123 Z2223 123),(R Z7508 u44 44),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3498⟩,⟨⟨Z626,(R (R Z5371 u60 60) u124 124),Z626,Z626⟩,⟨Z1384,Z6866,Z1384,Z1384⟩,⟨Z2454,Z7717,Z2454,Z2454⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4416 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R (R Z5766 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u100 100),Z7059,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2851⟩,⟨⟨(R u71 Z324 71),Z4883,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z987 28),Z6257,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),(R Z7316 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u123 Z3255 123)⟩,⟨⟨Z493,Z5172,Z493,Z493⟩,⟨(R u7 Z1149 7),Z6757,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7581,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3564⟩,⟨⟨Z657,(R (R Z5410 u60 60) u124 124),Z657,Z657⟩,⟨(R Z1470 u30 30),Z6892,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2521 57),(R Z7783 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3784⟩⟩,⟨⟨⟨Z181,(R (R Z4685 u60 60) u124 124),Z181,Z181⟩,⟨Z891,(R (R Z5805 u60 60) u124 124),Z891,Z891⟩,⟨(R Z1816 u100 100),Z7138,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2874⟩,⟨⟨(R u7 Z340 7),Z4927,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1022 u92 92),Z6481,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2044,Z7414,Z2044,Z2044⟩,Z3372⟩,⟨⟨Z544,(R (R Z5220 u60 60) u124 124),Z544,Z544⟩,⟨(R u32 Z1197 32),Z6806,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2402,(R Z7627 u44 44),Z2402,Z2402⟩,Z3620⟩,⟨⟨(R u7 Z707 7),Z5466,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 Z1554 32),Z6924,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z7812 u44 44),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R (R Z5549 u60 60) u124 124),Z758,Z758⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6976,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2714 u124 124)⟩,⟨⟨Z268,Z4761,Z268,Z268⟩,⟨Z926,Z5859,Z926,Z926⟩,⟨Z1908,Z7206,Z1908,Z1908⟩,(R u57 Z2943 57)⟩,⟨⟨Z440,Z5036,Z440,Z440⟩,⟨Z1077,(R (R Z6673 u44 44) u104 104),Z1077,Z1077⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R Z7479 u44 44) u104 104),(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,Z3446⟩,⟨⟨Z590,(R (R Z5301 u60 60) u124 124),Z590,Z590⟩,⟨Z1288,Z6848,Z1288,Z1288⟩,⟨Z2437,(R Z7687 u52 52),Z2437,Z2437⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4246 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z802,(R (R Z5723 u60 60) u124 124),Z802,Z802⟩,⟨(R u36 Z1724 36),(R Z7025 u52 52),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨(R u7 Z308 7),Z4856,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z968,Z6057,Z968,Z968⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7287 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z480,Z5101,Z480,Z480⟩,⟨(R u94 Z1119 94),Z6725,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2233,(R Z7518 u44 44),Z2233,Z2233⟩,Z3505⟩,⟨⟨Z635,Z5382,Z635,Z635⟩,⟨(R (R Z1388 u89 89) u92 92),(R (R Z6876 u52 52) u104 104),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7732 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3757⟩⟩,⟨⟨⟨Z87,(R (R Z4614 u60 60) u124 124),Z87,Z87⟩,⟨Z864,Z5779,Z864,Z864⟩,⟨Z1763,(R Z7064 u44 44),Z1763,Z1763⟩,Z2855⟩,⟨⟨(R u71 Z328 71),Z4888,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1002,Z6313,Z1002,Z1002⟩,⟨(R u7 Z1996 7),Z7362,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317⟩,⟨⟨Z518,(R (R Z5181 u60 60) u124 124),Z518,Z518⟩,⟨(R u71 Z1165 71),(R Z6775 u44 44),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z7587,Z2310,Z2310⟩,Z3586⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5417 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),(R Z6896 u104 104),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z7789 u52 52) u104 104),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3791⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4703 u60 60) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z899,(R (R Z5816 u60 60) u124 124),Z899,Z899⟩,⟨(R u36 Z1825 36),(R Z7143 u52 52),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2878⟩,⟨⟨(R u7 Z344 7),Z4945,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1044,(R Z6515 u104 104),Z1044,Z1044⟩,⟨Z2054,Z7441,Z2054,Z2054⟩,Z3378⟩,⟨⟨(R u28 Z549 28),Z5231,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1212,Z6811,Z1212,Z1212⟩,⟨Z2408,(R Z7641 u52 52),Z2408,Z2408⟩,Z3651⟩,⟨⟨(R u7 Z716 7),Z5472,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1562 32),Z6932,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u123 Z2644 123),Z7822,(R u123 Z2644 123),(R u123 Z2644 123)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z771,(R (R Z5564 u60 60) u124 124),Z771,Z771⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6985,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2719⟩,⟨⟨Z289,(R (R Z4782 u60 60) u124 124),Z289,Z289⟩,⟨Z941,(R (R Z5866 u60 60) u124 124),Z941,Z941⟩,⟨Z1919,Z7258,Z1919,Z1919⟩,(R u57 Z2947 57)⟩,⟨⟨Z456,Z5041,Z456,Z456⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z6683 u52 52) u104 104),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2207,(R Z7485 u44 44),Z2207,Z2207⟩,Z3452⟩,⟨⟨(R Z596 u92 92),(R (R Z5310 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1313 u30 30),Z6853,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2441,(R Z7703 u52 52),Z2441,Z2441⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4307 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z808 u96 96),(R (R Z5741 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1729,(R Z7036 u52 52),Z1729,Z1729⟩,Z2830⟩,⟨⟨(R u7 Z315 7),(R (R Z4866 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z972 28),Z6073,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z7294,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z485,(R (R Z5113 u60 60) u124 124),Z485,Z485⟩,⟨(R u7 Z1135 7),Z6732,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2269,(R Z7537 u52 52),Z2269,Z2269⟩,Z3524⟩,⟨⟨Z646,Z5391,Z646,Z646⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z6881 u52 52),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7772 u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4624,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z877,Z5783,Z877,Z877⟩,⟨Z1791,Z7073,Z1791,Z1791⟩,Z2860⟩,⟨⟨(R u71 Z332 71),(R (R Z4899 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1009,(R Z6343 u52 52),Z1009,Z1009⟩,⟨(R u71 Z2019 71),(R Z7381 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3322⟩,⟨⟨Z523,(R (R Z5190 u60 60) u124 124),Z523,Z523⟩,⟨(R u71 Z1172 71),(R Z6788 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2321,(R Z7600 u104 104),Z2321,Z2321⟩,Z3594⟩,⟨⟨(R u94 Z681 94),Z5426,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6900,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2602,(R Z7793 u44 44),Z2602,Z2602⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4724 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z905,(R (R Z5833 u60 60) u124 124),Z905,Z905⟩,⟨Z1871,(R (R Z7163 u44 44) u104 104),Z1871,Z1871⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4955,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1053,Z6589,Z1053,Z1053⟩,⟨(R u57 Z2093 57),(R Z7456 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3386⟩,⟨⟨(R u28 Z558 28),Z5271,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1224,(R Z6816 u52 52),Z1224,Z1224⟩,⟨Z2420,(R Z7658 u52 52),Z2420,Z2420⟩,Z3658⟩,⟨⟨(R u7 Z723 7),Z5495,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,Z6937,Z1579,Z1579⟩,⟨(R u123 Z2648 123),(R (R Z7828 u44 44) u52 52),(R u123 Z2648 123),(R u123 Z2648 123)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38297 ok38297)
