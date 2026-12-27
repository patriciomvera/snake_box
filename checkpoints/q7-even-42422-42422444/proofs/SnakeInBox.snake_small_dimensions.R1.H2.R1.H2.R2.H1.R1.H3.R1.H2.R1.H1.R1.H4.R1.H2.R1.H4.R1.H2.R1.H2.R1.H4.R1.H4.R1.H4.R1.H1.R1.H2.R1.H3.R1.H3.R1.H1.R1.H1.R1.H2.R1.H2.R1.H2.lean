import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30699 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486322014807327686684) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 1130484879725854732) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 972868785957175334) (lf 125908377247941) (lf 125908377247941)) (lf 7584211047)) (node (node (lf 24740152582149) (lf 1117024660258422824) (lf 24740152582149) (lf 24740152582149)) (node (lf 88859811084653856798556166) (lf 1130507970812559392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1695823) (lf 3162371)) (node (node (lf 945840594210685075) (lf 7527109351664846848054) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 26941055131685) (lf 1130525565549002822) (lf 26941055131685) (lf 26941055131685)) (lf 8191327264458147414166) (lf 3227975)) (node (node (lf 84122774184073) (lf 136354475966560) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 7231916392896497319958) (lf 135802505322663) (lf 135802505322663)) (lf 123710025179297) (lf 1053944576446644282))) (node (node (node (lf 1335443) (lf 8855211866882985787432) (lf 1335443) (lf 1335443)) (node (lf 6509830169) (lf 1130525561656688652) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 972881980096708670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1974385)) (node (node (lf 253969) (lf 8486484153190006341676) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 1130525563267301412) (lf 1384489) (lf 1384489)) (lf 16040845519) (lf 3293449)) (node (node (lf 99516339626117) (lf 8265123229802647207990) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288719399) (lf 5682272789415183171592) (lf 3288719399) (lf 3288719399)) (lf 15101272277) (lf 3424615)) (node (node (lf 32437539397651) (lf 1080989269256699990) (lf 32437539397651) (lf 32437539397651)) (node (lf 137451705688218) (lf 8191264178321450680342) (lf 137451705688218) (lf 137451705688218)) (lf 125909249589412) (lf 7895909108658213191704))) (node (node (node (lf 10000343173) (lf 1026922980896620584) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 1130488178931875862) (lf 15235063971) (lf 15235063971)) (lf 58829979623499) (lf 2056403)) (node (node (lf 1695879) (lf 125358017249356) (lf 1695879) (lf 1695879)) (node (lf 7046766601) (lf 1130511270018580522) (lf 7046766601) (lf 7046766601)) (lf 14295916739) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 8633995063081749282874) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226791) (lf 6493929530858903093260) (lf 12819226791) (lf 12819226791)) (lf 122610245001371) (lf 3219847)) (node (node (lf 120409073868947) (lf 136355147186282) (lf 120409073868947) (lf 120409073868947)) (node (lf 516145) (lf 7010528447911373914144) (lf 516145) (lf 516145)) (lf 1108012517094375590) (lf 136351522684952))) (node (node (node (lf 1630343) (lf 1117010366607048744) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 1130494776270176282) (lf 125906229469349) (lf 125906229469349)) (lf 1053955576194228418) (lf 2056411)) (node (node (lf 10805715081) (lf 1008926175378800730) (lf 10805715081) (lf 10805715081)) (node (lf 90068884478223274941366282) (lf 130853695766576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 990909030104334484) (lf 3326247)) (node (node (lf 1677910037) (lf 1008922878454530124) (lf 1677910037) (lf 1677910037)) (node (lf 132503030833297) (lf 6272613643467817746454) (lf 132503030833297) (lf 132503030833297)) (lf 6510338139) (lf 1053934680841994280)) (node (node (lf 121506840682645) (lf 1130480481410842632) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 8781650066171335786528) (lf 14161633475) (lf 14161633475)) (lf 9224435015574619766954) (lf 1117010365533306904)))) (node (node (node (node (lf 286731) (lf 8043618171436002656284) (lf 286731) (lf 286731)) (node (lf 12819112095) (lf 1130491476795719692) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 855777394668585002) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960495)) (node (node (lf 81000834017446539126980612) (lf 1053941280394788908) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100616656707747) (lf 1130522264463933472) (lf 100616656707747) (lf 100616656707747)) (lf 6375989319) (lf 3227907)) (node (node (lf 86321931657363) (lf 8264979114614571089974) (lf 86321931657363) (lf 86321931657363)) (node (lf 1351106279510458404) (lf 122059347443786) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 9076798001593970114710) (lf 3195211)) (node (node (lf 119307280507017) (lf 1080990368634110054) (lf 119307280507017) (lf 119307280507017)) (node (lf 135252682399894) (lf 792716004769005590) (lf 135252682399894) (lf 135252682399894)) (lf 15504023779) (lf 16644735111))) (node (node (node (lf 1089541) (lf 125356406538280) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 1130488178797658132) (lf 123705863938201) (lf 123705863938201)) (node (lf 1630345) (lf 8781623065464292442182) (lf 1630345) (lf 1630345)) (lf 202317723713584)) (node (node (lf 385035) (lf 1117019162968637484) (lf 385035) (lf 385035)) (node (lf 26940786663433) (lf 1130500274633703462) (lf 26940786663433) (lf 26940786663433)) (lf 1843405) (lf 3260685)) (node (node (lf 6641530511650192507012) (lf 1117015865104793654) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 8191029983444245594120) (lf 4228243499) (lf 4228243499)) (lf 16711950553) (lf 3457387)) (node (node (lf 50031738707987) (lf 8486511200076538052698) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 1071939182069088278) (lf 4228341807) (lf 4228341807)) (lf 61029942616135) (lf 954855490180153368))) (node (node (node (lf 11074117765) (lf 1026932876501418024) (lf 11074117765) (lf 11074117765)) (node (lf 1017906985415508131) (lf 1130496975025029142) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 99740291179273090748661770) (lf 16712130775)) (node (node (lf 927837191354318982) (lf 123159530864736) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121808009) (lf 1130525563669954602) (lf 97318121808009) (lf 97318121808009)) (lf 14430134419) (lf 3244315)) (node (node (lf 118208171548823) (lf 8265123232001670463546) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719401) (lf 6272586616372495335436) (lf 3288719401) (lf 3288719401)) (lf 9224362949183415074970) (lf 3408255)) (node (node (lf 981886983818403986) (lf 1117024664419172454) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 175926021586976) (lf 8191147090228696973344) (lf 175926021586976) (lf 175926021586976)) (lf 1621357445551800360) (lf 8633895965198249279512))) (node (node (node (lf 9739988966106397196292) (lf 8634058103580927934504) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 1130511268944838682) (lf 125905692565637) (lf 125905692565637)) (lf 1679437) (lf 2056413)) (node (node (lf 1319057) (lf 1053965470187470944) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 1130514569895690302) (lf 129204361732267) (lf 129204361732267)) (lf 52232775720983) (lf 3309867)) (node (node (lf 1677910025) (lf 136354744336460) (lf 1677910025) (lf 1677910025)) (node (lf 1080961229026328720) (lf 7305631311597431685142) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6376054863) (lf 119858848129114)) (node (node (lf 990879889489084556) (lf 1130491476527284232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1459208065340948484) (lf 7010555472807673069606) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 15906726093) (lf 1117012564556595224)))) (node (node (node (node (lf 548899) (lf 1117015863359963164) (lf 548899) (lf 548899)) (node (lf 14966579355) (lf 1130496974353940492) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854511622) (lf 855780693203468336) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 132507192058063)) (node (node (lf 112711552966797) (lf 8043618180232095678508) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875314855) (lf 130852622024736) (lf 127005875314855) (lf 127005875314855)) (lf 1695943) (lf 3293443)) (node (node (lf 117108525670547) (lf 1116994974383554614) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390243469) (lf 1130534362850115672) (lf 97318390243469) (lf 97318390243469)) (lf 14564384981) (lf 3391835)) (node (node (lf 720660063086346376) (lf 1026940576169934934) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 450585) (lf 7969849206241004863510) (lf 450585) (lf 450585)) (lf 15772475619) (lf 1035947770123173978))) (node (node (node (lf 4630585349) (lf 954863187835404328) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 1130494775867523092) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564237449) (lf 1071978764487688286) (lf 14564237449) (lf 14564237449)) (lf 16175194289)) (node (node (lf 647215) (lf 116560447832118) (lf 647215) (lf 647215)) (node (lf 3288670245) (lf 1130514568285077542) (lf 3288670245) (lf 3288670245)) (lf 15101173905) (lf 3244303)) (node (node (lf 7822230220957683957892) (lf 136354744156214) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 7969714090555602108424) (lf 7449600047) (lf 7449600047)) (lf 9150593986187843240088) (lf 3375473)) (node (node (lf 85232590957989897410068490) (lf 136354744451162) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 720660609754202138) (lf 4228341815) (lf 4228341815)) (lf 1612349146718330918) (lf 8855193843688383250456))) (node (node (node (lf 13221798021) (lf 1053958872312397864) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130211) (lf 1130512368188047382) (lf 125905424130211) (lf 125905424130211)) (lf 120410416455883) (lf 16577650871)) (node (node (lf 3288473613) (lf 131955623886960) (lf 3288473613) (lf 3288473613)) (node (lf 92919873962120) (lf 1130507971886301232) (lf 92919873962120) (lf 92919873962120)) (lf 119311307530389) (lf 3244321)) (node (node (lf 118209782145171) (lf 1117012566838296634) (lf 118209782145171) (lf 118209782145171)) (node (lf 7583703085) (lf 7010438369321756573716) (lf 7583703085) (lf 7583703085)) (lf 14832853149) (lf 819738704125280280)) (node (node (lf 18143888236557) (lf 16845668388) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 7305766425083811184672) (lf 5033746499) (lf 5033746499)) (lf 199018987479082) (lf 1026932875427676184))) (node (node (node (lf 11342585993) (lf 1035953269895905320) (lf 11342585993) (lf 11342585993)) (node (lf 8412490009117514285188) (lf 1130525562596212762) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15906480331) (lf 140754267504860)) (node (node (lf 1812111379) (lf 131956697628784) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 138001460822078) (lf 129205167055019) (lf 129205167055019)) (lf 119311441748119) (lf 3506491)) (node (node (lf 2214797333) (lf 1008926177526284378) (lf 2214797333) (lf 2214797333)) (node (lf 1482900) (lf 720658410730946582) (lf 1482900) (lf 1482900)) (lf 1008928926440472734) (lf 16644472967)) (node (node (lf 2214846491) (lf 1130500272620437512) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 7969849215037097885734) (lf 117111747289283) (lf 117111747289283)) (lf 16175177901) (lf 1117019161626460184)))) (node (node (node (node (lf 1597573) (lf 8043555127638289121320) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 1130507969470382092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14430101703) (lf 8191246185913173721150) (lf 14430101703) (lf 14430101703)) (lf 1080995317913796782)) (node (node (lf 918828892453732493) (lf 125358554054700) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8486285992611741450374) (lf 1130500274499485732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966972619) (lf 3178761)) (node (node (lf 117108525703317) (lf 8043744286519220420662) (lf 117108525703317) (lf 117108525703317)) (node (lf 1062944631225090188) (lf 138004682096744) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709622509721) (lf 3375457)) (node (node (lf 972865490711134344) (lf 1026943874704867414) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 172627486793770) (lf 7453376400973216923670) (lf 172627486793770) (lf 172627486793770)) (lf 15772442787) (lf 16644866183))) (node (node (node (lf 2483200005) (lf 8633895973994342301736) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 1130512368053829652) (lf 2885984291) (lf 2885984291)) (lf 50033081294923) (lf 2056439)) (node (node (lf 1433745) (lf 136351657132086) (lf 1433745) (lf 1433745)) (node (lf 57727112224777) (lf 1130534359494672422) (lf 57727112224777) (lf 57727112224777)) (lf 1974417) (lf 3178773)) (node (node (lf 84022336846697872777953286) (lf 8855491097756464660534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 8191102041038283653128) (lf 16040468655) (lf 16040468655)) (lf 190221820583962) (lf 3482023)) (node (node (lf 120407060603027) (lf 8855491120846208843872) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844192414) (lf 6494001599448057430048) (lf 105015844192414) (lf 105015844192414)) (lf 135805189808295) (lf 116560313384984))) (node (node (node (lf 581639) (lf 1026938374059638824) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 137998776467478) (lf 99517413531813) (lf 99517413531813)) (lf 129206509461699) (lf 140754200477912)) (node (node (lf 9731940489) (lf 125358688338006) (lf 9731940489) (lf 9731940489)) (node (lf 32438747504683) (lf 1130522265537675312) (lf 32438747504683) (lf 32438747504683)) (lf 121510330671253) (lf 3211559)) (node (node (lf 7896026205551489900678) (lf 8634112156672061128762) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849709) (lf 6493947550754970746902) (lf 132503030849709) (lf 132503030849709)) (lf 14832738461) (lf 819747500218302504)) (node (node (lf 88521223397517) (lf 16845946950) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235326147) (lf 891800694129475616) (lf 15235326147) (lf 15235326147)) (lf 129207851638955) (lf 1053958871238656024))) (node (node (node (lf 221195) (lf 8634112146776456478760) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 1130494776672829472) (lf 1368103) (lf 1368103)) (lf 13758931085) (lf 25636356158)) (node (node (lf 14161191059) (lf 136354878357606) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 138001863475268) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211661586583) (lf 3547567)) (node (node (lf 48930482233353) (lf 136354073313370) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309015) (lf 8191102048734865047574) (lf 4228309015) (lf 4228309015)) (lf 193520556818520) (lf 1035927978913873974)) (node (node (lf 2080595991) (lf 1130522262853320712) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 882796793409601574) (lf 15369609413) (lf 15369609413)) (lf 8855504637150434525356) (lf 1116985077033926684))))) (node (node (node (node (node (lf 286725) (lf 8633895967397272535068) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 1130485979237498892) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 999890383721447462) (lf 117111747289221) (lf 117111747289221)) (lf 7449960551)) (node (node (lf 42334217805837) (lf 819754099771097132) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120682653817520134) (lf 1130511269347491872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5302214727) (lf 3187075)) (node (node (lf 1220629) (lf 954865387798216758) (lf 1220629) (lf 1220629)) (node (lf 26941055131661) (lf 138001997692998) (lf 26941055131661) (lf 26941055131661)) (lf 9076798002144061571222) (lf 3260743)) (node (node (lf 119307280507029) (lf 128658163007594) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802505322647) (lf 7305703369191469744150) (lf 135802505322647) (lf 135802505322647)) (lf 15101321377) (lf 119860995612762))) (node (node (node (lf 1597587) (lf 1116987276862521384) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 137998105378828) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630405) (lf 1071961172301643838) (lf 1630405) (lf 1630405)) (lf 62129856913457)) (node (node (lf 385041) (lf 8634058105779951190060) (lf 385041) (lf 385041)) (node (lf 22542605918217) (lf 137999715991588) (lf 22542605918217) (lf 22542605918217)) (lf 1695949) (lf 3178765)) (node (node (lf 117108525670533) (lf 8486484158687564480566) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228259887) (lf 5903633718300100444168) (lf 4228259887) (lf 4228259887)) (lf 123709622493337) (lf 3178857)) (node (node (lf 50029725442067) (lf 136354744418390) (lf 50029725442067) (lf 50029725442067)) (node (lf 137451504222362) (lf 8191327228716233981974) (lf 137451504222362) (lf 137451504222362)) (lf 1062975421309026468) (lf 1026906487148216344))) (node (node (node (lf 11074084997) (lf 8486340035802906968104) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 1130491477466808342) (lf 11476983971) (lf 11476983971)) (lf 58829979639883) (lf 1859795)) (node (node (lf 1433759) (lf 136353133527116) (lf 1433759) (lf 1433759)) (node (lf 97318121824421) (lf 1130512369530224682) (lf 97318121824421) (lf 97318121824421)) (lf 14295916691) (lf 3277079)) (node (node (lf 100615582834835) (lf 125358554169402) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 7305586270103599759372) (lf 16040452263) (lf 16040452263)) (lf 9224371956933029675210) (lf 3416479)) (node (node (lf 837756402579759250) (lf 136355549839472) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 516129) (lf 7010555469509138186272) (lf 516129) (lf 516129)) (lf 1108016365720617126) (lf 6863008534118911098904))) (node (node (node (lf 1122313) (lf 8265123222106065813544) (lf 1122313) (lf 1122313)) (node (lf 125905424130181) (lf 1130496975293464602) (lf 125905424130181) (lf 125905424130181)) (lf 1053962173398221003) (lf 2056379)) (node (node (lf 11879456905) (lf 125358956773466) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267570048622602) (lf 1130534360165761072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 990910679573102740) (lf 3195179)) (node (node (lf 18143619768329) (lf 125358554316876) (lf 18143619768329) (lf 18143619768329)) (node (lf 797232803100295312) (lf 6493974572352735019030) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510338135) (lf 136350717239336)) (node (node (lf 121506572181645) (lf 1130484879457419272) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 1071944679627227168) (lf 15235375299) (lf 15235375299)) (lf 9224444022773874507946) (lf 8265123213309972791320)))) (node (node (node (node (lf 548875) (lf 8633913981795782049820) (lf 548875) (lf 548875)) (node (lf 14966595743) (lf 1130493675819008012) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 7305766433879904206896) (lf 1630279) (lf 1630279)) (lf 110620845065368920025317422)) (node (node (lf 95118293082253) (lf 136351522848812) (lf 95118293082253) (lf 95118293082253)) (node (lf 127004935774371) (lf 122056528871456) (lf 127004935774371) (lf 127004935774371)) (lf 7449731143) (lf 3252619)) (node (node (lf 99516071190675) (lf 1026922981836144694) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390292645) (lf 1130525565817438282) (lf 97318390292645) (lf 97318390292645)) (lf 1777753) (lf 3244363)) (node (node (lf 88520954912905) (lf 1080992567657365610) (lf 88520954912905) (lf 88520954912905)) (node (lf 135252212498582) (lf 8781442895090918227990) (lf 135252212498582) (lf 135252212498582)) (lf 15772459235) (lf 981902375571374166))) (node (node (node (lf 872488965) (lf 1053941280126353448) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 87970862596116) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14564253833) (lf 999907975907491910) (lf 14564253833) (lf 14564253833)) (lf 132507192107185)) (node (node (lf 647179) (lf 1117021361991925804) (lf 647179) (lf 647179)) (node (lf 57727649128487) (lf 1130507971215212582) (lf 57727649128487) (lf 57727649128487)) (lf 1974477) (lf 3293453)) (node (node (lf 7822122132367603810436) (lf 1035953270835429430) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 675614717875765256) (lf 7449468971) (lf 7449468971)) (lf 15101272217) (lf 3211631)) (node (node (lf 85231410240267290920763402) (lf 1117015867520712794) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516155) (lf 7010483408616565243930) (lf 516155) (lf 516155)) (lf 61029942616103) (lf 8264898033328603856920))) (node (node (node (lf 13221601413) (lf 981901278274338856) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1130500273559961622) (lf 1351717) (lf 1351717)) (lf 99740291233317385855918090) (lf 16712130743)) (node (node (lf 1187857) (lf 15302557876) (lf 1187857) (lf 1187857)) (node (lf 792726454291169416) (lf 138000118644778) (lf 792726454291169416) (lf 792726454291169416)) (lf 14698569923) (lf 3277083)) (node (node (lf 118209782161559) (lf 1026940574290886714) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288703017) (lf 8191075021639542636556) (lf 3288703017) (lf 3288703017)) (lf 9224371956382669815962) (lf 3473791)) (node (node (lf 981886983952621714) (lf 1117024664687607914) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1597507) (lf 792721502327144480) (lf 1597507) (lf 1597507)) (lf 1925227) (lf 1116992773347000344))) (node (node (node (lf 9740061023700435124228) (lf 1026943871617859624) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436549) (lf 1130512368456482842) (lf 125906229436549) (lf 125906229436549)) (lf 42336231399437) (lf 2105581)) (node (node (lf 1450129) (lf 136354475704416) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 1130522266477199422) (lf 102815948431523) (lf 102815948431523)) (lf 48934106488855) (lf 3391789)) (node (node (lf 48929945346057) (lf 981902380738756694) (lf 48929945346057) (lf 48929945346057)) (node (lf 1080961229026295952) (lf 7453205264187376533526) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1008928926708973774) (lf 123157383012448)) (node (node (lf 990878240020267148) (lf 1130493675550572552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931139) (lf 792724800862027814) (lf 13758931139) (lf 13758931139)) (lf 15906726061) (lf 1026943870544117784)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136354743943196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 96766418878476) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 8781505959779352690736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192058031)) (node (node (lf 774704907479523460) (lf 8633913990591875072044) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127005875298467) (lf 1130534359092019232) (lf 127005875298467) (lf 127005875298467)) (lf 1827023) (lf 3318163)) (node (node (lf 117110136283283) (lf 1008922876978135094) (lf 117110136283283) (lf 117110136283283)) (node (lf 792728653582860428) (lf 138003608305758) (lf 792728653582860428) (lf 792728653582860428)) (lf 136903762043093) (lf 3473755)) (node (node (lf 7969714099905612644488) (lf 8486484176279750525014) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 335897) (lf 8191210135125922136086) (lf 335897) (lf 335897)) (lf 15504007363) (lf 1053962166686400519))) (node (node (node (lf 1409392645) (lf 7896026211044618059816) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837687255184) (lf 1130496974890811412) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1777801) (lf 16175177905)) (node (node (lf 81605370723245044590002182) (lf 981884786405228598) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786647049) (lf 1130522264866586662) (lf 26940786647049) (lf 26940786647049)) (lf 16174915729) (lf 3260687)) (node (node (lf 7822230220957885309060) (lf 8634112154473037873206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 8191075019440519381000) (lf 11879702699) (lf 11879702699)) (lf 1794139) (lf 3408241)) (node (node (lf 102815008792731) (lf 8634112174264247173210) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 7010510430214329516058) (lf 105015911309487) (lf 105015911309487)) (lf 127008828350631) (lf 1116985076765491224))) (node (node (node (lf 73735) (lf 1080980470076669992) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 1130514567211335702) (lf 99517413499043) (lf 99517413499043)) (lf 120410282221763) (lf 1117028512710705334)) (node (node (lf 2214731785) (lf 16644735156) (lf 2214731785) (lf 2214731785)) (node (lf 96768366002312) (lf 1130512369932877872) (lf 96768366002312) (lf 96768366002312)) (lf 117112149942421) (lf 3277089)) (node (node (lf 6715326495144419672198) (lf 1035953271103864890) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7583703081) (lf 7010483405318030360596) (lf 7583703081) (lf 7583703081)) (lf 15101305045) (lf 963853892201398296)) (node (node (lf 15944730714125) (lf 16845717546) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 7969849211738563002400) (lf 13356277955) (lf 13356277955)) (lf 130307900334251) (lf 1117004867975086104))) (node (node (node (lf 11342651529) (lf 1053967668405420072) (lf 11342651529) (lf 11342651529)) (node (lf 8412526037914533249156) (lf 137999044902938) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13758980237) (lf 7449862207)) (node (node (lf 1812127763) (lf 16644866228) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 1130534361105285182) (lf 129205167022243) (lf 129205167022243)) (lf 122610110881991) (lf 3522875)) (node (node (lf 1677893641) (lf 125358957035610) (lf 1677893641) (lf 1677893641)) (node (lf 12148048020) (lf 8781370837496880168982) (lf 12148048020) (lf 12148048020)) (lf 1004422578034032798) (lf 837769590141796359)) (node (node (lf 2214846487) (lf 1130507969201946632) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 8191210143922015158310) (lf 125907840311491) (lf 125907840311491)) (lf 15906676941) (lf 954855490448588828)))) (node (node (node (node (lf 1204359) (lf 8264916056523206393896) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 1130512367516958732) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 891817186803892286) (lf 15503843527) (lf 15503843527)) (lf 1080995317913600174)) (node (node (lf 918828892453707908) (lf 1080980470345105452) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486322021408760414342) (lf 1130507971080994852) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16040714443) (lf 3211529)) (node (node (lf 99516071190661) (lf 8634040096878999814198) (lf 99516071190661) (lf 99516071190661)) (node (lf 1062946280693858444) (lf 5534689829625983565832) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16711885015) (lf 3408225)) (node (node (lf 972865490711117960) (lf 8486511197877514797142) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 172627486793754) (lf 8191246163922941165590) (lf 172627486793754) (lf 172627486793754)) (lf 8634112179769926238370) (lf 1080992560946429959))) (node (node (node (lf 4630683653) (lf 8855256902879259574312) (lf 4630683653) (lf 4630683653)) (node (lf 2886000675) (lf 1130514567077117972) (lf 2886000675) (lf 2886000675)) (lf 58829174317131) (lf 2023651)) (node (node (lf 1695889) (lf 1053944579466543162) (lf 1695889) (lf 1695889)) (node (lf 3288670217) (lf 1130500274902138922) (lf 3288670217) (lf 3288670217)) (lf 1080987069697327248) (lf 3195157)) (node (node (lf 84023517438318590189256710) (lf 1117021362663014454) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 8781397851398063046664) (lf 11745452199) (lf 11745452199)) (lf 122610379350219) (lf 3252619)) (node (node (lf 120409073885339) (lf 1053968771943579750) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015844126878) (lf 7010510433512864399392) (lf 105015844126878) (lf 105015844126878)) (lf 1108016365720846534) (lf 1008905282778824728))) (node (node (node (lf 1122439) (lf 8486466136592473571368) (lf 1122439) (lf 1122439)) (node (lf 95119098552453) (lf 1130534358420930582) (lf 95119098552453) (lf 95119098552453)) (lf 129207314800843) (lf 16712122584)) (node (node (lf 10805715085) (lf 1035945574119817302) (lf 10805715085) (lf 10805715085)) (node (lf 58827026571307) (lf 122057602613296) (lf 58827026571307) (lf 58827026571307)) (lf 990910679573217476) (lf 3227943)) (node (node (lf 7896026205551422750854) (lf 8855473085556978401338) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849705) (lf 7010456384819777716246) (lf 132503030849705) (lf 132503030849705)) (lf 8265136760400524181660) (lf 963862688294420520)) (node (node (lf 86322065875085) (lf 16845979722) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 8191327234213792120864) (lf 13624729795) (lf 13624729795)) (lf 9224444023324234498250) (lf 136353670168600))) (node (node (node (lf 352267) (lf 1117019162700202024) (lf 352267) (lf 352267)) (node (lf 30239321546787) (lf 1130496975696117792) (lf 30239321546787) (lf 30239321546787)) (lf 14832738445) (lf 17249018097)) (node (node (lf 10403111059) (lf 1080992565509881962) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 1130534361507938372) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 135804653068487) (lf 3178821)) (node (node (lf 5972959257) (lf 125359359688800) (lf 5972959257) (lf 5972959257)) (node (lf 3691307031) (lf 8781397859094644441110) (lf 3691307031) (lf 3691307031)) (lf 1585320401457315872) (lf 981886982408585274)) (node (node (lf 4228112411) (lf 1130525561388253192) (lf 4228112411) (lf 4228112411)) (node (lf 15369674949) (lf 7969885243834116915238) (lf 15369674949) (lf 15369674949)) (lf 1957999) (lf 1008905283047260188))))) (node (node (node (node (node (lf 548869) (lf 1116992773615435804) (lf 548869) (lf 548869)) (node (lf 10805829787) (lf 1130488178260787212) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 8781650069469870669862) (lf 125907840311429) (lf 125907840311429)) (lf 61030076833871)) (node (node (lf 80999653353768227677749252) (lf 981883686356729900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952419553286) (lf 1130512368859136032) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6375989323) (lf 3195139)) (node (node (lf 10182728842672787832836) (lf 7896044233139708969014) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 24741897609229) (lf 1130534361642156102) (lf 24741897609229) (lf 24741897609229)) (lf 9076770979996205891734) (lf 3293511)) (node (node (lf 88520954929289) (lf 16644866260) (lf 88520954929289) (lf 88520954929289)) (node (lf 104465886920854) (lf 7453277321781414592534) (lf 104465886920854) (lf 104465886920854)) (lf 15101272225) (lf 123159530496096))) (node (node (node (lf 1597603) (lf 116560313516072) (lf 1597603) (lf 1597603)) (node (lf 88521357631641) (lf 1130534357749841932) (lf 88521357631641) (lf 88521357631641)) (node (lf 13356277897) (lf 1071964470836527172) (lf 13356277897) (lf 13356277897)) (lf 202317723713640)) (node (node (lf 647185) (lf 8634112148975479734316) (lf 647185) (lf 647185)) (node (lf 57727112241189) (lf 1130534359360454692) (lf 57727112241189) (lf 57727112241189)) (lf 1843407) (lf 3195149)) (node (node (lf 117110136348821) (lf 8634058111277509328950) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 7010438362724686807048) (lf 7449485359) (lf 7449485359)) (lf 16711885013) (lf 3211625)) (node (node (lf 50031738724379) (lf 1117019165787209814) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 972859989864153110) (lf 1564735) (lf 1564735)) (lf 129757741613220) (lf 1116978479695626264))) (node (node (node (lf 13221568645) (lf 8633913988392851816488) (lf 13221568645) (lf 13221568645)) (node (lf 15235080355) (lf 1130493676490096662) (lf 15235080355) (lf 15235080355)) (lf 58829979607107) (lf 137455464104146)) (node (node (lf 1695903) (lf 117661972725846) (lf 1695903) (lf 1695903)) (node (lf 92919941079177) (lf 1130514568553513002) (lf 92919941079177) (lf 92919941079177)) (lf 14698602707) (lf 3293463)) (node (node (lf 118207768879251) (lf 136353670447162) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 8191029985643268849676) (lf 16040583343) (lf 16040583343)) (lf 9224371956933029675162) (lf 3359103)) (node (node (lf 981871590655615122) (lf 8855491124144743727206) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228259873) (lf 7305703374689027883040) (lf 4228259873) (lf 4228259873)) (lf 9076870067985174806694) (lf 954863186761662488))) (node (node (node (lf 22541666230281) (lf 1026940573082927144) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413499013) (lf 1130500273828397082) (lf 99517413499013) (lf 99517413499013)) (lf 1053962173263995074) (lf 2105595)) (node (node (lf 1187977) (lf 136354073051226) (lf 1187977) (lf 1187977)) (node (lf 90068884532267569981440010) (lf 1130511271360757822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1761367) (lf 3244331)) (node (node (lf 2214797335) (lf 1080980472492589132) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026328744) (lf 7010483406417541988374) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6376087639) (lf 112162266734668)) (node (node (lf 720662262378037388) (lf 1130485978969063432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 7010528451209908797478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177963) (lf 1026940572009185304)))) (node (node (node (node (lf 286739) (lf 8486484144393913319452) (lf 286739) (lf 286739)) (node (lf 10671579287) (lf 91268860657676) (lf 10671579287) (lf 10671579287)) (node (lf 12027664488512300269574) (lf 7969849220534656024624) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507192090855)) (node (node (lf 112710479126669) (lf 8486322023603420708908) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617059377319) (lf 1130525562998865952) (lf 100617059377319) (lf 100617059377319)) (lf 7449862223) (lf 3260675)) (node (node (lf 117108257235091) (lf 8486340043499488362550) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390292621) (lf 138002266128458) (lf 97318390292621) (lf 97318390292621)) (lf 53332287348761) (lf 3260747)) (node (node (lf 119307280490633) (lf 136355147055210) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107989974220062870) (lf 7231979443291280621590) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15369789635) (lf 1008923973335646294))) (node (node (node (lf 1409359877) (lf 136351522816040) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821505688) (lf 1130491477332590612) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1777861) (lf 8781650087062056714310) (lf 1777861) (lf 1777861)) (lf 17248952559)) (node (node (lf 385055) (lf 1117024660526858284) (lf 385055) (lf 385055)) (node (lf 2751782921) (lf 1130511269750145062) (lf 2751782921) (lf 2751782921)) (lf 1679505) (lf 3162383)) (node (node (lf 7822230220957885309074) (lf 1053967669344944182) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4228243495) (lf 7305604282303086018568) (lf 4228243495) (lf 4228243495)) (lf 136904298930329) (lf 3244399)) (node (node (lf 85232590831888008332066826) (lf 1053967671760863322) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309039) (lf 7231844337501482516506) (lf 4228309039) (lf 4228309039)) (lf 57731273252903) (lf 1026913084218081304))) (node (node (node (lf 11074183301) (lf 1008922876038610984) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552483) (lf 1130507970141470742) (lf 95119098552483) (lf 95119098552483)) (lf 99740291233317385788735498) (lf 16577781975)) (node (node (lf 1140957193) (lf 126458065748070) (lf 1140957193) (lf 1140957193)) (node (lf 96768366002340) (lf 130853293113386) (lf 96768366002340) (lf 96768366002340)) (lf 14698569875) (lf 3178785)) (node (node (lf 100615985488019) (lf 8486484160886587736122) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 720652913172807692) (lf 62125695672361) (lf 62125695672361)) (lf 14832853205) (lf 3506559)) (node (node (lf 1286173) (lf 16845471756) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 8781442900588476366880) (lf 4765294659) (lf 4765294659)) (lf 61030076604459) (lf 8043618169236979400728))) (node (node (node (lf 9740061028098951421958) (lf 8486511172588747358248) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 6641602578041397330052) (lf 1130514567479771162) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13758980293) (lf 2105565)) (node (node (lf 1204243) (lf 126459139489894) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 122058542137406) (lf 129204227498147) (lf 129204227498147)) (lf 52232641372183) (lf 3178801)) (node (node (lf 5972893719) (lf 1008923978503028822) (lf 5972893719) (lf 5972893719)) (node (lf 1080961228892078224) (lf 7969714098252183502870) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1008928926708973726) (lf 126455917895782)) (node (node (lf 990879889489035404) (lf 1130494775062216712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295802051) (lf 7231979452087373643814) (lf 14295802051) (lf 14295802051)) (lf 16175177957) (lf 1117015863091527704)))) (node (node (node (node (lf 1204357) (lf 8634112140179386712092) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 1130500272888872972) (lf 14966579351) (lf 14966579351)) (node (lf 14430036163) (lf 8781650074967428808752) (lf 14430036163) (lf 14430036163)) (lf 131407411994831)) (node (node (lf 918820095555379332) (lf 981901278542774316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127005875364007) (lf 1130494776941264932) (lf 127005875364007) (lf 127005875364007)) (lf 1958095) (lf 3350935)) (node (node (lf 86321931657349) (lf 125358554136630) (lf 86321931657349) (lf 86321931657349)) (node (lf 1062946280693907620) (lf 130856782774366) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 119311441764505) (lf 3490139)) (node (node (lf 972865490711134356) (lf 8634058128869695373398) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1531963) (lf 855766399552307222) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 1053962168632688730))) (node (node (node (lf 2483134469) (lf 8264961092519480180776) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 1130500273425743892) (lf 1335331) (lf 1335331)) (lf 118760544960648) (lf 17248952497)) (node (node (lf 1187975) (lf 125356540854326) (lf 1187975) (lf 1187975)) (node (lf 2751766537) (lf 1130525563401519142) (lf 2751766537) (lf 2751766537)) (lf 1974497) (lf 3293455)) (node (node (lf 1237015) (lf 8855473083357955145782) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 720650714149552136) (lf 11879702695) (lf 11879702695)) (lf 52232909840411) (lf 3441009)) (node (node (lf 120407194837147) (lf 8855473103149164445786) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 747682207518474266) (lf 105015911309471) (lf 105015911309471)) (lf 135805726941351) (lf 1026915283241369624))) (node (node (node (lf 188423) (lf 136353670299688) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 1130522263792844822) (lf 125905692565667) (lf 125905692565667)) (lf 129206375243971) (lf 140754200477912)) (node (node (lf 3288473609) (lf 981902378591273046) (lf 3288473609) (lf 3288473609)) (node (lf 96768365985928) (lf 111062486171696) (lf 96768365985928) (lf 96768365985928)) (lf 121510599237781) (lf 3293473)) (node (node (lf 7895918115861830975622) (lf 1053967669613379642) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494582086001678942224) (lf 1071938082557460500) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832804045) (lf 1008889888475185176)) (node (node (lf 18143888187405) (lf 16845766704) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 8191210140623480274976) (lf 13624713411) (lf 13624713411)) (lf 131407411962059) (lf 1008922874964869144))) (node (node (node (lf 6198790635083801870468) (lf 1080989266169692200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113556504708) (lf 1130534358689366042) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 112713566560397) (lf 25636487262)) (node (node (lf 10134659219) (lf 1053968768722354278) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 1130522266879852612) (lf 837765199746654370) (lf 837765199746654370)) (lf 122610110881943) (lf 3350935)) (node (node (lf 48929945329673) (lf 1035947775290556506) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 7305658333195195957270) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 963870384875814966)) (node (node (lf 4228128799) (lf 1130512367248523272) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 855775195645329446) (lf 125908377182403) (lf 125908377182403)) (lf 15906676909) (lf 8264898035527627112476)))) (node (node (node (node (lf 1335431) (lf 8486276985408123666472) (lf 1335431) (lf 1335431)) (node (lf 2214830105) (lf 1130514566540247052) (lf 2214830105) (lf 2214830105)) (node (lf 15503909063) (lf 8781541996272953114686) (lf 15503909063) (lf 15503909063)) (lf 1080995317645164718)) (node (node (lf 139275) (lf 136353670332460) (lf 139275) (lf 139275)) (node (lf 8486322024707362447494) (lf 1130512369127571492) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14966972615) (lf 3227913)) (node (node (lf 117108257235077) (lf 8855401025763917086774) (lf 117108257235077) (lf 117108257235077)) (node (lf 1433647) (lf 5903624711100845686792) (lf 1433647) (lf 1433647)) (lf 14564384921) (lf 3490145)) (node (node (lf 1269787) (lf 8634085150467459645526) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 891795196571336726) (lf 105015911211163) (lf 105015911211163)) (lf 129757741859012) (lf 6198808653873847435288))) (node (node (node (lf 4630814725) (lf 1116992774420742184) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 1130525562193559572) (lf 11208532131) (lf 11208532131)) (lf 50032947060803) (lf 2023635)) (node (node (lf 1302663) (lf 136351925567546) (lf 1302663) (lf 1302663)) (node (lf 7046832169) (lf 104465013653546) (lf 7046832169) (lf 7046832169)) (lf 14430150867) (lf 3162391)) (node (node (lf 84023517546404981246148614) (lf 8043699252721969889338) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226795) (lf 8781541966586139164680) (lf 12819226795) (lf 12819226795)) (lf 122610379350171) (lf 3449251)) (node (node (lf 102815008776339) (lf 1080990369707851878) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015575691422) (lf 8191102054232423186464) (lf 105015575691422) (lf 105015575691422)) (lf 1108016365720846502) (lf 125356406407192))) (node (node (node (lf 1237127) (lf 8634040089182418419752) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 1130491477735243802) (lf 125905692598437) (lf 125905692598437)) (lf 129207314768067) (lf 17181909208)) (node (node (lf 11879456909) (lf 1053959972629332054) (lf 11879456909) (lf 11879456909)) (node (lf 58827831877675) (lf 1130525564072607792) (lf 58827831877675) (lf 58827831877675)) (lf 990910679573217428) (lf 3260711)) (node (node (lf 1253401) (lf 8855491099955487916090) (lf 1253401) (lf 1253401)) (node (lf 97318390276241) (lf 8781343815899115896854) (lf 97318390276241) (lf 97318390276241)) (lf 1826911) (lf 1008898684568207400)) (node (node (lf 121506572230805) (lf 16846143582) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161600707) (lf 972865487422292000) (lf 14161600707) (lf 14161600707)) (lf 9224444023324234498218) (lf 8043744270026546003992))) (node (node (node (lf 614411) (lf 8855491090059883266088) (lf 614411) (lf 614411)) (node (lf 56628540153895) (lf 1130500274231050272) (lf 56628540153895) (lf 56628540153895)) (lf 121509793800333) (lf 17249018081)) (node (node (lf 14161207443) (lf 136355146793066) (lf 14161207443) (lf 14161207443)) (node (lf 1053944579064422562) (lf 1130514570432561222) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 122609976533143) (lf 3162439)) (node (node (lf 5972893705) (lf 1035951073825439840) (lf 5972893705) (lf 5972893705)) (node (lf 34638307581975) (lf 7010528442413815775254) (lf 34638307581975) (lf 34638307581975)) (lf 193520556818464) (lf 1035930177937129530)) (node (node (lf 6375596059) (lf 137997836943368) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 8191246172719034187814) (lf 14295801989) (lf 14295801989)) (lf 62129856929895) (lf 136351522717724))))) (node (node (node (node (node (lf 548871) (lf 7527109337371195686940) (lf 548871) (lf 548871)) (node (lf 10805829783) (lf 87970325725196) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182341) (lf 792726999885283370) (lf 125908377182341) (lf 125908377182341)) (lf 7449960527)) (node (node (lf 81000833945388945089052676) (lf 125356406571052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 1130514567882424352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7449731147) (lf 3219847)) (node (node (lf 1243006692703223812) (lf 8043618185729653817398) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 26941055082509) (lf 1130522267282505802) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061472918) (lf 3342663)) (node (node (lf 119307817394327) (lf 1053968770869837926) (lf 119307817394327) (lf 119307817394327)) (node (lf 135252682399910) (lf 8191147084731138834454) (lf 135252682399910) (lf 135252682399910)) (lf 9445746397716005191840) (lf 126458065379430))) (node (node (node (lf 873787397950718084) (lf 1008905283852566568) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521223381137) (lf 1130485979774369812) (lf 88521223381137) (lf 88521223381137)) (node (lf 1777863) (lf 972886378143219782) (lf 1777863) (lf 1777863)) (lf 1657386792662138928)) (node (node (lf 253963) (lf 8855473077860397006892) (lf 253963) (lf 253963)) (node (lf 3288670247) (lf 1130496976098770982) (lf 3288670247) (lf 3288670247)) (lf 1974479) (lf 3244301)) (node (node (lf 117110136283269) (lf 1117012566569861174) (lf 117110136283269) (lf 117110136283269)) (node (lf 3154468903) (lf 7969669054559328321544) (lf 3154468903) (lf 3154468903)) (lf 14564368537) (lf 3391851)) (node (node (lf 50031738740763) (lf 1026943874973302874) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 8781623039076013375510) (lf 4228341815) (lf 4228341815)) (lf 1892455) (lf 6346436649659320827928))) (node (node (node (lf 10000375941) (lf 954875282463490088) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 1130494776001740822) (lf 15235113123) (lf 15235113123)) (lf 99739700883462732043010058) (lf 16712130791)) (node (node (lf 1695919) (lf 119860995981402) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 1130522265135022122) (lf 97318121824393) (lf 97318121824393)) (lf 14430134467) (lf 3195163)) (node (node (lf 100615985504407) (lf 8043744288718243676218) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 8781325796003048243212) (lf 1450033) (lf 1450033)) (lf 9224371956933029609626) (lf 3383707)) (node (node (lf 981886983952629915) (lf 1117021365884239974) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 401441) (lf 7969786161343779700768) (lf 401441) (lf 401441)) (lf 62129454243881) (lf 1026920780799590424))) (node (node (node (lf 79790579942186610048679940) (lf 8486484150990983086120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229502117) (lf 1130507970409906202) (lf 125906229502117) (lf 125906229502117)) (lf 1053962173398212802) (lf 2056429)) (node (node (lf 11879587985) (lf 125359359426656) (lf 11879587985) (lf 11879587985)) (node (lf 102816082665643) (lf 1130512370872401982) (lf 102816082665643) (lf 102816082665643)) (lf 52232775721031) (lf 3260715)) (node (node (lf 48930482233367) (lf 136353670594636) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855234388183685070992) (lf 7231844335302459260950) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6376087631) (lf 117659824873558)) (node (node (lf 990879889489084564) (lf 1130488177992351752) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1459208065340948484) (lf 765703203097755686) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 15906726117) (lf 8634058094784834912280)))) (node (node (node (node (lf 548883) (lf 1026943870812553244) (lf 548883) (lf 548883)) (node (lf 12819095707) (lf 1130494775330652172) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 8191210149419573297200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192090799)) (node (node (lf 112710479093893) (lf 8855256905078282829868) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005338443943) (lf 137999447556128) (lf 127005338443943) (lf 127005338443943)) (lf 1695947) (lf 3285391)) (node (node (lf 99516339626131) (lf 8633913996089433210934) (lf 99516339626131) (lf 99516339626131)) (node (lf 95119232770189) (lf 1130534361910591562) (lf 95119232770189) (lf 95119232770189)) (lf 123709622509781) (lf 3490135)) (node (node (lf 119307817394313) (lf 136355549708400) (lf 119307817394313) (lf 119307817394313)) (node (lf 450601) (lf 7305766419586253045782) (lf 450601) (lf 450601)) (lf 15369789603) (lf 1035945568885194763))) (node (node (node (lf 2483101701) (lf 6863008542915004121128) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505680) (lf 1130493676355878932) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613961) (lf 8781650089261079969866) (lf 1613961) (lf 1613961)) (lf 141303419363505)) (node (node (lf 647199) (lf 837769598329110582) (lf 647199) (lf 647199)) (node (lf 57727112241161) (lf 1130512369261789222) (lf 57727112241161) (lf 57727112241161)) (lf 16175079629) (lf 3211535)) (node (node (lf 7822230218758660702340) (lf 1080989267109216310) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 7010483398720960593928) (lf 7449468967) (lf 7449468967)) (lf 16711884953) (lf 3285391)) (node (node (lf 85232590957989897477251082) (lf 1080989269525135450) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516151) (lf 7305631313796454940698) (lf 516151) (lf 516151)) (lf 61029808136231) (lf 8633832914803465977880))) (node (node (node (lf 13221666949) (lf 125358554021928) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063587) (lf 1130511268676403222) (lf 99517145063587) (lf 99517145063587)) (lf 113813212455107) (lf 16577781943)) (node (node (lf 2214731789) (lf 128657089003626) (lf 2214731789) (lf 2214731789)) (node (lf 792726454291169416) (lf 1130534359763107882) (lf 792726454291169416) (lf 792726454291169416)) (lf 8043744303020015894674) (lf 3211553)) (node (node (lf 118208171532435) (lf 8634058113476532584506) (lf 118208171532435) (lf 118208171532435)) (node (lf 3288702993) (lf 5903633724897170210836) (lf 3288702993) (lf 3288702993)) (lf 14832853197) (lf 3539327)) (node (node (lf 18143888236565) (lf 16845553686) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 7231979448788838760480) (lf 5033730115) (lf 5033730115)) (lf 199018987479114) (lf 954875281389748248))) (node (node (node (lf 10268844169) (lf 8634085125178692206632) (lf 10268844169) (lf 10268844169)) (node (lf 8412526040113757855906) (lf 1130522264061280282) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832738507) (lf 1941725)) (node (node (lf 1543675923) (lf 128658162745450) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 1130525565012131902) (lf 129205167038635) (lf 129205167038635)) (lf 1540282755513507862) (lf 3473723)) (node (node (lf 18143619751945) (lf 136353804877910) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482916) (lf 8191075027137100775446) (lf 1482916) (lf 1482916)) (lf 1008928926708908190) (lf 128654941151338)) (node (node (lf 1302559) (lf 1130496974085505032) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 7305766428382346068006) (lf 15369543875) (lf 15369543875)) (lf 16175177933) (lf 136354743910424)))) (node (node (node (node (lf 1335429) (lf 7895981175048344272936) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 104463000387596) (lf 14966841503) (lf 14966841503)) (node (lf 15503777987) (lf 7969885257028256448574) (lf 15503777987) (lf 15503777987)) (lf 1080995317913796814)) (node (node (lf 918828891648401540) (lf 1008922876307046444) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6715398561535624495238) (lf 1130496975964553252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13893198023) (lf 3482023)) (node (node (lf 99516339658901) (lf 136353670414390) (lf 99516339658901) (lf 99516339658901)) (node (lf 1062946280693907596) (lf 1130534363252768862) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101272279) (lf 3318163)) (node (node (lf 972861642219094152) (lf 1117012568717344854) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576050203) (lf 8781505945485701529622) (lf 34638576050203) (lf 34638576050203)) (lf 15772442819) (lf 136354475335776))) (node (node (node (lf 4630618117) (lf 1026920781873332264) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 1130507970007253012) (lf 2617548835) (lf 2617548835)) (lf 1663051) (lf 1153054011731837104)) (node (node (lf 1302673) (lf 1053942380443287606) (lf 1302673) (lf 1302673)) (node (lf 7046766629) (lf 137999850209318) (lf 7046766629) (lf 7046766629)) (lf 1843345) (lf 3326223)) (node (node (lf 47832447000599) (lf 1117019163639726134) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 7305658325498614562824) (lf 12819243183) (lf 12819243183)) (lf 190221820584010) (lf 3457393)) (node (node (lf 102814874558611) (lf 8855491117547673960538) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 765696606027989018) (lf 105015844192430) (lf 105015844192430)) (lf 131407143297191) (lf 1116987275788779544))) (node (node (node (lf 319495) (lf 8265105207707556298792) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 1130525562327777302) (lf 125906229436579) (lf 125906229436579)) (lf 120410416439491) (lf 17181909238)) (node (node (lf 3288604689) (lf 1008923976355545174) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 1130514568956166192) (lf 1400875) (lf 1400875)) (lf 119311307415701) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 136354744188986) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 97318524526761) (lf 5903651740395191353366) (lf 97318524526761) (lf 97318524526761)) (lf 14832803997) (lf 136349643497496)) (node (node (lf 88521223397525) (lf 16845881406) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 855771897110446112) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 125358553890840))) (node (node (node (lf 106507) (lf 136354744041512) (lf 106507) (lf 106507)) (node (lf 8412526040113757855876) (lf 1130493677161185312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 130305886871693) (lf 25636487230)) (node (node (lf 10403094675) (lf 1080990366486626406) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 1130525565414785092) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 135804250415255) (lf 3522881)) (node (node (lf 2214797321) (lf 1080983771564343386) (lf 2214797321) (lf 2214797321)) (node (lf 4228309031) (lf 7969741119849947774998) (lf 4228309031) (lf 4228309031)) (lf 53332690018337) (lf 1008906381149601846)) (node (node (lf 6375612447) (lf 1130514566271811592) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 8781505954281794551846) (lf 14295867589) (lf 14295867589)) (lf 15906480301) (lf 1026913084486516764)))) (node (node (node (node (lf 1597575) (lf 8633850937998068514856) (lf 1597575) (lf 1597575)) (node (lf 6509830173) (lf 122055186694156) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044291) (lf 8191327250706466537534) (lf 127008023044291) (lf 127008023044291)) (lf 1076488969238724782)) (node (node (lf 139271) (lf 1026940573351362604) (lf 139271) (lf 139271)) (node (lf 8486322024707295297670) (lf 1130514568150859812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040714439) (lf 3260681)) (node (node (lf 117110136316053) (lf 1117010367546572854) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 7010429355525432049672) (lf 3288719403) (lf 3288719403)) (lf 136903762043033) (lf 3514795)) (node (node (lf 50029859676187) (lf 1117015867252277334) (lf 50029859676187) (lf 50029859676187)) (node (lf 137451705688234) (lf 8781541974282720559126) (lf 137451705688234) (lf 137451705688234)) (lf 129757741858980) (lf 810733705034432536))) (node (node (node (lf 9463472261) (lf 8043618178033072422952) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 1130534358286712852) (lf 11476967587) (lf 11476967587)) (lf 58829040083011) (lf 2056419)) (node (node (lf 1433735) (lf 116561924227148) (lf 1433735) (lf 1433735)) (node (lf 57727649128457) (lf 1130507971483648042) (lf 57727649128457) (lf 57727649128457)) (lf 14698586323) (lf 3211543)) (node (node (lf 84023517546408279848181766) (lf 8486421110491804434490) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040452267) (lf 5903633720499123699724) (lf 16040452267) (lf 16040452267)) (lf 122610245066907) (lf 3187075)) (node (node (lf 120409073901723) (lf 136354878750822) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 6494019613846566944800) (lf 860289795624386718) (lf 860289795624386718)) (lf 1071983720075411622) (lf 1053941279052611608))) (node (node (node (lf 1368199) (lf 8855401018067335692328) (lf 1368199) (lf 1368199)) (node (lf 99517145063557) (lf 1130493676758532122) (lf 99517145063557) (lf 99517145063557)) (lf 981897982156300482) (lf 2056427)) (node (node (lf 1187981) (lf 136353804615766) (lf 1187981) (lf 1187981)) (node (lf 90067113590792198824411146) (lf 138000521297968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 972894631594852500) (lf 3309863)) (node (node (lf 13745439023113) (lf 1117021362931449914) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 6125039690877872898070) (lf 132503030833321) (lf 132503030833321)) (lf 53332690034775) (lf 1035920280117379083)) (node (node (lf 88521223348365) (lf 16846274670) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 999887085186564128) (lf 15235342531) (lf 15235342531)) (lf 9224444023324234301610) (lf 8265105198911463276568))) (node (node (node (lf 1155085) (lf 1117021361723490344) (lf 1155085) (lf 1155085)) (node (lf 88858040197222780681601030) (lf 104464342564896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854107422429315212) (lf 141303889133792)) (node (node (lf 14161240211) (lf 136355549446256) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 1130522267014070342) (lf 1417261) (lf 1417261)) (lf 9076798002144061571270) (lf 3211591)) (node (node (lf 88520954929301) (lf 1080987070099226720) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 7010555464011580047382) (lf 105015642742935) (lf 105015642742935)) (lf 15101321433) (lf 1053944574500093959)) (node (node (lf 4228112407) (lf 1130534357481406472) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 891803992664358950) (lf 15369543813) (lf 15369543813)) (lf 7584211051) (lf 8043600157037493141532))))))
set_option maxRecDepth 524288 in
private def p30699 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18da695c6c11a531cec3584d239a2608f4024805f05420a646918d209a4f0f1c52e4d25878e290a632c6b318ca04e2691c2a10c7e18e42dd8d2305760af44fe4d238cce18fc03a84170856109401381950b3a042c1394d219a0a18fc31c8a7d14ca2aec5258add065601540798165091a04e4360868b0d6202cc06989f1085216ea68fc4ed1329347615d89e69a3307e40fe8a569a2f00142074d158b9a294a682c07900f6298a003c3410cc6001c1dd4cf594ca07e4525487994c607e4524481d83be32f2003c0070cce0d04689831500be277c334863f0c7202dc0f782170426083c104881d00f60cac67a887905420a6468a803f00ea024c0f38109004e105c2dd4cf59532291452f8a771542035c2468a2f02ca33a2517c1cd039e024c0238a2e90f3277c1a08d13103a0cac03d8209041e084c10b81ef016e199c18a86610cbe18fc43c8a7d14ca292c56e848d198227c401f809708e611e456b85a30b9a14d44d64ce980aa33a2660c055005e034c0b180670166328e660869890f3277c1a08d13103a08e4104820f0426085c0f780c50cce0c541808ca30cc60edc1ba88789947198432f809f01ae228c66c8a8690f30cac03d86610cbe0f1c52e8a43151a03cc02a848d114602cc54386b118da1a2c54286c109da050240ec209041e084c10b81ef0cc62aec5318a49159229ec192807901e6015424680d701661ac434586c11a0a0eda003c6670682344c18a89df0cc2197c00b8021004a339c40e8d03016e03140f782170412025c049846708d20734003821310f1001e0108ce700f60cac65180070562299456e8ad701e6123429a85cd089633d40d648a3865601ec330865f090e173445182e10dc61a1c35780b301ae297429a8a8c800f2a6452f8a7715422a7c07980d7000d345615882b513e1328e33383411a260c543318ca3077e0dfc52582b11489328e0108ce7004a198432f80c5042e084c2338ca2903b198c40e8289076d328e5258a451482294c52b83010b9a14d445148799a2a292240ec0170cce0d04689831513be198c1dc837f0526207443c8d171492346c04b84691946346268dc663016e0eea68cc0250cc2197c233802119ce0d046898a6303f2005c02f80930192073410b82091a2921e600b865f10f2180443e80df19dd345e33182dd0c06210a40ec65f103e180c40e4d1594f62aec5318ac9158a035c192807901e6001e2468535000d344e331865f04860bf201ec23900f611e42398afb161e00f41e780129a23169c2094d0f8cc6343610783ba9a170cf41dd4d098642015c33180b30d621a2c1db86db06ea09fa683c375076d34161ba81650271340e3318cf09a0307646764cd38cc6334a20dc41b0b7533fe02d807499fb1d043634cfb8cce198c32f831706360cf43654cad8cc61c3605b8cac8d9708fc17e468f8e7e1bf2003c1ad0d8e1b2c343868f0d5e1c340598007088d33e61048cf78cc60cdc1dd4cf58d961cbc3864cf38cc60eea678c341077533be255809699db198c33081c6903718e402e805f0716206a675c6830d32019a674c0f301661ab435786b10d061a1c34586cd0d8e1b0411181ad0abe04ea673c20f1951339634e806c99c71b0c39786dc99c304e403386bd0e7e1a6266fc7410d75337621484fe99b7329c1db4cd988e6118a66bc6930dbd33560e5802308ce334e06383ba99a30eec667c341071533363a487278e861c9a665c6df01661a4c35a4cc58cc619846624cc98cc6197c13bc33d05f109be137801704ed331e11d827e998b03ec0e54cc381661bb4660c73f0d5932fe0e681cf03a228fc5128cbd808e024a65dc6610cbe12242428cb9960a31b4587481b8cc602f405f83be8f4f1984320863910321e9c2b28561102e206c28c8502996f198c65ac0b701720efa659c05f068232c611e8296995f199431c86568e6f017c1a0823d05311a5e34b8736995b02e41dd4cab8cd219041fd84da9953198c33081ca994f18e41c543b98cc60ede1dc80c3076d3296331865f068a187c651c0c507753286328814b0711327e1fb8c9d8aaa136a64dc5130cb1091612286449933149432a4c9780e60b4a64ac14b0715322610b8c890775324e28d865a9923192c32d4c8f8482009a646c04904e1322e08b83709913031c2b84c87844e04640f34c85897a14542ab811909b9320e08f8370990301341384c7f8c8e195a1d0c663074131f601080230b3531ee19d82f698f3167463bc66f09b531d611f83a298e70e841d1823f18e30cf417b4c6f80b6038c16480748a0f0f6c2834c6d892e0f6c2334c6b81ea04a2634c67d0cb9319e1aa86d70e7e1bb21d1c6630745319639786c298c7082c2b74c618182009a120c2410c89317e324856a98bb038410381850455316e25080c898b303e42674c578c76190c2814c558c8e196a629c5331886311a119c0f5025508b611980b704593146294865c989f030c1174c4d81ce0da2625c10b04a6009a624c3390c39141e24b845e8a03141c31e8500988f27dc29a89fa988b09842d24c3f884614022b6c3d5187d15ae2b680c50ad5310e10585831883124c2b74c3f88da123c22f4c3d84d6095c0134c3b8ab219c23a3c24305e912de25284b701911d163a387449873190c31e85c10b760d0c14b4c378982130c0134c3584860cec14f4c338abe14da184c3510611) (ReplayFast.packedGroup 6 0x37c248809319ba0734585848d03fa02cc0d580d701e22a1c40e8a3a95f32ac44fb8af501aa319a4dec1f103a202cc04388a78d5a1cfc35148a5807e024a349c6630cbe17fc4ac42cb8cd200fc02081ea813f001c4d286390c7e17144ef809d064a0a841658cfb1992027c5088aa715860344245868313de19a433386650c8210bc21986371596136c63246838056345c03582810d32004434186fd081d027e1098cc5059633ec6648d05000e18e431f85c513be027419282a10cc2197c04f89bd0d26123c23184ab15f20c0c45285ff114d2be64d28a0f1436278457a848b1a2d26f61508af8813f0a8433080d701aa034450489e11886027a165c0070c7218fc2e28213198a027415089df137a0b2c6828d5b0d26314e2478cd88d270c94330865f1a6a1a4c06b80d513d2279c4fb8c530b9a26ca69ac48709162bf2349c9a50cc6198432f8693155e29ac57e8af50b9a1b6c4ac89b30d16069c6ab46939aba2bd436f8d170d2627dc3828d349abb198c330865f14c22ac42e683d112b226cc20781a70d2b1c1c05986950d6d345e36b86df0d061a4c34c87051a2d356e00382cb134a277c04e832505422a9c56189ef0916035406f8d5b018e336456283d1081e1bf438286830d261a6436f806b00060a026adc213198a298c682805d0cc60efc064837509260a1456486db03fa35663458d578d6202ca165c6630cbe0cf417c830f0595355605986ad0d621a0c34586990e02345e68b806a937b001c31c863f0b8a277c04e82a115f226f26a8c0b3081e1ac46a6c73b0e0133ce1098cf29a370c3c17c49bd813a001c4ef86670cca198c32f842f0c6e26f43118d55159526f6333863f0b3a26f257cc6390c7e171419286690cce1994320842f086618dc26d8af918cb188c4c44af9934a2c0c57c8ab709160f3457a840f0dbe1c5c38249a580ae016455748a3846a0bf204fc09f064a228c55a8af50dae2c4c34186230e461722451c09f064a1994320863911462bd455784330cae2acc27f84e713492bd611d82809147029404f86d70dbe1a0c34987230e0a228c58186230b91228e2078411079a139c217843315e90276150800713be2aa463288a3013a032c6a58d571576346c1694d3587a2103a68dc03f0476084c6628a65065e34d436c86df0d0e1a4c68d870515ba124c69780570cc2336456b857319ba139456985af07a2104a69ac32f00ae34d268dcd2f0dc61c2468d8cd915ae173429a82e108960bfc234809699b3198432f8cd89a97001c66dc66319b533d61e884ed0825228e4ef8d2f000e2aa419780570542228c0f78213041e292c53280791a95228e63280071552277c6a88d571576228c67a8d4c914708ec19780570542228c69ac2810b562b7a66ec66119b9228e6628a651a5e0cbc02b86610db61a2c35880b31a6a07f44514d578cc6197c6aac33d05f20c3c1664d538b5e103a6a8c6630cbe01e403d8a65157632a419e8d4f80420bf26a6ca4b1a5e0cbc02b82a11a9702cc358868b0db60dec02b86630cbe09fc66382351576352619e82fc99eb34d467a8d479a0229f2632c66318ca0eda69ac1f103e629946628a4a99bb13f42b94c65800e2aa467d8cc9157608ec50a89df1a5e0cbc02b82a106ea09fc36d868b0d62319403b81ef041202cc0678a7c98cb2aa467d8cc9157608ec19782a100ae0dd413f86db0d161ac450a80771a5e18e463280b3019e29f466e838a9a5f198432f84870916349656b8c6d15a5337650a80770cc2310c56e848d016603344f8818501d219846218cc500ba19a4320863918ba08c40f5858501ea33740aa4d1b891a123c2488ad715a6329e2e683d10a6a1132632c661194e331453281fd03e2228e56e887d988629f2003c6630682351c4ef887d1a6a001c1a086631a7633ec1a08663076e0eec1ba837f042e083c4518d1b1429228e195807b0542319418180d11a623494246805501661ab435886830d161bb436083551146188c6974d4198da2c0243ec00719f633244ef8a111a8221f26a3c1ef077534d60038cfb19920d044ef86631a6a284469d887c9a8b1b0409c4d3d81da03cc6738a6290fb2aec0688077064a0d043318a7b076e0eec1bf81ef042e083c5248ac910fa298a69ac9df000e33ec1a0805f0cc601ec1958d3d1a820edc1dd837506fe02dc0f78217041e3194698848d01a20c0c6928055065601ec05986b10d161b0469a8139114603cc5384d3582ba05840b28a2d1a6e34d2451c0550cc2197c09c813f001a03cc27688a31a8729ac6368a6c98cb28245018a21140a035c02a8165091a03cc6324d418682198c69d4d3f80ce000409c4d3d93be001c1a08663142a346c69dc209077534de02080749a43123c0644d1b865601ec1a0866314fa0edc1dd80cf06fe07bc10b820f14962b74532887d82ca12340e88ce8800f001c1a08d1313be198c68d8d0303de085c109820f04120edc1ba887d058a348452183c714953486690848d1a0a015469b8a7d14ca2aec4f8816501e60cac0698c649a7334ac0594d379a0a0c941e38d3580aa29744f480f301aa05a4632cc650165348e39d86c09a4334c456e487d9a46344c11e805f053221f46904d33878e2a12698c3c7151921f633286670cc2197c31f86390c6e16ec63683c714f62a3c54386230b9a21f2697ca5902ca2a3a696c6670cca)) (q (ReplayFast.packedGroup 6 0x59436a87170dbe331c53082c713ce034c0178cc100ce120434c80c90e7e085c35e8a710ad204fa36accf914ba29040b280551ace037431c86630d8a1b546a5813f008e024c0e68dbd0446034c1db89e7058e0e2a6dec5630cf136ae17f8dcb1992298c16c8d051b661aec3318a5f1b5636cc33183bb1482198431c865f03de085c1048a7114ba05946e78dbd1249373e02a85650ace04fc361872f0d661b740598cc701a6298416289e69b971aec1d58a67198a293402a82ff1b722afc16c8dcb1556331c36f87170d8a198432f8639071a24946e78ca903de08441028aef150215940b2813e9b9f0eac35d8a67198a293402a82ff1b722afc16c8dcb1556331c36f87170d8a371c37986f90e9e03b407b8a3702c204e410086789b970bfc6dc8abf198a18e41c48dcb15a20c0c50c83c71b7e2a026e5c65f05860dbc45b46bb8756372c35d83751b9e33141bd8a4c9b932ba42438af29b73197c3318dc88d7733141ba8dcf149a015417f865f0cc62aac6e98a9b058a08f416189f305f62b446db8169157e0354181806714321a6c6da8741146e1aec0778db89ba7092c1b78dd18c72199432f865711f9373e3318db31b9b083c1df4dcb8756299c1ba83b89b930bec17c8021018632a26e3c3ab0735371607b81ca9b8700c40354dc1878229926dfc2051a0136f61c58ca50586001a6ddc30506062a6c1648ad0998b08346624db98cc2198c6da8a37020a07340e381c9016e00540494db58cc2198c6da4db78cc2198c015802d143228dc6dac0f703b60722687cd0f1b670d1419b809c9b5f0d141dd4d2d87620e6a40ec0db103928060b1815f145a3404500482188f2025a40fc6bb0e821a6a40bc3470cbe367440b89df1b5e207c2ff8d2d104136c653185cd14d936be1a38817000e0a9c15e8ab69a6303840c28074902f198c1a288170775311e62389e6903319846214817868a367433086390cbe19040628213042e082430f8cdb0b6e14246988daf1032159440b4daf857a0f1c5474d9d8cc60edc6ce8347013a0d146d6c6390cc60e2c6d5c213077536a631f86390cbe369e2e0861e9b4b12540644da3863e0c845534da1800601aa6cfc4a10add36761a3809d194b198c1db82911949362e02a8d9f063e330c6c58d9d13f5367e02a89ef1b3b058c0364d8b891212144fa8d8b15f9366e0208d929aef12242428d769b330acc54a48a581b22292673c0f719cd365e05b8cbc9b2b36546cb8a01039e28126cbc1d503a228a26caca2d14ba074c5044d9380b6039403a4d91950e07cc5294d679ace29040f88a429b1f07bc53d81f103e6298c6628a489a9704e407980ef14510c1e1838d4b1421363606c80749b17198432f8c6d1ada2944015816300cd3626330865f158a31b45614d09847634226c3c33d0cc6197c17e82351a113616330865f08c635b4234802b010d360e02b8cc7050a16bc5614d81949228cc4f78d7f82be04e26bec0d501a22782183c30706062a5a6bdc73b0d391a2e02b82a90d1535e6330865f090e122c6bbcab118da2aba6bac055016634ac0a04d738cc213942768573156935c62c282309adf03141df493386f624ca6b6c6610cbe31b42318473143527162d489c49ad7035c06a89e89ad3199c332865f0c7e18e431b85bd06a227142d58a231a0229ca6b3c1f303f229726b2c4e91329352e1808a0a9273197c49c86011265027604e8d4a8d1700b403346878cc618e4104838b077d027633182131a16027204fcab10b5e2bf204ec09f000e1a2c04e8687156133663a086a49987330c1aa4687800e277c32f866118da357a04ec9df000e027c3458687013a0a8466c89df1ac716bc2d58b029ac30dd46634d5b8cc2197c5308a6d0b5e31b4535468b8426331404f800713be1a2c53085ab14e51a2e4ef86870b9a084c04f80071ab61a2c55a8c671abf2abc2d48ab69ab7277c109809f0b5e356c4ec8c6713b9356e04f89df0d0e1734345c6670cca198432f85350c0218dc4db468784263314682809f13be027419282a1000e198c330865f154e298c02b85af158631b46338d5b158a2b2424381fd0a6a02cc35786b10d0e1a2c38486db1abe341c13f4d5f8cbe19842d78ac318da2b1424380110c061132694c0df0e5b0124049409f842633144ef809d064a0a8400386610cbe027c6368c670e5a34a45538ac914c62b142468d5d80fa356c02b821318ce2b2433181fd01661ac434583b70db60dd41424d5b81aa10a44f74cb785fe01f402b86af0d621a1c34586c70e121b6c142828106ea00340088cb7035a111c0e68469010602645084d298cc6197c19e82f905fa0934166472d8426027c6338cc513be027419282a1000e1cb466c85cd1ab629846948ab49ab701ec02b823b15ea1b6617086d90e821b8a694c9df000e0a8404e809f19b21734330865f0c7e18e429a8cdd8b7a26ca66cc07b0426319c32f866118da33145368ab1161607f411d848d1a120354632c42913ed1cb61a8872c8f3734a436d472d98ce331419282a118ca121c2e6860b0e5a1a2c36d879b156a015c57a479b8542199c33286370cc2197c3cd89b715ea14d45304c6586060c0417f807b18ce197c3308c6d064a28745588a9f1616015c57a8049091a1b6436d86870d161b1c358872d0c160b746324c67893a3372632c65f0cc231b46628a6d064a) (ReplayFast.packedGroup 6 0x21c042846905fe118c6dc8a53149217343b08a5a83ab33143798a030056084452b869b041e293419682051486034c0f780530186376c05986af0e821a14356873f0d321a8c0ce8103016e19843318067054209ec0ea81c9039a021417f836283ab33141028a43018a198432f802301da03dc2338013144e294c21f81d5010d1bce662821114ae1a6c1078a4d065a081452180d303de014c0618ddb01661ab439f86991b6a289c016816f00ce0a841518a450de61cb26edc07b00ee29241868a028d37198432f84850912294c6368a508153081410780c300a6198432f866306fa36dc54080d302c6019c34c869b0e7e1d0435686bd0d4a36140548321064e2b4455f8db9061a0bf417f8a19004202140e681c89b0b083c1028a8102c6034c1088aef03de014c330865f1b0a28dc077813b09da2b9c6368ae900fa12140594d85841e081454080d304222bbc0f780c500a619843318db501ee28640e48077039a02cc24284891b0a2ba26eccad106fa292a379ccc50de629126ebc327047601ec32f86b30dba02cc14385a70c0a187c65d8b169bab198c19b8dcc9a4703cc0fc807b072e0df40d58d371a461b22365c65f0cc62a643658aba8e0f1c1c53a4dcb847e372a6e9c70108191c1e1cb8ace8d6f1adc20886f58dea1c1a186c65f0cc60c3417c48a7914e02ca40fc81f020936fe06980cd14f236fc5074dd195760e5c5684dcf87de30f26e5c65f0cc60c2c17d42c182be0b0241cc1671071371e0268dc1847a09b26cdc63f0c72197c6e04d69872e06aa6a5c053019a02140348d7b0d4d34de07981389a5b0e5c16f4d278abe14e2308c05f0e21106e308863f0c72106a68ec6690cc2198c19a8363016e03740e38ca901ee07b2679c17502d6289a668c33506c532c6333865f0cc6280618d831910570ccc17e46b58cbe198c37446ab8d6a1aac05984850912361454342d98cc2198c0e38669195203dc0f6807f198a280451382c182de290a081c103198a0ee431c866307120e2c1078cf082070b641608a651a3a20ac0818a2905b20a846cd482b858229940818a2905b220ac0c58d1c90570b046938a648583040c51483b905b20a8431c82c100b601040718075031a0604415838885830b044f34ca38e02103a544c639070d20ae53786690c72199432f86630c8233e419b8a5d0776084c10b8a4114e2140c2c3882a85830b0453949f98e2e1aaa4ceca5f12770374188836285830b0416c472d81ba0c44396491b99f22992081c10306e23742374c24306760bf2348c6e900261c5c34848bb8ce6296a444c335052d061e31c86410a12061c27f486f816621766518068908b005401f81ed0391059e0b38a4302f227920b3c16b02ce27a241cca551512058c4fc482b89d215dc4ce47c9816e02f469b47af87a210321dccd0f07711d86318861a8e230cd465846f38cd2030c05b820506c60c440f646d98e92147e3a1871087730b6433183b70cc218e4332865f071e0e4c49d89250f92196428f852d123615ac2b28aee85b3198432f866305b20ee436c8205039603dc41546d98cbe0b64331884507560ee45338cf904120edc1dd8a6506ea0c7419e8341068a298c53089df0db20c0c6b4451994ce331452643b98cbe198c16c88450756197c16c86f307722974673882a87731bcc32f82d90ec21ebc28c883907721d243a1871110ba040c415c37110552176330865f05b221a4437814b10ba159429c47618a321bcc32f82d90ec205740b8817710de331451489e7008232b403a486f9482339c513470f8e1e1c7c3a645198cbe0b6428c81650f5d14663798663076e04d431c8cd10cc2197c16c88690cd2199410782170a3229c241cc65f107221fa28cc5610aca21bc42e85190b0d20e632f86390cca196428f852d10ba36f443746f39502299c662865f0cc60b6442286390de634b41c488388de7197c526866110d218e433286f30df21d3c0b287af0cf2159443f885d0a3e196216cc2d9112622ec6798d4b111236ae6d58a809b67119c5744dab878e2b42444cd4b198a293402a8ad10cc2197c33182050396071c6808021004603dc0e68a19146e01dc0688033010a1a943a086af11120bf4063831d067e119c5798ae9090e02cc621820115dd2226333865f062e0dc44444d9d85fa2afa6a5ccc51a95257e32f866312bd352e31c8d138712343e32f8663075636aa36cc05714c6341411d86d9198d33ce4498a6511760f045334ca580ae197c3318cc704fe228c53148bb9126343c6ce8a6491270b6433188931b66343416c88930cc60edc16c88931b6618e433183bb04260e2c3318db30776085c5388213148207bc67c8a5d05860b1c6528d1314be279c4ef8a631a0a12341958cc09127224c1d589d6912718e432f866311260d7c1ab8cf31a9633141c4890f075e29341bd88bb155537062de85c1093e186a679c6630cbe25741db83bb018a083c109861b13be33cc300829112b133ce52086390cbe198c530838b06f6243a16cc2d919e536ae1d7890e9a97299c31c865f0cc60ebc487838711770b0c1b788ba99e718e4332865f0cc6195c4af46d59b82299a35dc2e50dca1cec36d8569875e331a16cc6631b9636cc68682ff1b96332453182d91a0a206c6d986bb0756371c37986f90e9e36ac180830514ca281467c80dd14ba33cc5208d6700aa))) (q (q (ReplayFast.packedGroup 6 0x734558807d078a378c5548ddf061a1cbc50786a901090b0606280c30cc2197c35a8dfd1a720b04242848d091232ec30f861b0b6e35166f58afc9a7301ec03b807d14220b6e6298ac485831ad4055869b040a083c0f7805305822afc53d80d302c634e405986b105b61cec0008d449a731ad406280c30cbe0cc41918acf145b1d8455d42db8d36081435a8a7b02c6034c1078abf1bfa02ac0f780b70186014c33086630d5a1ac439f873b0d461a64360806702720a8407683c503922aec0e68363145a0bfc04242c18d3605a416d80ab0d36083c0f78053058200046db8139065234e2160c2db1bfa02ac34d820f03de031406180bd00a6198432f866305820724010802301da119c09c86bd0d861cfc39786990d661c0c03380b305420ca4195829915d22bcc2d385b719ea2b9a16dc20500c6034c6b580cd1b1629f2160c20500c60b6c160820f05b6380c0e68dfd01561a6c10281ef00a602cc35686b1145a1cfc39d8d4b0d9a1b04181813f1bfe29f2701c329063e2b4216dc1cd1bfa083c0f780c50186014c32f82db1b1628b40598329065638063b08af2945b02ac34d820503de014c35686b10e7e1cec36686c1027204fc0778a2d1bff158c1114a2d941236d45164d8b833a040c10280c50186197c0698a0918a6362c54342db839a0674081820503de014c0668d4b05fe0b6c05986ad0e7e1a6403382a11a3937f61028211041e2bbc6fdc3c3151902ae34d8211041e02ac1bc8aee9bf30314061865f0906121c5808b171bef16dc30f4df5962e0eb62e68b0a815702a4102820f03de031406180530cc2197c33180ab1b7e2aac53c82b91aee36145538db905fa0bfc01080250392119c0e68ab100fa0eb43a086a5010a283c1868ded878a2aa21d6c6af075a02ca6c2c0a91aee0ae434d820514f2058c1078aab1b7e07bc029807b065221ba6bbc02b005a283c6da8a30917700c403442b98cc2197c6bb40ab8d36081406280c30cc2197c33186b5057202ac242848d091232ec6c4861f0c3616dc57e8a8508ce35b40b18631004600ac56981c9060607346a542b98d360814107805311761bf439f86991b0a00bc6f68a8101a6058c03382b915e137ce1988ace9bdb0de434d4d8b8b9a379a6c2c69b041e36141bc8a9a9b0b083c34d86b51a7e22ec381872f0d861c0439d86b10dfa1cfc34c86a306ea06740818205042233140f780c5018602f4031865f047a0a5c14f82a1058637b46f7807d0b9a377430d85b70c420de45408d8515a2034c16d8d8a9be3199433386370b6e2b4c54283c515cd37b606280c30cc218fc31c865f18da16ec6f6861a9bdf0de45744ded818a198432f8deb8956118a45dc3750d36083c02988bb06f234426f2c0c500a6198432f8a9f18da119c54e83cb1bb713b42064d11818a030c05e86610cbe2ba4636846715ce00941e584ed1a220a7a45dc6b50d360674081820f1176173469fc379157d22ee1ba869b041e014c45d8d3f1bb6169c67a8ddd0b6e0de45734ddd86f22bca6edc0c5018602f432f829f0c3e08f45524d3f80fa1ad434d8205041e07bc06280c30cbe376c30f807d0d6a014c2d38cf50b6e2b9c5428d3f1585376e5798a93159e34fe1948cc09177030c05e805305420a5c14e823d0b4e33d43558aa505722c62355c5b7153a0ae4581469b998a083c526820504f30f0c52141d58b4e0a62054c2050422083c66281ef018a030c029865f015207545218a4d14ae034c196869b04f2376c05986b10e761b6c35582a3148a372c524823b050e169c30f88ba8d57030c32f8663198e09fc4518a4884f3331410781d5149a081452183c514950756102806303aa09e4160c0d31ad629f213cc1d501523314107863904f20e340ce8103040a08440f780c50186014c16082a905462b4456e8a7d0d96375c3978ddf1bc50b060548205042233140f780c500a619843318ddd065a33841608163145a2a346da80f71412072403b81cd19c61b7c38b86aa99c7030c32f8663198e09fc4518a7a99c3014c35087170dbe09fc006800319c107560548205042207bc06180530cbe198c0ea8ddd065a338c6f28a8d02c61a8438b86df198e09fc4518ac88d43014c35086c51a7d338e0ea8ddd065a02a410281ef0186014c06980cd141236d41868a2d14f6057c0778cc719c604e26f2c1d51bba0cb405481ef018a030c029865f1bca1cbc35986dd04fe0a1400485a70166187c6f4c48d197537960ea8ddd015237946ef8de88f371e6c1424de9840a0314061865f0ce6379e3b08a929bcb07546ee80a9198a083c31c8279071a378a6eec0a9041e081410881ef00a619843318db715022bbc069816300ce1a6434e873f0e761af43688139027e03b42b18ddc83ab083c1578af10186081415182af03aa02a4662820f0c7209e41c6819d020608440f780c500a61bcc6eb872f1bc608141088a8f1bbe2c4a6f1c6610cc60eac4834de1950e31b45424ddf8da61b0c0f780530cc2198c0b18139027e03b42af8ddd8392073411146f39546372c565443f94f6372c53b41d581a62a3a054c20f03aa0df4054827b855e2bc20eac205041e33145218a4d03aa0f146ec41d5998a084452b869b041e293419682051486034c0ce810303de031406180530cc2197c3318ddb01661ab439f86a30de6280c01581d50582289c07b81c9039a) (ReplayFast.packedGroup 6 0x198432f80b30d5e1ac43a0873b0dc61c0417285cd161631b42338b010796354a6fec0a914e201e40f780c50186014c330865f0cc60bf4012823f08ce2a8458582a3005e121c6ef4de7878a29ea6f1c53515ad377e0598dd78d5a1cfc34c806a9b7f19cc55f4d9d933a084c33989d69a47198432f86631a462a026c5c5cd129d36164ce82070426241405480c30cc2197c33180d301aa033452e8a81151a2a4c53e8a09061a314c53d8d23950e0e5c2e68535129d332e665828099c703543188a4a933b02ac4e749058156085410b8a4d041609e2368c6610cbe121c2458de08d0f0bf453d40ab815604d405480c3120a24843688a670d0e2972490c20b042e2a02368c6d1055a030c09a80ab120a2674368863919c60e34540837b0d9e03cc0f780530cc2197c691827f0dbe1c5c3628d37028205ac2768aeb15ce31b457485350ac616144904d23818a030c32f8321065e38045684ce38da202ac09a80c50186197c3318687076e0dd46718321065e379c53e4ce380a603cc09a81ef00c6338c36f87170d8a34dc0a0883909da109c542499d95de1a1c54649058da202ac09a80a90c720e941c68d0f120a24244ce8d2306fa0cb40f780c50186014c32f8d850e2e1b7c14285a70c06187c58b4d8580a61b146b5c1691a6d27e604289f90dbd34e6331882f875620ba691c2af1625267603c837d065a04d40f780b70186014c031820b133a20e469b86c30e5e1b743738ce305420aa41518a7d087e0d8c11d839715470bfc16f499d841603cc0f780530cc215fc2b584e502821b0c39786dd19c60abc547490994e2082c52e490586fa378c1d5855d026a18e433186410ac2159448489050a2e140a368c0ab026a02a406280c30cc218e432f86630c82298453c868704160e345558ab50d0214d45588c6d08ce2abc284802509da0bf455383970d530ebc4824681875e378a302c053054600bc033428381e601e41a481aa8157198c0558375076e0a0c1be86050d9e02a453380f300f2086c09a821902c6034c0f780c500a6198432f86d100d21a6439f86810d7a004c09d83cb09ca119c2b58ae90aea1aa2368c0b7005200ac0188a190d3e2b92354c0a914ce01e406981ef00a601a434c869d0e7e1cec34086d10026088c1e786a915c91b3e061865f0cc608d411d8d9c8d5302dc0e781d1146e2864023869f88f20252302c16301a607bc0e6869f04461b4439d869d0c091a7e10d80a90cc60dd41db837d14ce03cc09a821902c607bc02986610aea15ac272813b0d7a1cfc34c86058cd2086c05481e9039a198c1ba83b706fa299c09a82190aba058c069805300d201b401782a105521a7c6ec43498cc21b24363873b0e821b04367813b0583088c27285750ad50a0e33180ab06ea0edc1bc8aaa8157058c0698135015207bc02980ab0506298403c8d370d7a1b0c39f872f0d461a6435982c101660d2454a83a9805e0ad4033434981a602dc029834900ce00a40158a0f0e5a024c554830f1b450d260548a6100f2034c05b80c305420d24554872d06c6283c17f802b0d510b0606280c30cc218fc31c865f1af20ae455c8ab50c3e085c1c68aab1bc6343c2218ab118da1702141c16301a602a40f786d3058229941418a5f1b96298c1938ce1055e29ca141c16301a602a40f780c50186014c32f82a3046e3384350832f0e2e29d436f8282858307bc36983a902c6034c02980791a6e1af4361873f0e5e1a6435986dd0c0a2854160802b0546019a369c16301a60aa41908ce08c0b014c0b181ef1a6e1b0c39786dd0d7a1cfc34c80d3018a030c32f86050da63384033832f000600bc34d828385061bce2d3861e8da70a8c15786f28d530744042469b959e372c552460580a6058c0f78d370d861cbc37386dd0d6601e406980c5016e030c32f823b064e02cc67082870542169c1b1861f05fe0b8416f8dd70c0a0e5c10b8af28753058c06981ef0186014c1d480791a6e1af4361873f0e5e1a6435986dd0d360a8415482a3055e0b0449d8aa2858307bc06280c30cbe1b2c11d832701660a1c69785a70c3e2b8a055c21b015219a40f480ab075201e4334821b015207a4029816303de0ea469b86bd0e7e1a64361872f0dba1a6c15182a905421b0439d86c901e6073406182c1035a06ac29a869f0d962b7416b82171ba11a7e061830d12762a8454b82171a462a6a34dc16301a607bc06280c300a6197c670806706420c9c1978003005e1b2c141830d0b4e187c56743a982c6034c05481ef01860ea46708321064e29941868a62875302a406182a105520a8c34d42c1839a058c06980a903de014c330865f05821cbc36186d31a6e04fc1118a6d09ca15d4636856b14d613b453842c182c6034c34f82c107511a6e4ce8a6485831b74334821b015207a4629802f0006030c54f869b05420aa4160469b82c6034c0f780c50186014c32f8ce105060cbc2d3861f13bd0ea60298068858324ec56b40ab8cd2086c05481e9039a058c069813503de031402986610cbe298403c80f31a6e1af436186c10e7e1cbc39d86990d661b240d581ad01562ac4231847511762ab2055c07903de18e429a8ab5042e0e345558d0f0752110c05940a9818a030c33086390cbe198c662820f04220814054869b01560b041c68dbf15562ad453c8d771b0a2a9c6dc82fd05fe008401281c908ce)) (q (ReplayFast.packedGroup 6 0xb946fa8e2107a23872581c20b1c020f9c7148397160602a405586b51a0a38540f78053117602cc35787410d8e02f401380ed0362387c70083e71c520e5c0f780a901561ad46828e1500a622ec05986af0e821b1c05e8b03004e03b40d581cd0d3e1ac439d86c10e121b8c7158b0b14420f447164b039c020f9c71480a901561ad46828e1503de014c45d80b30d621cec36086af0e821c24363840b0c7e190400c83cb07ca386c7108e2b1606082c4ee4b03960608544ee4b03939e0e5c05480ab0d6a34140f7805301661ac439d86c10d5e1d0438486e30d8e03cc0d581cd0d3e2c0c5048a871c5b1734171808308912c0e0f78053160538ae0f78053162e082c10a8a931606296a710c3970816198431c86630c82157471082070a1219cc52d8b0f09da14d44a34e2981561ad40548e27820636c453a4e21874a07bc71081cd0d3e38940e88d231525389650e8a250a6a388e2e6844c8d3f02dc34f4e21872e06bc70fc5351c3b19cc5874e1b8c7e102c1f3864107ca006405480ab0d6a341470a81ef00a6380445d80b30d621cec36080b7159e37cc53d8e1708f202540e68e199bda0a0e05480ab0d6a298c0f780530505385e05586b514f602a453181ef00a628440e8867315920a0e10a8a4902c634dc1d382829be7082c6f6c673159122ee1948df287cf385470080a901561ad468281ef018a030c05e80530cc2197c21b846308ce11b4629846907ce2b3c560833103aa02ca1f3c3cb004a385470080a901561ad468281ef018602f4029832901660f9c0ea867315f50756358873b0e021ab439f869907960094029803100d6103c15081d487cf02a405586b51a0a38540f78053065202cc358873b0e021ab439f8699018602f41f3820b15ee37b401885a700d60a8414c43e7815202ac35a8d051c2a07bc029832901661ab439f86fb11762a0c01883e691770ca470a80a901561ad46828053117608545388af71c2e288245dc3291c2a02a405586b51a0a014c45d8a4f1406290470bc031137922ee05480ab0d6a341470a81ef00a60ca405986b10e761b04356873f0d32058c54788bb14d13856700848b13bd384e0b182829c03380435b4e118cbe1d82707c467158938360b4813a9c132484577820915191ade35b89d49bef197c6fb4e0586520e5c0078011036211141724d45878629f2581c163151f03cc1bc81388d6f02a405586b51a0a07bc06280c300a6198432f8e050c3e186c2d385b70c421adc1918a8f040e082c6a280b30d621cec3808b031bd62c4c52c8cf509da2c3420983cb08cd37ae15f8d54960702a405586b51a0a0c8c0f7805301661abc3a086c7018a29ac5808ac314a22c0c1cb80f3057e06c46618535060635b457e4d45818a198432f8deb160212146a24deb818a198432f8489090637ac5854a8f8d6e0c8c062865f0186381430d80ab0c3e16dc2d383c701521ad468281ef0cc22a3c54282bf1aaa120c6f58a869aab014c6aa46b79c0a02ac06280c30cbe187c2db85a7078e02a435a8d0503de014c4908e0914f62a045428a8d063e084c2448a43016613b435b4e09878e248470280ab018a030c32f861f0b6e169c05486b51a0a07bc0298207041229343438ae715de13b4244869508211236243848c9c0b02ac00383c113ad37b606280530cc2197c5858c6d08ce2c041e5840e891b198432f86d1091a122c1058d409b6731b45854d1183de37fc05986b10e761c04330865f15d23444636837515ce13b46ba4d9d81561ad455f80a91a0a031402986610cbe00bc11c801305c20f2c2e68db29a6b058c69b4cbb9a6a2c142418b0e933b2bbc10a8a4c920b314c57446879c060c8c55f40ab933a084c10380ab14f22aac6f680c50cbe030c3b08cba815732ec4ce8207120a02ac3438a8d1c020f1456e46879b3a0314061865f1976187c2d3899d040e02a40f780530cc2198c702868714ba034c6a18de105fa009411a8467199601f45364de19a0a298c11d8cca9a87198432f84850912350a343ce051b3a0314061865f1976187c2d3861b133a081c0f780530cc201e470486871c16332c24284891bc1382e06a863114f91a1e061865f0cc608d411d86869c1301e470280ab1b3a0314061865f1976187c2d3861b03de014c330863f0c72198c06985c1081631b47048235001a08ec17e8d89090a14d405986af0d621d0439d86c70db606c41d882849c13332c24286311c0f0f1456b4e0599760aa41578adf1c03031432f80c30ec102ae6ce80c50186197c65d861f0b4e26741038213120a02ac0f780530a322a043678aef00f2034c6ff827b199537fe330865f090a12245748c6d15cd3676062865f018632ec30d899d0426367419683210c622b426cec0c50cbe030c65d861b133a084c55583230c622aa265dc99d042632ec6c2cd85065e0cc45554d8595720cb45794cbb9b0a26741038213120a02a40f780c300a6197c3318d9d157229d45498af3162e32ec03c80b30d5a1cfc34c8dff159e0bf411f8aa502ee18126ffc0a914ea01e40f78053197602cc35787410dc61b1c06280b70cc2197c1cb823b05be0bfc65f81ab035e000429a8b0f08c611a44de8dfd98a628926cecd85133a084c48280a90cc2197c6ce8ab515de29c46fe8ac9072e37fc243848b1a8335045854dff9bfa2b2411d80a914e201e40f780c500a6) (ReplayFast.packedGroup 6 0xb940018068945f289c501872d145d1a7e0e68a85039e074451c8a1b0e5a365c34f8a9c997302a405586b51a0a07bc02980b30d621cec3608a7b1492058c69f8d36994f07340d086b7015202ac35a8d0503de0314061865f0c3e37dc5428a5115862b9c0e8832914361cb43558cc115392c0e0d086b7015202ac35a8d0503de014c33181d51a222c0c10c8e0113be0cac05986b10e761b046538a571a0e2a32653cca701561ad40d081d501522c0c70089df06561adc6888d0503de198432f853519d231b45438cb914a533a60d080a901561ad468281ef150a294465cc16319d1329e05480ab0d6a341435b81a11a2207bc02981d51c02277c19580b30d5e1d0437186610cbe07340d28ca719722c02653c1a5039a02a405586b51a0a1adc0d08d1103de014c0ea8b031c02277c19580b30d621cec36087010d5e1d0437186610cbe14d46538c6d150e294c0e781d1147628743968d9705fe3792653c1a303de2a14528856507cd2c0e05586b70342344435a81d5015234140f78053042618241cb83290166329c35787410d8e1b8c0d58001001a0b7c17f80a901561ad468281ef00a602cc356873f0d321adc05b80c316060d8a688c0c50186198432f8e111bd22c046fc8db2994f073405586b503420754109860906520e5c0548d0503de014c330865f01661abc3a086e31c02329c5808b1719732a3463681cf03a22c2c51e8a210b9a365c17f82e2994f1824330865f0a6a1c0c1e18a8518da348a381c6610cbe32e2304c6610cbe2b9c5778c6d0a6a2ba20eacd890a6a2b220d0c0a901561ad468281ef00a6380470a81a114ea298c6fa832b0165074e2e68ae88343198430481a10cbe198c0e9894f1c02102c31f863913be180c2dd894c83a718240d08ca703a607bc0298d1103aa085c4908e13149907563048ca71c2a380405480ab0d6a34140f7805313be0754059832b0e0603cc52441d59a22182470680f303a934463048ca71c2a38040d18d9d042e1c0c70d4609994e074c700840b01561ad433086390cbe190410d82090416382455f8af31a22293428484ed15d2173429a89948343068465381d31c2a380405480ab0d6a34140f780531c5a38bc0598e2b0816198431c865f0c82142430489de9c5f329c05480ab0d6a34140f780530d5a1abc39f87410d321b1c0d6800101e6290c0bb80689c5b068465381d31c2a380405480ab0d6a34140f780530352383405987031c57085c710cabf06562bca381c0ab0d6a07bc06280530cc2197c4ef832b14f6292456484ed0a6a0f9c56286c308ce1cbc1e58703081938360e981ef0cc21ab4358873f0e761b343608e0d0aba085c49082c1933a058c16083e69c1b1ac439d86c1194e074c05481ef00a6198c10c8e0d03aa341e0b18a4f9a0e34da0eacca71c2a02ac06280c3017a198432f8a570a6a294c23381d507aa293a653c1d31c2a380405480ab0d6a34140f78053026a084c4ce8abf15e60cac05986af0e821c246888ca715d1344605480ab0d6a341470a81ef00a6074c7008af3157e0cac05980c5018602f4330865f08ce07541ea8ae48343074c700840b015202ac35a8d0500a6198431c865f0c8206940d08e210436081c104820b1c1229342848abf15e613b419589950b9a3442710cd9d042e38046ce89df0426102c05586b50cc218e432f86410a12386c304c32b14922b2427686091329386e6ce82130d6e02ac0e681d31c2a02a435a8d0503de014c05986ad0d621cfc39d86990d8238340e883a907ce13b4510872d1542386615a8cc08753014c50181770e5a0ea45224e0d83de014c7048a4309da38326cec1cd03a6385470086b7015202ac35a8d0503de014c55f8af315020cac0e781d1016628dc50c86af0e5a365c3a08a9b05fe1a143718d9c9bcb02a405586b51a0a0b7c1718239154a2a842e68de49bdb37b45674e1785860e243884df59c2a380405580a9018a030c05e86610cbe38a423381d507aa29a26f9c46908c5376e0af80689547057c09d4a2f9492280c5228d970d3f08e455143e780a6058c09d41d3815202ac35a8d051c2a07bc0298e01117602cc358873b0d820f9c71481d3159e2b146f98a7b1c2e38641e886ad0e7e1bec35b80ab0d6a02dc0e681cf0e5a28cc54b8047005e1a7c04a8ac108d20fa20e9ce0107ce38a405480ab0d6a341470a81ef00a622ec05986af0e821b8c1cb8a2f05be0bfc0e94a2f9c0202a405586b51a0a38540f78053117602cc356873f0d32102c06180bd046a000c5178b03854201aa517c63f0c7216ec14c41d383a638041f38e29072e02a405586b51a0a38540f780531c0222ec05986af0e821b1c356873f0d321adc05b80c306c60a84161806b000200ac01781ab14ee28bc50541d39c020f9c7148397015202ac35a8d051c2a07bc02988bb01661ac439d87010d5e1d0438486e30d8e02dc103820b03a62c0c57b8a57162e2c2c1e780f30b9a06ac1718449039a0bfc234808301322882581c0530ce62bec5878a5b079e376a0e9c20b040e38041f38e29072e02a405586b51a0a38540f78053117602cc35787410d8e1a145818029009e014402581d30ce62c3c52d8aa507a203cc11c801283a7295c51e8a2101e6074c0d54b03841638041f38e29072e02a405586b51a0a38540f78053117602cc35787410e121b8c3638b03046a)))) (q (q (q (ReplayFast.packedGroup 6 0x81c16d80f3056a028c0548d0501860f4429a8b17144217340d08aa1058624ea1a4caef143214d448242db9242314c50142c19592284429a82da856b19040b1820b0c72081c2058509041200f406a80ab0d6a031406186610cbe198c30d8ce3056a18c46e88add09da251a15ac03d01aa031432f80c30c36058c10580cd050718c450a8add18a6378a0e7c6311575058e01e80cd01a602ac35a80630cc2197c53d8a0918a62a1c0b18a930b9a0a0c54281cf074a084c7048a430a6a05a43f384270331073e01e80d3019a28246298a8701561ad453d816315261734330865f0cc62a040e78397079e253c541843d08f22502141c03d01a603345048c53150e02ac35a8a7b02c62a4c2e686610c72197c320840b07a2073c1d28213042e382452185090a6a347a0e7c03d01a603345048c53150e02ac35a8a7b02c62a4c2e680d514fa028c0548d05017a18e45408d23072e2a3410a8a4301e6068470b8a768343014c01782390d220b920b1c03d01a60314061865f1c16186a01ec0ab0152031406186610cbe068401e8a6b18da37dc714403d83421adc05480ab0d6a34140f780c50186014c01e8163040e082410582c11a2202cc35787410d8e1b8c38482831bee197c330828318da341c0e786ab01e606c41cb89d6839f296c0e78af2850729445618ae7039f03cc1cb81b082c700f40d080a901561ad468281ef018a030c02986610cbe198c0e78217042a0b0415a8163069231b414183a90d8e1d0435780b3198237241cb894f0d3a181c54943a9835a06bc079839714990a0e06180c50156068410b82c101521ad468281ef00a6329c14180b282c70ad40e78215042e00f40d080a901561ad468281ef018a014c330865f0cc60ea434f8a4f18da33046e480f3072e253c0d886070d922a4c39d81630d82377469b4a4f950a32ec0e88d6c8d3f0ea415a80c3018a02ac0d081cf042e0b0410a803d0d6e02a435a8d0503de02dc02986610cbe02cc35686af0e7e1d0434c86c70dc61c2465f869f18da1aac07981b1072e2a0457481631b2e388a355ca4d14a63814711469f95ce0e5c34f43a9856a030c06280ab0342073c10b82c1042a1ad46538cb8856b030c06280ab0342073c10b82c1042a1ad46fb8ac306922b9c1cb86aa839f00f40d080a901561ad468281ef018a030c02986631c02073c160821313be0cac53d8a491a7a058c15a81ad0d921cec3608a4e856b02ac35a81cf1c02030c06281a10582277c1958a7b042629240b186b703de014c33181cd03a228443968a97005e0ad403386990e7e1af452741cf9c0202ac35b81a11a2200f405486b51a0a07bc02986610cbe02cc35787410d8e1c240e7821313be0ea40d6800f01e629445248c6d1c46294a1d4c65f0cc235a463686b71a2a02a405586b51a0a07bc02980b30d5e1d0438486ad0e7e1a6401e83a914862a1c0b48d9d1c450ea632f866118da073405480ab0d6a34140f7805301661abc3a087090d5a1cfc34c803d0d6e07441d481631b3a388c50e872d1c322a7a6cec0531b2f00140344d69839a068435b80a901561ad468281ef150a29440e88a1b0e5a386454e4d15839a02a405586b51a0a07bc53d8a4903a228443968e19152d073e35787410e121b8c3638d0503de198432f81cf035e06b40078d07072e2b9c5798c6d1c462ba20e7c1ef016e198432f81cd1a0e32fc68a8ae7150231b40e781d115d228dc50c85cd008e112c23480949a2b198432f8663072e1a7c4a78c6d075b19cc1d64cbf95262bcc65f839705fe06c400682de9a0f37b455f4ce98ce62b3a01ec1a10cc2197c01e82090416182470081a918da12345818ce58ce62c2a581c53513b9248652b853514a5123658b85350e0506a65828673160100f60d080ab03de031406186610cbe2c0c10b8215007a0b040d48921069231b46fb8dc9072e330434e848c9983296c2438a528d3b014c7094349842a085c0d080a901561ad468281ef00a62a14528869d01e6058c1a449218d6a2b0c6fb8ca685830b04194832b15ce37dc57942c18d6a2afc5618df7117506a601e8b03042a085c0d080a901561ad468281ef018a030c02986610cbe02cc35787410d8e1b8c34e8c6d1bee0a0c0d481ab001a03cc1728d1514b506a6581803d05061ac439d86c10d5a1cfc36682170aba07bc33081a9072e0b0454042838d621cec360821701561ad455f828314f51a765288ac315ce03cc6b4403d960608540d2892101621aac01e848d891a2a4a01ec0ab0d6a068465380b1034a073435b80a91a0a031405b8053039e074401e84871ada294c51d8a1d02c61cb46cb8a9f05fe00bc11c82df0dca1cec34e8068807b074405881a3034a197c3318703197e2894221843905fe0c444a082e3154a00f437286898e761a22653cd89090e2b3a355c1cd03421adc05480ab0d6a341406280c300a6197c30f8df7150a294456181d102c61a7c50d86e50e5a1cec3558ce492432c0c10a821701561ad46538921145f22ec71049219606085c10a8ca7034a07340d086b7015202ac35a8d0503de02dc02986610cbe02cc35686af0e7e1d0434c86c70dc61c2465c869f18da28bc5498921150e38142e6844905c611a404182ff01322822517c1a5039a085435b80a901561ad468281cf03a228bc4ef8cc10b9a276a660c163015202ac35a8d0500a6) (ReplayFast.packedGroup 6 0x2b0616080a90cc2197c33182fd004a2a0e247846685831bec32f8661015231b40b18de903fa01e40298acf154e2afc1978a83058235645604a8382c62b3c553832f0df62afc19b8a8295831b6c197803d0cc60efc1ba82ad1b051bee05481631bd207f403c80530cc2197c57b80c7063a118c233846907960f5465c86b5066a2b0455d803101aa02cc35683e98e7e1bec1f44cb981522bdc063831d19720ccc6718ce998a62bca671c1630cbe1984054846707aa37a40fe807900a602cc356873f0d3219cc57dc05315722b8c57d82a91b8532e60b18ce895ef02a40b182c115ee1ad467442c1807a197c33180cb019a0b0417e801d1a412bde0b183a51b0a02a46f481fd00f2014c05986ad0e7e1a8c3398af6962700ac0444af780f2198432f8663159e0be417e82ff004a08fc2328aa508d211cc0178089144902a629a81631bd207f403c80a915ee2b145898ae906820cdc35d8ce29627058c70f4af78152058c29a8cb8949f16ac58646bb81a603545278a868153058c29a8b0f01522b141958de903fa01e402986bb0166034c06a8a8715ae33e458946bb82c614d458780a9158a0cac0fe803d00a6198c358873b0d821b6c70e8ae9077e0dd435d8ab115ee001a684c3c115ad02a60b18535161e37a40fe8079015203540668ad7061a2872671cab115ae32fe1548d0899732c3c19e8b138ce62ba257bc37f19f2248469a8a868153014c32f86630d6a0bf4558823f065e02a235dc053055a331a2b3c3771561058e03c803d00a6198432f81630ace1aec24d81a108ce2b241ea8af70062314c51080cd03aa0c7419c834315ba2ad4181823b05520b7c0358d7b0dc9075624d86610cbe119c00f81d50c351aee2b3816300f2014c5858cb9063a0ce41a18345067e2b7455a8aef1592035411d82a903f62c4c5808cbf08861aea65fc05301661ab439f84230d32370c57b4b138906332c2d68b12997312542b38b0b02c601e401e865f0c3618c456e81d316262b2465c8d1903e2017454680e9019132e618f82bf01aa197c30f85a700a61a7c5808df7156a08ec57a8ccb0db6110c39d86e505c91a7e06a84831bd5159e34f833f06860ce418e80c70a6a07f403c86610cbe276c636846318a6119c1e58a8315e612ac029865f0c2e169c6518aaf15a60aa42b34ca380a612246ac8aa095e703540668a149543014c6514a838a6a07f403c805305822aec6c48aa7019a00ac24482a91bbd29de06a84890b5a37aa2b3c23b0cbe185c2d38567199528b61548cca8d3f14d401e865f0cc628b424a861b0d3e24ee330865f1275293e67c8ad6945b14d401e86610cbe125430d89051277119c00f81d4920b00f424a865f0c3618c448280c900be01846d441d38cbe198c17e801d03a5241656b80e90d6f0f1454341d58cc2197c0ea846283a7199c32f866305f20bf4064823f03a50ad6206806909ca05740aa416382c61adc05f8345056a2bba35bc03d0cc61adc1dd8aee8d6f197c3318397056a2b2400e82fc82c706940d3807900a6058c35b831d06720d1419f8349157e37fc56880cd00560c0c45380848d6f125401e86610cbe186c35b846308ce12cc3f3c01f01911ade0b18535007a198c34fc3bb15d1058e29a86610cbe198c1cb8163003a007c05f80c105fa383a15ac03d0cce197c331839715920cfc17c82fd047e125415a4585892a18fc31c865f0cc60d141df861f06fe17020eac4b30191058e29a803d0cce197c331839702c6075419f82f905fa08fc0d08afd09220ad630d80c90c62074e06f831a8343198c32f833f05fa0094330849b08cd058e1cb8535034a069c03c803d00a6198432f840b0912058c074849501562b141608463019a00ac0648469010e0c7445341638912102c29a807900a6198432f849501562b1453d82c108c6034c0158469137a0c741918a2c8157125431f86390cbe1ad419f8da681532a7c05982a3005e375a01ec65f01860314054803d01aa03340558a65140a314c3b08e28815700f406680d50156031406186610cbe198c0b18209041606846b682b5079e1adc0e98aef16162c5c1cb8d8a83a71adc15a803d019a03140d08d6d02c60824330865f0cc61f9c4a785850ce6074a2c2c2b50cc619843f380c3018a02ac01e80d503420f3c0b1820714b61a7c4a384e90ac62c442c289488d3f02ac0b182070186031401e80d503420f3c582820b0d3d1f9e35b80c3018a02ac01e80d503420f3c15a80cd1ada058c1058209040e198431c865f0c820e5c5268af315d217343f385031aca2baa3f3c1630412068435b8397084e2b9a35bc0c3018a02ac01e80d503420f3c0b1820b04121ad4683469f8c721904246c4270a050f3e32f861b1bee18c456942b5807a033406281a11ada058c105820901aa030c30482b5091a33940d081630416030c06280ab007a035406682b5091a1ad40ea82090c12081c31c85cd1a250ad632f82830c3506860b1820b0412081c01e80cd01561ad433086390cbe198c320840b0a120ad40d08d070d220e5c4a789470d3a17341e782da8d3b2c5c2768a5a8d23190431c840b0a12198432f8aef149a2bcc50c84ed18a6074c4ca41a1856a058c1058209007a033406a8349079e0b6c29a81a115b90f3e6fe86730753314c51042db99ca2c3a0d0c0ab0d6a00f4066816304160b041048349072e)) (q (ReplayFast.packedGroup 6 0x6ac0e68083139a27444dcc0490135058e4dc8163161e0d0c48249b9937202a4194807903f6014c05986b10e761b6c0b18ab115ae15a61548568937326e419a8163120a2c3a4dcc40b003e18fc31c865f02c62c3c25087af8672369a0b1c0a9065201e40fd805301661ac439d87010d5e1d0437186c7003e38140b140a9803e02a4379c6610cbe1b4e24c803d066315bc159c4a908c502a60fd801f007a19840e786f30152122c65d8487194e018463386b51982310c6bc837d150e1b4c56b833319d102a6379833103f6007c03c803d00a6198405986b10e761c0436080a90d6a2b141598ac318ce1274524857301e61394279813b02d62b1a159c3d102c7124c09fc03d00a6198415940a98de60cc40fd801f0f5e02a40b1801f03f60cc403c805301661ac439d86c1027e10f601e80530cc22abc633849d148e15cc07984e509e604ec0b58ab2827f0cc402980b30d621cec36d86c10d5a1cfc37683a5007a198431c865f0cc610f4063857309ca276463384f3071a04fc15489b905f60bfc1aa8d0f0bfa0a141be89ce93731ac439d86db0d5a1cfc34c8053046a08fc13f837d1372291209fc0531bb22b64525816b027d27665698661078a310c542443d807a276424e81d282c70cc403c81fb00a602cc358873b0db61c04356873f0d3200f432f86630816058c558809f15ae0aa41408285046a0044001837506fa0bf4209806714a602fc272843c82c701e402980b30d621cec380803d0cc20f440b18aa9005e031c159c57309ca1032017c6ad0e7e1a64029865f0cc60bf411f8a95005e0acc035416387a2014c05986b10e761c0401e8661197102a603c80530166007c01e865f0cc60ccc6e581a305f20bf417f801d046a02a4674816315f933a624e8a0b81d603220b1c6af0e821a14356873f0d4601e40298a9d143600bc0b140a980f2014c05986af0e821a14356873f0d46282c0178ce31562283c1e880a899c7014c2d782a31995282e35787410d0a1ab439f86a300f2014c54f8a0b07a200ac054c0a901091ebe198807903f6014c05986b10e761c0401e8661158a2a9c6718ac318ce12743d78a4899c700f4029866107a232e62d7841309ca124c2b946f3803e073c1d2803d0c722b3c58786b50de632ec22187e798ce0e3468746f3959e1ad455c83a51b0a07ec03c803d00a6198405986ad0d621cfc39d86990e021a6c57182a90de62c14633849d14b61ebe2b980f306fa13946ba46f387a200f402986610cbe198c206806b09ca00ac0178573144a2a940638d1a8d371ac439d86db0d5a1cfc34c8acf0d6a2ae41d28d85007a014c32f86630d360ccc15182370c0a0bf413f815d003a00841ba837d02a6296a0e7c1fb00f2014c32f84a10de61ad41a18df70c362b0c65187af0e021cec35880b30646073a379c661007a12842b981fb0fce2ab43798ca318ce13cc5898aa7158e2aec524816b05520df46704ca393ba02ac56149dd8816120c4ee4aad86460cb455446f3807a1f9c25081fb00f2014c32f80b30d621cec38086db0f5e328c5618aad067e1bca651c661094215cc27281fb00f2319c5898aa70efa2922589c33f03a52ab6029865f0cc62abc5618ad3067e0bf4154823505011ebe330803d094215cc27280530f5e102c4eec0ab15891f9e25087618cbe0ce43b0477d81e60df46ba43a9875201e40fd83970ef90ea606683a88efb2c5c195865f0cc231b4580848b00a602cc356873f0d461df456e8c53091e2a84510477d8cbe19846368b171602122c195805301661ab439f86990d621cec38086db19462c5c1958b01091600f4029863f0c72198c55a85c5047616bc143877d081e10441ba837d000a139452b8069087b05740ac43498b522562186cab5162e18fc31c865f0cc62c042e282c18b5e25620d1c3330619007e00f89dc82c72c4c042843d0153068c009401f82c600f4054801f0fce0b04066834906821bec00342c18582058c054801f0fce277c1958de903fa01e402986610cbe02cc356873f0d4632e40038ad1155a0d22550c303154132e6054801f194700f4560c3350df51f9e3f3833515811f9e3f38ac18ce62b0257bc4ad01912b061e08ae2955b0c0c2478aa19be62c4a4dcc02f00d524ee05d836a803f02a40b1801f127626e40668349066e33a24dcc16301520b0400f893b13be198432f80c708ce0f541e5831d18da37a40fe807900a602cc35686b10e7e1cec34c870113720cdc65c8ca30b5e2aa45568031057601aa4dcc16313be014c3048d53155524ee330865f018e119c1e5831d18da37a40fe807900a624ec05980cd0ce637f249dc6730d621cec3808de900a62c142b2840c803f02a401e801f0df633a200fc2c102c62b044ef832b0cbe19840548c6d1bd207f403c805301661ac439d8af7197200f4330865f0ac2123c49d846308ce007c1e580c9154212c43018601137132e65738aaf197e2b4a57bc7e701511bee330865f0df52b060b180a9058207f403c83970ce62b0249dc48f12752b0656080cd1bf92b0655c823b0652197c3308de900a602cc35686af0e7e1d0434c86e305be1f9c5718afb06060f54512847508c91f9e32f8661007a1bee24780eb0fce119a160c03d0cc61bec16086b519e22afa160c1630df6277c6f481fd00f20b04560831d067a0ccc3048aab15a216bc06a82a91aa9) (ReplayFast.packedGroup 6 0xf43398ac901d6344a34dc1fb00f2014c05986af0e821c2437186c7000a1a6c38180eb072e08ec7028447035e0b7c2348083039a0bfc04c8a24960f001401e86610c7e18e432f86630b8a06a44ef85af0f2226cc4a683970ce617fc5648b071369228e24a8d85114612440d448a38c7e18e420585c513b607ec03c805301661ac439d86db018e0014330865f0cc6277c2d7894d072e0ec43398ac911460a1a68ac7410e11344e19980c8939f08e419c89ce960f0ccc5834cdb80a602cc356873f0d3201ac0018cca960f197c33182f906c30d8406449db956a19cc55c484380960252224caa70346283a195cab9064b16b458c41678816103420883cb07a22c4404f8b0e815328640d18abe803f18e41c38158800b00f400f80a9000a032c06980d51a221b4c19b849313a1001601e866302ce33c419581670d6a001422480a90cc2197c5738ad118da12bc3438dc906490cae0b3803d089203ac3f34167800a198400f803d02ce0cac621878118ce336a3c0cd3315a50cae0b3803d08920cdc4ed416782ce17ec00280a90cc2197c573832b18da37220b3c9df0056059a172c02b13bd059e00f80a90892198401e85730ade1d84002857509ca01e4031865f15562b9c56887811a2231b46338b131886368c0b381f115d2293455f8325088603cc11d83e70d7a1b0c39f872f0d9a1b9c11181a505c9161628b850486573614192c005003e198401e84490ae61394054807900a62b9c63384f3149a2bac07981f902d601a60598d2b027500ae01e86631b5d001600f8661007a11242b984e50ade02a403c805300560cac2c289df000e122c56887811a220c940f8817901661ab4358873f0e761a643808069000a10322c2c40b0cc2007c01e856f0ae602a403c86390cbe19041a1861f160e169c40c81d50afe3304282858515a2380c578869f15d10cae015840b089202a400f807900a6198431f86390cc60cac4ef85c5091604fc3d787010e761ac405981f1034e1b4c688809d188629e42d782a910853446330819e865711242058ac10656120c00f8661007a15bc054865f19720d141598ae89973102c6d44ac18c7e18e432f831d1b4d1e062bf8aea865700ac205801f0cc200f4224857309ca01e4029832b01661ab4358873f0e761a64380840d079600141e88b1100d62b5c1548ab0865702a400f866103e236a41a2819f98862a02015c40b0cc2007c01e84490ade15cc054807900a618e4331864100562b0419a8819033e277c65d8b07065633040598cb90f022ba2660c19d0cc607c46b38a8106fe0efa65cc3d109ca014c358873b1ba52c1e35a86610ade15cc31c86630c822afc3c0c57f077e0dfc282419f866a3842015c40b089202a400f8079007a014c11c89df09162c1c09f87010e761ac405981f1005620645438a81010f0cdc37d402b8816112411c89df091601e401e8b0700a6007c09f87010e761ac4059819f034e07c437e873f0d46067433486610cbe198c21b8781096201fc01580870882202c62181e8827f122c2058661007a15cc2728053027e0f2c1e88b11013e1042588c6610cbe119a583c31d1b0a276e07589d19036032209fc48b027d256e331869312b51ebe192832f155102a600f803d0cc218e432f8663074a02a406580d301aa033436984b1072e1ebc24987e71ada310c5438a8514f2018463389d1071a290c549894186fa21f62e6890e8f5f007c05480d3019a1ebc06a86d309620e5c065803d08921f9c62987808fcf017c19a80c88f5f19846218a088f03102c330863f0c72197c33182390b8a310c5438a9314f2173416046d38cc221f2258c661188629ec0d18a0888732b3c0d18a24847318fc31c865f0f5d058e36386e30e1208e2054c16301510b8e1a181d482c7198432f86d3003d02a6054839703f6007c03c803d00a619840b184810ae613941a382e315fa018463384f314a62c1c079816b02761b0c39786e70872310c54383c515ae0cd467444af868637da21cca5309020ca401e8ab104760df41728ce10c0e0aa458789d115ad0b8e00f80a902c60d1c330803d090215bc1cb832903f601e432f8663090e10e422189410f021f9c4ed8ad90d8612bc258872f12ba0324373833505c60d4457149db86862c423f3c65f0cc61e0401e8481074a18e43f389d11976276c55c8c6706fa0e3448747e7874a00f431c87e713b12c4632f84af0c35274631f86390cbe0ce430f8ce90b810d1e330840b090632ec6218905150e0ce4703416381520ca40fd801f00f200f4029866101661abc35887410e761b1c37187090d82058c1a3823915fa319c24e8a530ae603cc27284f3027605ac583434782c602a4194807903f6014c05986b10e761b041d2801f139a2b644e8865f0686186c30f8347103237c256cc661007a27342b984e500a62c144ed84f301e604ec0b58b10868f0cd41a383ce93a3198400f803d139a15bc2b984e501520ca403c81fb00a602cc358873b0d82197c21e823b0efa276c4e88ab3158f12d430b4ab380a6169c66582a9055e2b7a4e8c33913a1276e5828c6714b51df60fd80790ef927464e6803d1c222c144e7c06119d1273624e84a11609058e054832900f207ec02980b30d5e1d0438486e30d8e058c11c89da8893124c00f4239872e0ca40fd80791c0a173422482e505c611a4006823905fe))) (q (q (ReplayFast.packedGroup 6 0x330a007c03d19a60002006c02b000327540d4800500f200f402986610cbe2b0400086b50d0e02cc35787410d8e1b8c384843d0f5e0ea400689df15ce31b457485cd1c46112c007801108d206b417081cd05fe0c0c50c80f181be0262006ca9d0d0e2b0403c86610cbe198c1cb894f036206bc00680f101e6073416f82ff06060c046b68a230d5619cc2e6894918ce2bf21d4c7af087a2b0403c805313aa06a400086b50d0e02cc35787410e121ab439f86a3000a198432f83a913be251c5748c53091e2a8450c43a98f5e10f4560807900a627540d480010d6a1a1c05986b10e761c0435787410e121b8c3638005007a198432f8663072e253c0d881af001e003407881cd05be0bfc18183011436288c33986030752104c2728572944728fc5128aa5009a059a50dc0790176124c24783a91c4a19cc0498a3f009a2a923d7c9d500021ad41e08abe887b2b0403c805313aa06a400086b50d0e02cc35787410dc61b1c32f8343087a1ebc24a861f095e169c5738deb15e11ebe1a1805f000a01e401e865f072e06c400682df060612540ea861f019224142d380df144612bc34f8a1a887b0d0c35a865f092a187c25785a7158637ac565402f88462b92000c02f158201e402980011b0a02cc356873f0d32275468f802f158201e402980011b0a02cc358873b0d821ebc55c843d19811ebe56080011b0a2754154807900a602cc356873f0d3233da017cac100f2014c0008d8501661ac439d86db0d5e1d0437186c70d5a1cfc34c89d5081600bc3d783971556277c15485af15e91ebe31c863f0b8a06a400280790cc2197c331894f036206bc4a6800d01e2073430182df147e2bec17f8303009e28940b3c0df012500be31c80010c7e102c2e28d8515822754002807900a6198432f8663005e2aac55f89df055216bc4d98ccb046a17fc09fc2fb05fe330a017c001158201e40298d8501661ac439d870113aa059c55c8aa7005e04fc660402f818e00ba0b3c005000218e431f840b0b8a2b0403c80531b0a02cc358873b0db6275432f866305522c0458381670c42330c17f868105f60dd411a827e82cf18e431f840b0b8a0014330865f02ce16bc57f87ae82cf01e402980b30d621cec360870113aa059c58b8a7716312c1e20586610cc62b3c6c185af07622532580c001158201e40298d8501661abc3a0870913aa197c33180c709262c0458382fc96032b3c6df83a880032b044ea81a900f2014c0008b011c0602cc356873f0d32346c68fcae715560aa42118dc315c9346e03c805301661abc3a086e30d8e27540028397036206bc00681cd05be0bfc18183011a3615a602980b30d621cec36d8568960312540d4803d16022c4c55f4b01958212544ea81a906462c02560c1fb03e234443c84001800206a470189d5000a01e402980b30d5e1d0436386e315822aac1cb81b1035e00340e682df05fe0c0c1808d1b941e34a454a4ac18d621cec36d80530552331c57a83750b5a1a0457840ab870e1a02000c40b13aa12540558ac1157e07ec0004b07846a2c1a450c49103a62aec2e682ad10d1074e19e81d28d97001c554809d15c6198431f86390cce197c331840b0b5e17144d9894d10ce0a8c36582d70b9a0b7456b88a118a60c5a365cabb067a1b2a4eac1a913a93466330865f1a4933de0358003160d33063398ab4960f01e402980b30d621cec36d8005055209fc1ba86809603000401e8b1295ff17fc4d94ad995a22b8c3398adc800301e402980b30d621cec36d86af0e821b1c356873f0d3200145538abf055201ac000800303620e9c13f49b595ba13b452547af8cc2197c4db860313691a6e3d789de835300f40d4805f066a1a6c2408a0a8d3706a419a803d0d3607ec6608cf910321e4234dc1a9066a00f433183bb0d3606a419a86b500be001401e8a0b153b124c24a89d713b619cc4a449db89222b9a4ebc49509222c124e7c49115851a6e0d48335139e198c34d49cf83520cd44e7805f007a282a4e7c1a90d6a01e402989cf092a28bc05989d709262bba4ebc6af0e821c2424a81a90d6a124c1d449cf83520cd435a800500f200f40298495145e02cc35787410e12273c55f89df0df6251c57449cf8ce6277a4cac5730b0a15ba4a4c6610cbe198c5808ac9162e31b41cb8d8b16150ea60028079162e2b241d48b0b128f0f44711479b8cc2197c3cd48a38cc2198c4a48563128d1e6e4ca860308211e460fd81fd15dd10fe01e83370cc60efc1ba8cf900a60ab413f8cc7046e10fa366c663066e1a6e01e83ba835300f467b81a88aff1e6c0594575864e331a0d4c1a913ad088e4ef8aab0cc218fc31c865f0cc6102c2d785c50f2226cc4a680c90bfe0ccc4da8abf06b20b7445041a9800a00f431c8223090206a44e7872d05671984240803d0ade197c1598cba8353198432f85751bd22c5c24584871b6606a22bac4810ec1088e0fd8079007a014c34d8493139e361405986b10e761c043608167027e10f434d849303f601e4029803d000a273c6c280b30d621cec38086c102ce04fc356873f0d9a1a64330856f0aea18e4621857f04461cb6633838d0d01088e5428aff02f2088c30281cd03a22a743968a1a82cf198401e857309ca014c0b38ad88d37228c3b089db11461d846c280050cc2197c3318b07081631b434d8d19072e0eb44a74d1980c2) (ReplayFast.packedGroup 6 0x72a09ec1d300ca36140c38001020600f402986610cc606bc66281cb014a03b407b833305c215cc272835b075a17345588a53147608ec1be815f027a1b0c39786dd149e0a1a1d6ccc5158a29240ff80cc86b7014c52d8acf157207fc1be80630d861cbc36e8cc7055e2c62170c3330002001c0ea80cd054719cc17040cd8cc2198c01e81cb01ee03b466280010206014c03e84870b9a2a9c5198a4902be0df409c86c30e5e1acc05980d3019a29ec6808a1083ab000400386610cc600f40e580f701da33140298acf162e018c03d8de90d861cbc359835b016506be000803d14d629d421e8061066633a40d741d380ca061c000803d00a6198432f81d30ae613940ea843708c6119c234802307960f546548a6914ea356c018848b08260fa437e41d5830e198401e81d30ae613942b7840b00ca361431c864103aa33142c241d5881632ec000805314ea2984536843d0b5e0f446e5841314be1c1411b82a30e2e1b7c14041d380ca061c000803d0cc2197c0ea8467004632a40e941d580ca102c6c281870002040c01e8cbb03aa02941998ded00f60eb4225c6610cc600f40e580ed198a00040038a5b0d3a2ae41be8d7506b7034c066835a814b19a43308663014910f60008e26830f0004081803d018e10f435a81870896275a0c3c0c70182019435a843f198a1984331803d039600840c3863f0c72102c2dd443f8002040c01e8a750df636c221ec0010926031c081803d0cc2197c331843d13ae10fc0e5802105fa112e4e785cd0df6124457e443f892229aa21ec0c7007a1bec000800700ca36140638103007a198432f8663087a33140e5802101da03dc17e802b01a603346f6835b0b9a2a1c6808a1c887b120406380010206197c3318a7514c229b46d8807d1b96068c17e8a5f140a08d40668ce280571204000810300a600ac03d80b30d621cec36080630b9a2ac452983a91475018e0298a5b147e0ea455c402b8902031c029806300562a9c524807d06fa02cc6958d808877294c51d807b005a057c4374439871222221f3c1ff14b6294c1e7c5cd14910ea61be8d7e86b72a4c6808a2486632b3c2d78aa6856712640d7427b8002014c6e581a314be2814151868283ab00040e9ca75035f19cc53841ad89da2a8a0c3c63907120a7a065c32d154d02c62d68a72814b33b40e5801b01ee032406e80e703d9028e206868f0d31019624a8760801b000401e86610cbe198c533800d157d00ae000803d0cc2197c3318a6d158a00366a781ca800f07fc1018a57198a29c2002cac51b962a7a000c03d0cc2197c002800101960354006802b15e6314c35d806513be001c04e86cb155222845694065868a12544e8402b801a000406680d3014a028405180cb000a01e401e80530cc60cdc67c8087077e2a1c50483750346206c0648a7b0922125454289df128e1c2c39d86c10db610fc53c837f1ad6290a006c00101aa034c00680b1005600f4002800d0cc218fc31c865f035a017c19a86fb00ca277c5058ae90922276c2e68af10b7616a44d94065807a001400081ad066a1bec01580cb0cc2197c3318397129e1f9c24983ad007a0014000800d019606b433186610fce124c069863f0cce2a4c58b8065107e0b0c2cf894a80cb12442498001000a198433180650f9a061c25288a2835b00ac01e80050002033400680cb0cc218fc31c865f079e28644ef8aab18a62ba42e6879503521244064827b10d20d6c4db860119b906a655589df0cc218fc31c865f0b8a2b9c2d789b28057000406a800d01a600ac058c6d315b100ae00080cd001a034c21c84b101520f3c35a800f9b7e2b22006c4950ec2000406a800515a21a0401e84950ec2000406a800d15a20e5c33180050cc2032c3bd80c906862a22000c005007a06a400084810162003c01589df000e02740d7848b1af2074c65382a9035900ae015800e805f2b5c2428adc801f00040d480050cc2197c331800f005e37a40d781d5072e253c30382ba83ab00040178de90cc2197c6e48aef18da0aca017c00f0002120401e802f00be12bc1a181d506622b9c2418ae88663197c240861b007a075400286610cc60e5c482894f08760324259893c805f0ea400080af090200f402980630cc20cc41e78dff15562bbc57382a90ae6344462184fd09e61394526883901e60f9c35e873f0d32019c018802e879f00141a3ca890d010cc61d4800f0002120401e86610cbe120c244834715de0cc457443478002122424181a9000a0e5c1e786f3068d0f3e16b86610cce198c5858c53062e288418188908753000424081a9007a0ea41a183cf03aa120c56b43a983522b440008005007a18e41d48ad31a3212143968adc875300040d4848309122b5c3798adc801f00040d486610cbe003c6f481af13be122c24382e118860acc3688c6d078a2ba2170c6610cbe350215dcb171886073e1e28a92835f34bc571400f800206a401e800f157e06bc6c48437090a073c56441af891227743798ac8801f1204589400d96262aea000c1a9000a2754000800d13be001c04e869b001e0aec0d6c05300c6198431f86390cbe198c41f88690c060b742e685ff10ce2be463685c4801f06a4000800d000e1a6c04e89df13aa001403c819d007a014c330863f0c72197c00781d3154e0aa443486030bfe219c2e2840b1b12357443c80b3196e)) (q (ReplayFast.packedGroup 6 0x121424382ba80c7000408186b502f2014c356873f0d32018c2e681871465018e356873f0d32014c0c38a3e800700ac017800d000219846c2813f198a000c0ff81f5000e310c5214003801a00bc0158d85027e1984331803d039603dc21f8cc5000612c468c4003805e3614006802b027e331431c838d019a000c24389de800736e417f807d0cc2198c01e81cb01ee03b467681cd087e331402980b30d5a1ac439f873b0d461a64360806302d6000c6bb8a47146202140af8a0f00ce0c3c6cc400380fa014c05986b10e761b6c356873f0dda1a8c17f800102060aa41aa85fd0d02332c1428441000608dc1be8089148a0c3c501416b80a6292c51a83a9155103363308663007a072c07b80ed198a03341ad413f800200f453a843d14ca29b45358a6100fa121c09f81ff000e319c520413f85520354000810300a6197c33180b30d5a1ac439f873b0d321b6c0b58a4106fa15fc13f85fd046a04fa0b5c2a901aa000401e865f0cc605ac01080f505fa28a405c868b02ba05bc0ba8a5d1ae229ba0b5c0610002014c0b5860500ce297c0148031047e009c1e98a6882d700f4030805302ba054c1ba8da104fd00ae017800d0002040c01586b5087a331421f83e7087a1984331803d039603dc66288bb081632ec029816b035a10ec56241ad8cc2198c01e81cb01da331445d840b0002040c02986390c8201f40bc80b30d621cec36084930ae615bc27285050b020b6409d416b887a1984331803d039603dc0768cc5081632ec000810300a605ac03e80b30d621cec3608179035a173434e8aa3147d06b60298a33035a2b220bcc3cf14b505ae0298ac514a628ec585807b02be13b403440a795ae2aec2e68ae28057102c017800d000236140538cc50056001c2498468805700340178d85014e1984331803d039603dc07680210c72331421f840b0c8200ac4ca802f1b0a00340538cc5087e1984331803d0396008407680f70056102c65d8053057202cc358873b0d820fa4017800d1b0a029c66282b90cc2198c01e81cb01da10fc2058cbb02d605e46dc82ff03a90ae632086390816142431f85c500fa2c3c5298b0b013e13b43c741d58552102c31c863f0b8a014c2258cc30b5e1a4c1d3857e82f32b5c6ec8a4b136a01f46ba416b814e331421f86610cc600f40e5802101da03dc015840b1976014c1d68ded03aa2b5c03d823b013e28b2015c65f0cc6031c17e802a814f102c65d80010cc229d45368a6105c216bc03e800114ca0aa406a805306ee15fa017c001007a1984331849502f200bc02f8343095e29ac67681cb019203dc2c2402f82f212540068001007a1984331816b198a33b40e581cd003603dc341833f005e029c0ff81f5000e11a45258a271492290c2b984f3005a340452a8a0319e60c0c6a5402f801a12540bc816b198a00f4676843f0cc2198c0e5801b01ee1a0c19f80ed155a014c017857309ca0ae45538a4714622ac403d815f02761b0c39786b3057e02ca15cc4950cc200f4017856f0cbe2b1c24a8661007a00bc2b984e5001a05e40b58cc519da10fc33181cb003603dc341833f01da2ab402985a705720aa42b48af500f608ec36f8ab30e2e1b1415f8a5306fa050215fc639071a000408184430d010ae60068dd9149628d456f815f055e3382017c00d092a05e40b58cc5007a33b421f86610cc6072c00d80f70d060cfc5568053005e2aa45538d77148e28c455a807b02be0ae40598ab70d5a0afc675402f801a12540bc816b198a00f4676843f0cc2198c0e5801b01ee1a0c19f80ed00462ab401782a90ad21a1c24684b314a6129451d468794a2129451c448d8c7219042468420896708ec03d80530b4e2acc57a84850dbe295c51e871706fa057c350402f801a2b5c5698dd9149600bc03e8d75096613942104683807a03242c2c6690b0915a651984a5149112ce55d802f04762aca0b5caad000200f43308a6514da29ac53080d5055212cc2b984fd09e6290453781ff06fa05ac67044b3800200f45898a6300fa299406a800714e2350c2b44179892a00f433486610cc605e467681cb003603dc25983430192161607480df03d912ce24a840b02f23314234800d087e1984331803d039603dc5568cb9067e0eb456b84b19562294c51d82a9094b0df40af8ce088d3000401e86610c7219040ff81f5000e290c2b9856f0b02141221fc03d01a603546a38af2875b0f44241807d155a1984331803d039603dc0768cc500a602cc35686af0d621cfc3a0873b0d321a1436086db014a0eb41f4ca47146235cc55143ad8cc2198c01e81cb01ee03b466280530476004c0168a35144e0aa41be8cc6814b1984331803d039603dc6628abb146629240528aa682f3125400680010cc2197c5328a6d064601f40bc83430c3e169c539869f05c307d40038c4314b905e61e88483001a000453280d5007a198453082a905c215cc2b781790a2e29ba0bcc661007a15cc272800100a6103437e873f0d32310c036817914b90b860008a6100fa0c8c0038a7114ee29ca0e9c2a106ea0a5a0d7ce030d0e2aea0c3c02d1bb502960af868a801b0004081803d0cc2197c3318065014a299c4ef81cb004600342e6813d95062ba2006c0a5001a0ccc55f40a580ca00f40c3813d0d6a0cd4052843e827b061c000803d0cc2197c33181d3027a31b42338a6b0046) (ReplayFast.packedGroup 6 0x17144e98e27001e0e343318397005e2ac45298b0f013e0df4486402f93a601947138639001e0e341cb802f0c7218fc2e2805300c70de452340538cbe198c1be8a5114b605e4160402f8c7218fc2e2865f0cc6243c48685cd15720c94582401f8002197c33189ed13ca25044ff400f801e0194713806b003e10a4029401f80a6038c33086390c82018c00f802f188613fa031c6390c7e171402980e300ba19a4330865f0cc6018c5748aab15ce277c11185af0b9a14d44ac8aef019206942b78815059607a40f384a90302025c1ab807480c718e431f85c50cc20e5c0318ab115fa2c3c2d7867312b62c2c25a856e80c70e5c31c863f0b8a198432f866300c615bc03685cd12b2358c6af406d8c7218fc2e286610cbe198c55c8b05163216b44a68959088212a449f4063872e018c2e686730619018e31c863f0b8a2c1458b853500c501ae00780650926124403582db15d101ae0358aef162e0e5c2e6830c80d718e431f85c50a6a2a7403181a90b9a277a031c6610cc60e5c339832b1299014e00086610c7e18e432f866313da27cc4fb89ff072e17344a78c4718ce171416089f4805f061428b8230803f061402e801e801f19840078c4314c62b1455f8ac9005b14d41a3400f958a00b45678487154e015c00089ef01c601740068d050cd2198453d800f005e02cc0678a11007e03246df8ac90ade12a404b809506ae079c01ec18100e900be5678487154e015c33086b10e761c046838c670ae62b0c27283d10662104a007cacf0926003a016c00113de038c02e833901922b145318abf0c7212845648535015500360068329064e2aaa006c0cb157d000e6cd86188003198c01e800319e2000c01e86610cbe198c0168cd50006000401e8663001a342c531400d80c600045328a610552197c330802d18da29ac21b800d015e02840568053005e277c6ad8d1715e900b6001803d0cc2197c331806b039600846a4806b007a331403180030002040c01789df014e01b46808cfb102e00b42e68303143900b63308663007a072c0768ced039a000c6738cc500c600340508a33014a2924016815f103d01b600680010206363c2e68d9080d7000c01e86631a16000c01e86631b5e10f2031c00d015e02840568003000200f431c8663066e33e403683bf071633145308a5d03ee29c46338a6b0056277c21e85af04f500ae2508238801b000c0068063005600f46814063800600f40358087087d00ae006803d0cc2197c331802b0396008c23380c700c500ae006806d0cbe198463680030002014c31f863914c229ac53282a9064200ac4ef809d0b8a122c2d78de10ebe361a036c003000200f402986390cc60cdc67c83bf06ea0e2c6628a6114ba0ab40bb806d0d321cfc36b8ca5064e0cbc53181a114e90036001803d0cc633c40018639001a01ac662843f07163752035c0d501a6000c000891b14b90036001803d0c72198c006831d077e01ac662838a80d700045308321065e29940328a74801b00340008103005e181c4ef402f8cc600f46d78002801b000c031833d001a01ec03e8ac4801b0004081800d000600bc031833d068a029c4ef805301661ab439f8699014a173465f8ab080c7198c01e83bb000500be0068003000229945368a61005e121c172402f85520004536807d000600f402986630166361c358843d14c61cec1a286db1ac20efa006c6cd0007000401e86610cbe198c0018a670396008c09e80010006146453386610cc600f40e580f7146e057c076801b0042003421f8db7020601f40178aab0d6a2afc0d785cd13be0d0c0338063040207cc0cf8aee80c7014c03180b280cf120424184af15cd018e02986ad0d621cfc39d86990d82019c0e98138805f00040018519005e08040f980319a222bba017c00d00062b44000851914ce1984331803d039603dc51b815f087e1a2c34c873f0d7a1ab4190807d01da014c059813b09021214272857315dd000e0068001007a198432f800318da00bc02f86b5035e0b8c01881f5000e12642b78469198a160c52e40318cbe19846368437000200f433180310e0629ac0e5802308ce126415140318cbe198401e86630062018c000803d00a619845328a411a0a29d406a848b01661ac439d870100d62c441e5840d09ca13b42b98a708063000401e8053198a29946828a7501aa122c05986ad0d621cfc39d86990e0201ac588802307960f545348031056901ae00082b314e900be32f8661000631b40068001007a014c01780a1015e001c24c8573162211a427283cb07aa33145348a6514d6298401882a9014601aa017c00d155a197c330800318da10dc000803d0cc600bc68c8a6b155e035466281cb055203dc343402f801a000c32f8661007a198c01780638396008c541402f955a00ac21b800100a629d45328a611ab6122c06a82a919b6345c00482808057197c3308c6d000200f4029849b03422c4401183d5195229a45328a6b14c2298c01880d5055201ac34c873f0dae02c457a40038002040c01780030d6a10f466283e7005e000c35a843d0cc2198c01e81cb01ee003421f8cc50002040c05388bb0056014c031870314a628ec562802d02be01ec06680b31bd22c2c62183c50da10336029885c80c700bc00186b5087a1984331803d039603dc006843f198a000408180a71176014c03e80630166))))) (q (q (q (q (ReplayFast.packedGroup 6 0x328c56180d70159004e32f8343092a186c30f80e50d6a017c009807f007e032410c80930d0214d401782828127017c148814700e9020600386b500be000431f86390cce197c19a8065010227cc5748abf13be0b1c2e6842915ce16ec57882990b5208f42cf89ba8103019400383350d6a017c000863f0c72199c331808113ee2b1458782c7072e10a457e85bb161a0a642d4823d0b3e254a040c0650102001c19a805f0cc218e432080b10852032c0498433096a0292066c41d0a09032e07182c7066a0daa058c6b5145e000431f86670cbe198c4ff89ef090e17341cb81630e821bfc39580b113ea108c2ce89548163121c00083d10162188430585a913f902c6331865f0efe2574300840e815b01641e88d508103001c35a8d0500be000433086390cbe19043c880ad13e62ba455f8a8115de0b1c07184850a6a01944ef8a2f0b9a1e4c0408ae7128e1c2c384873b0e821c0435780b3019e2864348803f00ea062457584ff09ce1e6a057c3c3150d02b60328dfb0ce602ae1e18a928053127c25740078052001c36a40298cc200a457480ab18862bbc31c83870a6a2aac00089f30cc219942198659124e0dec1c88a4d030a1fa2055c029000e36aa052c56b042a141200fc3ab003d0286050893481470004015406d8b9a073a035c6b715ad00a60038d09000e01ac1e08661188600a2035c3c1000e3512016c42f08fd00a60168adc802719a4333831703d2003c1cb8013005214d4017c3c5151900a6330866311220f141818a08802719843318a7d142a2b740e8853510110036000800d13e1003e6f38aba801b0f144f440078cbe198c00380c303de003c5338a6d14c201f402b832d00ca389c53a8dcb03460be42438a5f140a0bfc01a8013001a033c3398908802700044f3846b085e29a2007c00f0102004a007c013000231940328d850026001c3348639005e0e34014820b001e372c0d181e9085201e400086610cbe27b44f289ff13d227ac4f0805706fa121c01a81d1019e200c4de84410ffd003e31c802f071a01940098429001d00c62e68d0e805301940148012805f01940098007042a00a6214802e800b197c3318ac5000a0be4152835f1a71007e330865f0cc6243c48384411201004e03c800703de03144d282391976361400f8ae91556277c57386cf07a216bc0148a4d01e600c42e68abf0152372c54d803500261a143a086af0dfe02cc67a80cf1c1100c60148a4d0c720e3455580c50472277c57385af0c7e171432f893280532aac062823913be2b9c2d786390c7e17143348661026a081c4ce8a810a6a06a42e68abf0152068c0e881e91019007e31c8007018a08e431f85c50cc6007c5588b0f013e01b40628239161e0854672401f800e031411c8d850c7218fc2e28cbb134a01e40f780c30cd2197c33180a3071a01ac10580a5003e0b5c6e581a305f20bf40f482ff046a00c40558aaf148e29e42248a9507a203cc0e88035019e004c014808481570df45288a43148a280c2d780cf14b20a9466540318062357c6b180318cc2198c4868923034a200200fc6390c7e171432f8663003e00c45578aa7156e0e5c2e68348814b18e431f85c50cd219843318ab914b62c141be8b190b5a24344918707034a068c0f4880080d718e4051838d000e031411c806a814718e40038215070e2c0c340406d871a294c1be805387562432018c37d00a60e5c524401f8cbe198c4e9839710f9003e00089ef072e007a003c0070cc6197c19982fd003a000400789e701c603240328a7514ce19cc2498a70801f198c003865f06660bf400e809d000e0b5c03680a91b962a6c01a8aab00ae01946e489df15d201e46c286630cbe0ccc17e823515ce0f442d7800f149a03cc0fc80130d0a1d0435786ff016633d40678030801f00044f980070cc6197c19982fd003a024c007406d8cc6001c32f833305fa007404e806c8143180c49c409d81d61244064406d8cc6001c32f833305fa0074049806505b6019431c806d071a01ae04e806b0d01027631c863f0b8a198404e8ab9155e2ad455b85350b52248a04ec6410c7214243308b03124624646b1869d160901b633180070cbe0ccc17e801d00da024e075808789260322036c0650cc6001c32f833305fa003c017c00113fe00ae33989fa80531a24353400f8042007431c8641070e054c0ad818909fd00364538088800f18fc31c865f0cc600340038e2703f607e43c88ae915562afc4ef8a4d18ce17342e28ae7035216bc0d38958800f00a453381ff000e003c520402983f607e43c88a4d001f319c015400d801a341431c800f071a019471389d3005e00a45748aab13be29342e6837b00d90206000842913e501b6079823b00ae102c330865f124a182424e857309ca0504361872f0dba0a1c2d58af0805318e41c6800d0cc2197c331839700522ac45298b0f00ae08ec079837d121e19cc3018b0b050e12742b986df09ca1c5c3628140805318e41c6800d08160e5c00f80e30052018e1bb806280d714d4490837d156900a61cb86610cbe198c3b98907121e110c29a81790b9a11140798ab9162e273411d857309ca1df40a086c30d821cbc39d868d0dce1b2400982df035600a404082ff039a024c512402f93a6019431c800f071a18fc32f85c5005e2ba45558ae713be29342d785cd126500be31c80650c7e) (ReplayFast.packedGroup 6 0x1740ad408180ba055a03fc05d02a901d632f85de80db197c2f1406b8cbe176a033c663073d0196330854a801f10dc007406380be30d2000c00113ed011600089f0807b00044f74039800227a201ac00113c100ce00089f280630d146d2402d8b2e009a015c67f0ce100a602e8207030a054a00fc51b0c921952009c0610841003e0018663076e000c19b8dac800f010c6374005808200f2001c003000a34245744005800e067431c8cc507120ee400180010cc2198c03e801f040a340467681cb039a075c010801b000a14644f98ad1143228dc02a80e101a200cc00786b5157e173418189df010a0d0c01480670d4e032414f8ae70e7612842d3870119ea2bba007c007003e08146808005143233b40eb8a370066067428c805500062b443308663039600840e6807d0c7233141c4863f0cca199c32f8aab06f60a9c0078abf05fa0cfc4ef86370b7a2bc431180a0801f0c840688cc7060627e2002c007198a000c00f82051a0218e41c4802b000a003c009402b8782292a00fc0031b56000c1e08d44801f19a4333802c800b01f41028ced03ae07346808cc5000219844f889e51afa27844f1832300aa07fc0198005010a1a943a086af0166121462189fa800b000417f83031b7227ba001c007033a000c00782a111260b1c002400f8006017c0038cc50cc218e4331800f040a072c0108438801f000c35a805f000e33140ce86390cce0e2468e83b90e22222418c8005002e36d46c684330329001600186b50009003601184088007001c662819d0002198431c8663071a000c1028d0119da072c0eb8021001e003400f851913e62aac50c8abf059236ec1b88cb106f6220a00fc6610cc608140e58021001e34040ce83b9198a19a4333800500ca310c217847f003e0b6a007c65f0cc620aa006c007000606746628639071a0ee4007800d15d1003e3308663040a072c00a802119da075c680819d07723314334863f0c72199c1b8800500c60194621842f0852167423f85bd1bda09cc00f8cb1153e2c3c50e809f060a2232002c00113ee27bc2e6806513fd000e0038cc5001e067431c838d07720004002851913e62ba45558a8103e601f401582a105922a6c5788237001a0b5c6dc833301520d7c06780031b0a277c6e485ab199500ae00089f30056038c02d8a811556067428c8cc50c720e3433486610cca197c33180750062068c19982fd004232a40e4821103da2bbc0c68aeb0cb2161c1bd8577125100c60ce8cc50c720e341dc800d957e173403289de800b001c6628639071a19a4330865f0cc60034015800505920dbc01881a306660bf401081c9006a07b2018c007198a18e41c6800d00ca00c201ac0730cd21904217812f0866136a018c19d0772331431c8641085210cc28280af0cc2007c254856b1bda17340554005800e331431c838d001a038c01882d706660dac25580048063001c6628639071a003402d80e3005601d4032863f0c8200c4124842f085210cc0ca83e501ee009a018c00d01c606741dc8cc5006212ac01a402b808200aa01ac01f015d00c6330866306d600c40618dc4805719a433086631089007e0bc802b003d00c6334836b06da030c18881ed19d900ae1be8aa70b9a2ae2001c65f00050016002827900270de400f40059562159c0028b0c801f015402b8a46801b06741dc80010cbe198c4fb806513fe17344f7833305fa008465482110055001e00686d5001a001c35a80651c4d003600386b500021984333800d002627cc5748abf00622b4400782c515360c541b78301110a14d440c8aee801f004c003800d00621ad455f8ae9000227cc02f8639008a0e2401a89df0b9a003a01acad1000227cc07086b5157e017c3338343052e005c11e807515360c5440c815d06020ac43d38aee806300044f980e10d6a017c31c86650cce0b1c01a806b15360c6401f8075031e19641b78af1056e20b2009c00d0cc218e433280310072195c6848c43072e0f0456e85350025011662e82cb1a6100e600386b500620f0455d403183f6003400386b51a0a017c31c866701ce01945178039008a0b1c01a806b05fe0c6401f8d3100ea05741c48889046a34b4372873b0d8201b40188a531bde015469b406d83f6296c02a8a8e80d70b1c0738cd0808b000433089ff1886028a01cc00d01ce001c35a805f0002198431c866313de0b1c01a8a97008a00fc6988075149205740c5805501e634fc69b836f071228cc35e80390e7e22bc45986b9034a0412022c007001a000435a89ef006a0b1c07383350cce0c641b14035858e017c31c80430e2234c41c440138cc2198c4a8400f93be2b4400089f30c7e18e433286670cbe10a431b8af10b762b9c31189c4801b00340408daa801b020403580070102004c007800d0d6a10cc31c86650caa0e5c4af806d014d00be11e8270801f1ad40074013800e020400681fb0d6a06bc682805f0cce197c1a18029092a186c30f86210b4e004c0178397008a01fc15082c5062a024c05280ad006a02c453e80d1141102c606b80cf142902b60728cee814b120c4ec409380b21e0201ac0b30d5a1cfc351809314fa2a6450a81d1006a0c140424093860e330a022c6690cc2199c32f8663008200fc16580451b2a11fc404880b0882201a03fc0e50cc218e43208075086612d42b5856f02921412017cabb14f6)) (q (ReplayFast.packedGroup 6 0x1d1a357c6af0d6a025a15dc46308c200941f082bb05f51ad600b80190d670bdc06384608d63123c23046af817202ec17b802508c11ab601280b08d5706ec34446a78a5e1972352c51109b50cae292832a8d47147428046a1847a02ba34fc64f07151a762c585e70b3d1a6e0218dc08c230b0c3084235812608d40cd46998942085c2b746938aa61372348c64f0b1216ea29fc0ff0a7d0a8e06c82a28d1b010407a818102551a2e11f82708d1312fc0544687842204ca342c645034618662ca80268c2f090c63d4541893215042b743218bd2165c22a806a855708f405841fd8c2e031c30c41878a1a26020afc07900b2139c0fe8695046d00460ec80948017167432184e0801316b4155832101ae00240af800b0022061a341c06100ba190c31d85088ce716242cf45c38c8618ec28245bf8b8618ec2df405583f2015232cc5ed0b39030606080bd00c201742b886590add0a6e14d865b053619cc3258647017e02f402f805d0cba19ec1de86830ef2151e1d785468ce7030405e806100ba15c42b786490cb31314282416d82da2c8a319c1651635159e591816116390abe0bb817302d22d3a14dc6870cf6196429280bd0182146c2b8868500c2017c02d863505361e1c339863105a61a242b3827d0c660aba344c15d017a02d41184687817a030428d85710a4a1a0c14d87868d0b017c02e805b167205a45bc4683818202fc030805f0b4e1874340c67318062ff42d48c048ce719cc61585ab185919ce2d685af1861196629786588537030405f806100be191c32b85c10b8619ec14d46598c6a1d443aa850b075e067e33c819f0e9918d602f805d0c960e2a319c2210eed0abe02f805b177a2ccc1578bde8c4716242e045678eb61d7406080bf017a017c02e86570c961d641de8571075e159a0c3c321030d182e09781290aae136a304c6150b2216ea303c4750c0b0f5422f453f8a7e072a09cc1ff01de058409c45e3898e17861f1864482ff05fc03f45df872620b22eac49b0baa0f8c23045dd8de204fc29c45db827a1c4a2e6c4bd0b8b194432241cd839a10d22c2c525193d160e10480688b030fa42ba457f8b1216722bbc65109fd15d62b085368ae70fbc1ff8026801b005400645698096026a2b3c5630a8d152e03982d48a932e5c1bb8b7a8a8f2e4c1bd8bf28a8b2d5c0bb8b208a5314a432a45438a4e1372295c0730a3a107421a451980e60662279c64d019912ce2a9850f05bd12c62208536895f17c418b44a5827a1bba246c4c50145121e19d824301591206123864488f7191412383a2865b15c405b84ba81e703ac25d405581e60152101c32d0406355a234c0e704160322226c023084230dc095444b81c211260218cfe888f1054013443f80ba10fa222c4c50575110e36c8538887f0184280443d973a2e7c2d58b74887716dc0584069867a032202ac05500d110e602880268843164c209c64f0c89104605d80b90c35103e24585a902d5103610680fb01090d9e19a82c706cd102e2e882d7874a0b5c03343e98e2604f41b6c5ff0b9d0d961b680b906c90f9e295858687bb0cdc1df43cf8e8a19d21bcc37916ed0ee62b18dbd075b15ec1d4c1410e990e7e1d78678871b154c26d43838c960df633d865686eb1314054413381ee070a096c133002a04b21b0c58b07f616721adc4db06b3190c2ce4355897e327a1a4c33d07790d1e25f84da86631794338432f81be12ea195c4db0c7a1952192c67b0ce10c8e06f80968623153425f84dc861b06ec1d14307897e1382182c14b0603194428442f98ca20e22172c3fb05c712f426f42e187f6138a16fc4bd09b90b6e29084da85b310042d142cb84ce0dba160c55105750afe38d8578857706ec05442b987f631e215bc58f0b1a009a15ac4bf01410ace1ac8360856309841b742ad85de02ca154c23f05ed056619e839d1b99002602b87051a9a335c6ab800902b10a9e00a826c854b153c0514087841603a404340898b2201aa01bc0d108d600dc04442a3807e025214fc20d01f6070a14ec5f708fd0a6e2c8861a82730de409c429998d208ba14bc207046100b62cc802c850f0f7c1ee8644850b085404f428386720da42f7862f0ce10a062f480a684ff005467f427b8b16167213cc6350c6619c2124c5550ce1080610b82008477187430d8591014d08e628884bd193d08de1e68162846b03d4042403184260174018422387061912100c34518b507de2f280a683c7037c0f1847b01290756120827083a70d1430e41cf821e093c01341cd8922004a0d8c213035f03d404f41ad87f216720d5c5e90ce106a606f8820834f17ac18b41a387b20f5c32241a18cf619720c5c0e10316010467f419f828215e20c7c07f031319441c3418780ae332a0bcc11b189505d63318c72813b018404e408980ee02220b7c079036105ae02c840e82c70164206415f80b2104a0adc0590821056602b82808273015409c407d80fa111a0abc07d0899001602e800482ab1cf439041538e861baa0a4c6f90ded050638f871c827f1c7c38a413d8e721ca209dc0570ae904162ab8c868207016c69840d58c8e3262069c6491935032e02f82968167197c2ee40b180be0a7a057c05f053502b602f82988157017c14e40a98cc21512053c65f0bc102963308546814719842a440a18cc2150a04fc05d02a5024e02e8158810b) (ReplayFast.packedGroup 6 0x6dc1b68405048e21743cb880c848f17cc1fc859d0b1e1634123876a86db06dc1b681db13010db60ed88c903b6198c44482b10f0a225c4b0884d102a2114220897f06da17fc1a686270b8e25f43c0856512da007c233c66b10f106de2c083f90f2610142f9876d0f4e16742d281b70366163423388150ed21a0c14d458183b61b0c42e89670f1211042c08845131d1b0e2b081db05361f3c45f86df088219ec3618b09003e15aa3e7cc8b056221143e788470fd6214a3e7c5610f9e1fac44d4845911220542f688450cb2224c2cf489b86ca226a3e7c3930f9d226e44d89650696110456d8ad5114312642314893836e373a43cc6470c8a132443c489184c21682446c4c70c8920362f9880d036e222440a859d0b3e0fcc61e46df917e231c46784410dbd22160ba836e848f17cc12380670746083c0db836f0ed3095c61e8635004e1da44424889824209ac1b9487d8ac61b8a3d7c1bb0aa221f2046c08d0f2a0d240dd885d0c961eba442c067017e0ef21a4c3a306920e823c5c29b0ac61e2a097c017004204ba441c3ff0b4121f62668761002e04ba3d7c7af101921e62c4857f0b3e15cc20e823d0b8121be3248c9290d319ec00f41ad8be606b21e7c3cf0e610db6399872706d9219e24c8460811b06ec2a8808d014921760ed88d29073162441c48458bda203241fc5890b4120e620e86f09043193c410482b8bda19ca410c41d0b81207e0f381eb01b6025a406c80d02ea167a40dc5890825206613185a4902b163c2c68808880b15642f98019011e10143ff4467836e06cc0dd858f0b1a31842338808901b163c3b0412f825e1c0a405c4930ae11e3e24c8570848f091c3b4c76910111dbe02e805b032d1db6255867e83b70fec0ed476b8ed620223b2c5fd0ba11aae3e083911171076e2ab81db097e1aac0dd84db01461e5424c85110ae11b9e2e085bb051e186a1acc12506e10cae335859c83b7076c2ab85250656136c33583588d07158c2b088d483b7155c35281da88cf15bc34141db88ce1d9409281db0dcd1da605f82f68ecb155c27084c30982190c23381db0b421b9c12b826b187a318405a84ba8e07201c1d0820903cd1b9e47e88e51186110437344678f1e076e2b585570bda1d640ed859d0c86163c2c684e108ca04440918125004e318405f87690eca1dbc3b5876d0c3e15843018441185d076e2f6855703b61c0c23a82d904ae09ac092817508ce1382404c027036e1d8228fcc6d08c6147c284480783ce07ac06d82309007272c1a888aa900317cc2ce47ff950611fa3f5c4410b011a9625e86a4857f157c15f8c328817180c20586768fd3155c08c852709c516f632782910b1216f23e6c4410e81076e2f681da8f5f19ac32b479f8c96149432d41db8aae11fc3d381db0f3d1e9e0ba85a48f3f17cc005479b87f61d622a0c4990a8215bc3cac21707411bbe2f986ee8f2717cc39f4791874a1cba3c7c6630be6156401547878be610042ce478187d214da397c64b0e5d1dfe2978c548efb192432d430d8c0218a2046c551061a0aec2f9808c8ef70f54232470387c62a0a358c5610e0511d623a86b10cf6149432e4779897e1612397c72f00cd1dce2b28561133d1d861d18c7107411d7e06387068ebb15944cc475b8b1e09442cf46b189561ac23acc5ed0afd1ac647985ed0d611d462c782550b3d1d1e2a684bf00a2013427046af8c061abc66686768e87198c32586448e831abc666873c8d8717b4361473f8cc630ea39ec6030ce91cae148872a8d871b0c541473b8c921912360c48f08c511d636085ed1195089e2b18674811b153c38d845103760c34054864302ea0e842d1833d08ea101417b81e9011a00742c1408d811a07a411381ea8d8312ac36047398c9a107427f472f8c2e0e1a396c21f043a1eea360c6b1119517861f085e08d67192c32b46b18d861ac2357c6030b9d0aee35986af0c2e0aec0dd844503d2031c06280a903d60e8431e817f0d811cae3278386839f073c17b46b38042008c359472980920252390c35f04ba0c5238fc0df01291c761f1859a8e3713340e080a88e2f20b41c788b88e2b019c10781c488cf0f8407f8c6108cd1c4e2aa846d091e136c26084bf08cd1c4633186708e13087c10e87ea8e0f03141de47038ac62642094c0f70251147e062809e857f147c15f4701803209ca37ec4c7004d1b9e47f86e711d51bee10483a0844f089c09746f981d207a237bc35f05991b0e1f183d50b39073e19981ce848f091c36146df918e1b7c46746f38992009a378c64d0b751bbe1fc857e8ddb09742cf46eb841a03ec0e246e78b022392372c25d0b491b8e30086748dbf23442c088c88daf1b5c4c546dd81d60daa36dc3b507110c2e169830b05a11b6632385ba8daf18044c346d58bfe180c4c446d38ac2158c4b546d18bfe180c47b46cf89921912366c56513351b2e07a838a860313240a883008d9308d40cc46c7803a02fc17e46c58756255a361c23f0b3d1b061c583bc84d309a42d146bd8c0219da35dc205019106460ca843103211ae6110879e839f0cfc31b410784be073a01dc03b020d057e244815e8407015c101432d89260cb216dc55305b51aae2a686aa8d370b1434d4541842215020bfc20702fd0d9e071836688770d0c21d44458aa2111235bc67d18a114fe108853e83c7011c0f146b58676))) (q (q (ReplayFast.packedGroup 6 0x5940bb817b164d07d60fa8b5a8d271484349488d8422070a319c17104360abc319429780f601e45a4426d808609cc13685f50b390386070829686770854620424384860cec065480781ea1f2404f41e7900e081c0f3420d81f60832444c04118d5221e0708230910b125c1ed80128f43088410f87a090f30ce449d8c4890c703d4040485d823e0dca428c05104e9211e013810b06e11cce2c9841f0b811abe3578732908b047c29384de907b19842a88324905f117405048178992141240ac06305990cbe239832e901b0bc4173801c8f2f08140e1478d858a08f40654237891208da3bbc33b01911bb62f5858b0dd90d862f383608d13153434447758b220ab23b3c77500c2158c3b3477585361dc21e4c55707911d5629383108ea7158c3a9443f87f6196205fc5630ee901863cb877700be017405f829b0aba10fc3c6806116ea139c5bb852f102e1d523bbc6350eee0a6c2ae843f0f1a02fc030805f09da13a409b881517f502fe406837b017d10fe28d843e817f0a6c2ae80bf017a018402e88170eaa18d43bb882f0a5e1a8c3c683bd09ce0ebc5c8482f8c6a1ddc05f80bd00c201741bb83bd171d205e31a83910eed20562978754855b17ac156480d8c6a1dda404c3fb0afd1f962db86bc8fc70dc4139429d81220a72372c5f50dc90b662f982d8837315440dc47518bea1d421a3c54d068d05fe07a817e8887192c221444d804a113202ac07900a91f7e2ce875b0ae51f7629186928fb309641b74469867211a23e7c073029614740cb47c38186031430d47b382a2170a3d7c15107151e9e31e810081b3036404b43f58b1a0fd42ce46758cea30341e38bd28f2718ec1c4479187561f0a3c7c21707751e2e32785c08c27183430982fc8f0b08140e546a98ee61aa44d54783898e0f923c0c14502011db6328888c8d9f0e8410483488d5f08f40a9403d88821aba01ac045007a00d229cc64d0d9d0d8e08b8230837306e429c433386660ce4059433786660bd2106c20d00fd0c0e386833706c500f66648817060600f23b5c20d01f6027a153c021054d1da658880028e9f0f8422f45c587160e1c109807e86db171433e836c8e93045c0cb47418c76170c645837109fe0854087809e8e67052c0a9873185f21cbe1a080ac870b1e3c051418f831e0e12393c551099a06e4393886701451c9e2a88575015211840dc8c608e1f0ebc4174703871603f432246df917a0b7447e46d3814e183c17a46c3821e009a0d4c04b035113de10a819889e313dc27886448d7b0d0c05646a98ac6265a314c6d30c5119f632886ce8cf30eac354467587820f0c5e3462992da15944b840a5814a1f8c2b287de8c4f189c1e083c717a9189e60783c31791186632986448bbf177c1c783910f65177e3e583931079030606089168bb70ebc1d58910836b06d405145b181f219122c0c20b0ae10a762ac829c8aeb1544050454387561af229cc4cd015114b6282828509fd14a62ef87c08a3f02e405b83bc89df0cdc1de447b85060dba23ac4c70bc60f92160c2c10ce90676323819c888b12a400e44438cfa14b432a44058c96067633e8528803f08fc646401d803a007c0ce88f2879304642a1439f9142147a184c64d0c8a0b5e2c986188517165414585c085831c3c277419d86b2067215dc51105bd0a0e127825f004d092e32782910b26105c2e0419d803e00744c241538ca232520a4c4c7084104fe039843481830e443ed401d803a007c4bd801d003e0d64473408f8aca110c33c4087875a19e200ec86f003a007c043856b011e030435888c111de11043f58b0908ea23c2060c01f003a021c2b5808f0d62030409f8359130504fe33184410e8215d4584813f08ca0f841f1874d0c8a1d0c1cf8647125503061ac8962811f238c1ac8972810f21bc043819d0cc61564047801d003e1ac406089af1342349c09f874d073e19e43c8892e8183007c00e8087033a03046458149003e1ac446c8d27027e1d3433a85ff11dd052600f88e281831ac40608539027e1d341cf86750cf217fc1d2872f12590306358889f0fca26b411085ff0cea1d243a7815302920304471412f8c960416297865a81830d441e482d704960c22043c087191600742b586630ab2023c00f86b10ab2221c47888ef06a217fc56d8b151196041414140a58ac2158c3ee40878ab2021c0ba836f025d023e2f78324810f1564381801d0ec2009401084cf09a2114200ec08f0aa206ec3b083a30742005c00e833d010e15440dd82bb0149023e2a881bb0cc61014297808f0582192422284c501820a94229847b10110b0616084050a5e114631e865a811f045404781ea880b15440dd840508a204be2c2812e88a312fc3d742c183760a9416084510f2a15c22b7c27d0b6112761fb87e8825f04bc3b0446789462bda205c5db0b9d092e125836e83b7213c1c987d6811b140c282849d0add021e191808703d1007e205801f0376076c046440b803e10160dd8884879f03ac063836886db131c61e434d872220d2123c0c5097506de263841507c9007e00f81b703b6233a0dbc2b11916076c42883930fb1007e0db801f11c2322c15887e30726218a00fc1b703b625e40ed88c703b6091c33d8845003e1e2a123c8890562198c4258783112a25dc1a688150bfe18a43998731079e1c9c3a286d30816007c2338974836f) (ReplayFast.packedGroup 6 0x1fc424d82ac83e717ac2cc82ed016507c60f881f903e607fc5d541f183ea07c40fd8b6483eb07d45ab48f782d2058458f48d796a205cc59242778d6a09dc1c3488f871e223c35988ac8d0f159446b44698b2e1664403404180b60104234453f8a7e1a1c29e84dc863f139c2748b8e85b30c7c32182d891eb162c21f489b8a4e226a477c52706a9228e1fc827a8557052c15545dd8936117a1cdc5dd0735096e45183410d4d0936126825b004d23a63288ccf05f10e3625e838c91bb210c18948b790520e4c3de44f589ea0a7c1ba42118422028a444c3b11b79201e086811d004d033632680cc82b712240ad42a588a60a92390c0210e411e562938904858f0cd4163401f861e007a363c0430d8d1dde0758794806b33ec01a432f830222220c2c181100d03860c280e085cb123c197405f80be1dda15ac51105c90a5e2a682b484f7179c13d407780ee0a5a393c65f0c7218fc0fe85c1093e1984636889500051b4e2f286d28e430054393426f8bea1c8206cc26f04e608fc06c401181b60042404c04d191d0cfe19f85d705511a9e31e838a85330a6436444e589ca23f2170c5570232149c17044e591ba1a9c33d88ef09ca19ac40444e591ee23a42b184e511f623d40fe860116291efe2b1819e8d4f1a9c3df88b70cad237643788dc919f19ec35344e591ee2404272856b11fa242429288ce9213233c1a383fb11dd241e25f83c8920b04741fe84de9203237443788fc91ef1adc47e48b78c9622da46ac2910d3d230608c819a9013202446748bf84ba00a227fc41d0c9a12f427f48b7872222da317c62f00c6019a1bfc37f1392180c4e5437f8bfe18044e341af84260dfc0d74819908e046c1b8473f814e01ac19f861c8a5b141407a852c848b0e241c58341048918be1a080b08c57083c1de456f8bd21cfa0aac1550add15de1b8836f023600ba1e6c0590799111e317862b0ce1103e207857702a2111a108c1c30392084405046fd802e008409545d18242043c16b409981b60262163c2c701590126026804903d5129607c86fc873317442528398869f0d3c24647df81ee071238fc0470e3d033628e80cc8c0f029c18c849b0c0d1a5601282f505f60cfc19043cd879a122c34a427180420054138413f8a3a04fa198c65f06611b6e3ef875b056e15cc40c4147828e1b6a441c589110522ee0268043032d22ce013810b0fc522be20e862291570b142254187830e25ba454c9930ac626a2453c8a716de05a459948a782ee059459448a38c7a0e22449c0c301591c2e02f870a82db224c0b642df8a2a0b7a44dc3f71135223631d863d05711fd610b85708fe317ac17780a68fc319b4335816708fd1eae31d83868f3b17d412e86728f230ebc3c84795867218c41b4473383fa187424d80a6848b0914056470b847a10e2382c64302011bd62d985b90c8903ee07d837f07411b8624082fc82b713b40ad4439834610e2363c2c5005d173e1b78371009a04aa28cc5f106be173a155c51d0a3105f61d783ab1215014e1d7805281570aac055416d82da2cc40b48b6c82db05f40b642ab85560b52207c6510a050f361e6840e8cef013c09846338746083c033453d842214f40e345678ace088410e87f48acf1eac10f879c86671794199860f0c6d0abe15786330acd00a61fc80288a6f17b41fd85a488d70fec352440b8882102c29b43d18b5a2cf203ec3d1090611ac03e870b1a9a05aa305c31906361b1c68942a58046132c152888d014109a60af82eb00cd057e0af802681bb17d42038268812b0c6406e80948b9f096418a42f386de0dc402682f281bf10d406f84791085173601080b08943164405942f385de0bcc13844698b62009a1cbc3870716084c38185cd00fd0d3e34380a086530bac1d1409b808e026a193c25d0bea167a18fc5550802136a142c67d004d08de2508468842b08443ca42038cde07a20c4c651029614120bdc6610a9a19c206cc66f062d00fe01f80d882c71da41ea800282bf07041d0413b89422252014c5f30b49002607b80f90151001e2ab84e0800b03940c0800501ea0b140038215031e0a12003c0e5008606042148433000a0b14003842f0052002203cc3c70786304202bc63d070d002607a80090102324402b867502f61f841e386270786139c6054057801203d40408c9100f2189c33a84e700ad01e65e283c117a1015e46f82611345002607a805d09ca21bc0c4876b013e030c0f78627063e173c004805700f22efc1e08bc080f30a843558259074201e45dc83c1177501e6193807917562f3c5e18bd317a2057c2d6834f115101e61bb813b0dc21bd403c8baf046e2eb203cc377072e244202bcbcb07822f5a004c5cf031221bc27282a100121aac14183cb00ae2ed45fc8be717fe2fac5fa8c010652035c0af405780f2015c1e18c1a80af12240b187051a9a335c02b8c09180e035c101405780ae0c9c09d8d5706ee035c608407980f601e45db4009831200222e7c23f004e131c305825907420bd218fc64d05161ccc013400989ca1aac141824f04b20e8426382f509fe193418f83c30b9e305c60684890011173e0bd87f1078e16b4605431f87862fbc5f68be917662f945f880d7063e057a014c0f5005206240bf413d8cee04f42e746778e9619da44fc2910599226e2aa84e2912f21dc4e185c7137d22561a2861a9127)) (q (ReplayFast.packedGroup 6 0x16c3b8805b00c202d42938788816b016c030876f023e1e22030c05b00c20e4c3b1877106de09843cc40618eae016e31a805a80bb0dec5f4405b8d6e21bc030829b017e016c1c8875280b721bc06880bd016a017402d852f0e920a62068c6b710de1d9a066c66b00d5032e059801c811f13b45d3407980ee2e42005c5f308021554005406f87f6149432a866b0cda0d6a02fc63b0c7a149415c40598b62134c40440558b1e08f42cf401b8046006c1b8810706dd010e374831480771a0c34388e0806f01ac47e401f858a08f402c80ad00b6010c42f8037085e1a8400f81350e5e1e4c136810b004e096c24382c708520f9401d880108e211cc18b802e807710a402f823d058a0164397801f026a00dc0c5885f085e1a843c9826d021602b406187c9022e070c163831d0d7a10cc156815d054601bc363827b00760dfc02a82bd0271015660983c3179900ee21782c5003e00dc0c5843310be05741568059047a0b1c39786bd0d4202b418e81350f2609b408580c30f92045c0e1805f00de015401d406f84ce225c077805580f22f2c5ec8bb1169a2f74068848b09d6015202fc037047a0b1421780590d42217c00f81350e5e1e4c1368117090e0b1c0218659005e12ac2f880ca80b300dc42f842f058a08f4021805b1046042c08b8059005e023c2f8805f0186009c3c684170c9e1a6c0a386310c2612ac065405f80860b1402c802f011e17c401b823d085e208c42f811700de129c255805f0fce032e1518316811f217c00f8135047a0b1421788230196010c02c802f006e045c0858433055a016c48583a50c9e033416b86f301ae197c40c87f1134626c44ab8813034a023a06bc2d7004e105c2dd84951129032e162805910be10cc15688fa80b300dc11e82c5085e208c42f810b0866007c09a804300b616243ac826706ce035c0668027082e30e41f2843702761d64156857f1966179c133861700ce016440185db0bfe04f202cccb3055a032c02c413b88660b1401b842f0afe1d6411e80d710be208c085805b0086009c20b801f026a03342f382670c2e32cc0338367055a11f409d80cb8bb6032a09dc2c5047a217c2178759086615fc335882304ce0ab4440834b111d035e217823d058a00dc42f818b0afe199c037801f026a242c06b87e503fd035e2bf866f0cd6179c3ac86ef0d22125425d813b07cd010632885050b86190403e4037847a0b1401b86a10e5e007c09a8040819f0d2c1a988ac819730342758c0a80fb1db4142407b830e1f6a03bc07709da13a460b4077983213ac60f4059923e0e3c4304037885e0b1411e8058803f10bc162823d10be007c0c0803700b30dc4411403783020b1411e804300b61a840a187e3056e00da00fc85f085e0b1411e8341003e0b1c350872f0d7a04bc03b818b00b22dcc1e38b8a80b3016444b827b06fd01de162801f0d4208f43978041885e010202ccb71172a0f145c440418f2600de1b8826c803f10bc162823d1046007c0c58370803f016c021823d10be0b142178823006e242c065831d018e030c12180670c22007c0c685a7068201bc0208c3901ae042c08b8133055a0b5c01381f10b760f2c1f2863900fa12a438f80cf00b2055c5b9405980ee05ac03d8059170505ae5ae8b4703a222aa06bc85f031a065203dc0d7078a2e545c78b8d00f62df20abcb7116c22da45b3807b80f60f32067c0cf16c6034459f40cf81ae033c5a0405980b2122c6a8407d897619fc23784710ce1010642f823d058a00dc48580cb018e06342dc85b3082e1da40208194806f007c11e82c5085e208c42f804300b632cc34d8417108d007e0c6823d058a10bc411834110be01bc021805b068616d43c6849507120dc40c5801f0afe1bbc13d866b0cde12ec09d8586803f16d41c485b7068608f401786dd05fe322c09784950b4e080445980c90796083c30d85cb0cbe17ac40c823b003e055c01b807c82af055c5cc84851735055e2448483174101f65ac83c716ad00de01b8b8317022d045c38b850a6a01f201bc03702d62e745b48b43057a07443fc4037806e0f1c5b340378dfe00dc1e38b6a806f336468a803702ae14d45a2418d847a0b14217882310be06341b843818686032a1a0c42f10be01bc21484a709560b1411e804300b612bc4118759005e24241a08cb307020dc4645871f121a18c434d490d8be208f418b869b0192051c3094909847a0b14257890b0c22032c1a189089217193c1c44909885e12bc3ac842900860b1401785f1047a208c42f84ab00b61a6c121831719160a8a257c42f10be12ac162823d00860b1c35084870e5e2424645879305461964257802e92131e4c1364905900e137a480c3c3078e2dfa40cc421103123f637483168de7198432284cd899a23f2066c0cd098e1bca47ec4cb004d23ee498838f10ed22ae3fc838f1009217e02182c51b25208e02182730b1209b2210c3e108411f2611e82c50e5e121c03346bf841208ba34dc64f047a1a442dd82730b26206223ec85f071e2472156cc55025e1a8209cc88106a2208a081c18101ea1f2403f403b855a00ea077cbe30786308a01dcc2300760f0c5f1403b858a010c08188ab03162ea40ae8b5501de04e435f8cdf007610bc61242ad858a32cc58c86c7047a1cbc34d837103ff193c3488589050e01020fdc4d318b107e623e884283eb) (ReplayFast.packedGroup 6 0x1b4c03542118046153422e82108eb7030c05b8368838b07141a441b18ed606c41d04757872220123aac56b014a307a3a9c2a5004d1d262cb8281096e0f423a0c2f507a10a0622a82808e6714441f68415086901b62cb806c870b0e14054472d8c7a105c2dc83e500e21cb22dcc2d30b7210d2000c417110a0f7c32980010c891cb622a84ba8c23116425d4473850e14120f0c36f04a611ca007c371003a078419840018006000401a8611001d16ce2d082330b651c7e0e5820288cb00741d081dd06610e7e1cf802308c914e629c82c5004d082e1058d9e848b1624122437781de1c7c1bb47298aaa11fa14dc45505351c8631e83e486ef0ddc59b85a916751c7e077817702d22da42d68b5e87a31ccc0594379805a02ca1bbc5ab07a1041e083837b06ee2e42083c37917e103be07781068e13008c00c812a809f013c02883728b2b164c2ca84848dff250c16e8898826f1fb409b89288deb0b7444e46f3818e35ba36ec0e9097508ce1b78371009a08ca2d9c5b307151b6e2b1860105811b3624985008b870d7c2e146c782320bfc361c2eb0d7b0e8c31987de8247228400141118246044415646bb8aa611aa253c4a7025500a61308028866b0cd405845238bda3112068c093081a218c05b820701a10d5e396835688cf148c23341fb87ae07ea152c54f05491ae6011872087e716341f946078c0e02ca358c6430e810d3e262834e89171c243d18221101d0d5e35c87fa81230f9431e85c080c30244030835705f912262448461018a04cc245469b86ae0b32349c04f08111a1626184c10d0919f633e82da8d0f10e4342c26706e5113e22786e68d070dbc08982668cfb0ff41f6843903a21a4a32ac4c1087117fe2ff822685370a6c010816a87d70fac3094639897a1444326841d0a5a0dc227fc51109fd061e0c383708a33095c1b744e384d6220a131c2631105132621982d2892f125430d42e38a220b8a10cc3b7045a0862167c3fd009a138a0dfc35f04b2146437482cc83671ac424b40c98742019c0d9880d019101960df80648087010c16741bd84a60dba0a7c4c9029e06f40804503884e0f92055c0ab05a50c1e2f68557087e0fec18386430a060ab231ac8a90ac21b32318c23b0cb118ae21780348c2f155c642861683cf321408c85270792130c0f346178c9a107428884bd0a5a0aea309c36f049e11ca10bc21704261402304c36f055218ac0ba42a986de0aa403345f7823e1d522e8c527068d172e32688ae899f133c18a45c3902a09ba06dc0db062d1336244831085bf0bfc16f40ad847a02b20f6c5ed099900fe01f81ec8b6f02ec1b445a786720b4a1f9c3f31001126624c86228b4316c4095452187f614822c3c1d109b5148629082db09a6130426185728b070fec0398527039a16342608c7889f3194432f85e70d3a09ec27c875b05650f362c483cc8ae7098c12880268a6b074420344d38b4216943218c76848b18ec31f8643048a03d403f80c30426134a287c23b0b4912de05c80c70975101e17f87dc860f005420384b707ea1674321863f0c760c1a281c111000d023635285110a9a023428143b3876611a227cc65f0b1619f2275c23b055a167226ec151048913361fd85270999023610b808c89a7163c05687aa899f1ca418b44cd87ea1674321858f063112de2d2859f080e0ab2257c0bb018a08ba253cc7d0b6112963d187d101061ed224cc01f0869103e63e867c8333149c188840f068d019618e806480130c44344854d00120a7c3cb8198892f1d744d3448b8d121264244c4bf0a9a121e10880f70145121621c8370882707442094469894e11a2241c417099e1bd223ec1bf076a0e82100c019040111ee1b886cb0b9d10e609384388807155420184dd09b60fc417f44038aaa13040e882ff0806138a0e1c1c3074111ce09d837088e319bc336863688df190c27c878a860f0c1c270446989720322233c229118111366418852839303dc0e440eb81d60da221cc113004d103e1f682fe87cf1c0c2e243cd852220820bcc37102f20dba162c4c705890f2e0ba8371078b03dc095438d88aa1f821b6c50f0719022630a8609092e02221b3c21f0106281a1aec4bd05890d6e1ab835d01910d4e05c8c4e83d7081c0494147828e07aa0f3c19b032e0894042405b841a079a02cc05b00b10d2e02d86ba8083016c020434180b61bca18ec05b099901f602d807c8633016c482430980b611a2183c05b1011093602d824c85ff016c40342d780b61292163c05b05ad0b1602d8308857b016c2e842b980b6103a15bc05b1a410ace02d843884d3016c134415f80b6057a156c05b056d0a6e02d8846846f016c11b428580b61b6a141c05b06d909b602d846684cf016c141425b80b61a1211dc05b0ae508ae02d8582841f016c689420180b61132034c05b00d107fe02d82b282f3016c0bc41f180b630f2064c05b0191079602d84b6804f016c01341d180b630da0e1c20d071102462fb80910631063602d84cd105e009a016c05b0059062e28a8310830f042c0b5c05b08f5055e02d824f0506165c37941478f0a07b20a1c20503ae08aa09ec3f1193904ee02d81210d8504d607a807e820f2cac0bb8b7081df05a40b28b3481af153418340d1812e079205fc2610d3902f66118bf70b5a307205ac5fd09c901de03b8b9280c302442fb831a80b7)))) (q (q (q (ReplayFast.packedGroup 6 0x1cb2027c0010c2600040278091093e00941ef843b01a2049404f81a106fa191c30f842b0b4d027e1db809e824b1b4c12c86f681a3013c012843b0002034409283df0122127c20b8c490e7e0b4c335842b0cb9049620b81fc81a3013c1db80010122027e0018415082e194c143409187b6184a027c3b70002013c0488003013e17bc3168c3a813f00040278091013e03440fe864703fa184c24a85930dcd03461f5829d018f184c2cb80b18d2a0a0204fc3b70122000402785590cfe06ac0fe84110f86176c04f800107d6013a04fc001191600041ac82310c26009401180190b261e0c04f83e50a6201ec5c8831d0eaa05945e94091809e12ac000861308aa114c011849b0c3607f420887c306860244058864702d102c633f8727187502460e5855908ee080c1b18146809f0edc00080b101220ac4027837d0c761f641b78371049e049436982fb0541013e04882b1076e02c4001800106b203440278409001a00941eb83d906de096410c81fd02fa10c432e866b018d0866323825a83df10b432d40d186de0dc4127825f021e034414b863d0cae19ac3ec81ef0b8207f4063c73f018e1d020f7c6b50686029c24b40d1858e034205dc0b901761872068c02d03f902460008c8b0fb208642178219000203440f780b106b20dbc00f809100f61ac43c186128123148c30983b70122176c60b8c2117e216b44df40918b26024214bc3e50c25086600080d1076e02c40018359086a013c3bb82d305aa0d0c13080ab081216d40d141ef81a2086421781ee84f30ce41b44219876e02c40018001086a05f410c85b50346184a0f7c495052d034600086130fb200040f7835901a210c4291898481a300041ac80d1004a019409e41ef8162000406881fd0b2e0d642988783086205f60be83430b4d05f630e85b70155034600c8023076e02c4001800106b20b1429840b18002322c3ec80010c260d6424d85d506de098414c81ef016226140d08c55096e1872058c01901a2009413c83b70a62191c0be80b1054304dc0b740b18c1e02c43bb84c882fb126c1db861d03fa02e4061834308ba08c42b8817d0eae02942a387c683df1754000861306de07bc130835913090a6600c80250bc20d0432f846283df0f841ea81ef0c92197c330839e852f12ec038843484f3175c17d42198b7e1ddc16941ef8c9211d2000c7d90001025604a831483931adc4c2415b9906261209bc3ab075e240a000c00102b604da0b7cabd0dfe260a0b4c59318da113a0adc0730efe14bc43781a1038a1b240748298827b0b5419a82d0826f03bc641800081df01941b7400180021adc13c406584c22612000c00106de09843eb836f04be0964000806507960dbc13083b702fa03b6116813c80cb072413c886f06de097c1308259049e08b400082a1026e0e541b88763036218bc0958709078a03140f7821501da0e8c00982190c42068433d8331052e14cc03285d7086603bc45383770b921c943918cfd0d1e05bc2a2815b02d22cb214bc4ab0ab508664378371025608b414b865d0cda1c6c10c428f83662f6c0b28ba28433122c0d98a8a826f0dc40e4827910de0dbc12f8259049e00041e2828f06fa19ec31d83310da60ccc2348863043214ec09b428f84be04ac07c83c510de218c1db826104b2093c116828f0cb6197431d866b0cda1d0406180c7070a15c40be8756851f0edc437828e852f10cc0e241c984f221bc1b7825f04b200043238c5518fe19940e48371078a05d41db8261051f08b4431817d08660fc20e4c591039109e61b78261000226120e4c5a106e10716061875b015504f62458a7e826f218c0e4856b043100061b7824f04be0004002c1d10cf900061b7825f04b2093c0028137034200041648371022604f433181b1087207441f684db068e11c40e280c3042a10a4304850104f104f61b78005026e068413087ef076e05f41c6400186e210e40e8813d07da1ccc4dc8001086904de219813684f300b43068618826f0014255813706e2135426b836f04be093c0e884390362198c2928511000a098412c89b9000209e4169862f0b2a0a3c1f2860908ba150414b80a5094b08b424584a516950a5e11686a9114d04de1b884330a221d4a002c36f04be093c14b84d100e20dc408980050872074409e83ed068e091c0e2400586de097c12781d106de098414b8371049e327c002811301020edc116843907da0d1c26d856b0cda19743f785db0d5204dc5ea8c1f0a1a1e82002c3b706de0a5c26883710226093c3438071082a001436684ba89a30a5c1b7825f04c2096412783710226134421c81d1027a0fb41a381c50c7302dc12344d1822608b41db843903a204f44dc84d1010205b43c8875c89a30fb426d866f068e04f431c84150a5a12dc31d82f507ca1d24360429788660dc426a84d709a2044c292867f0a220dbc1308259049e1d9c331867108721da40d586090186031c2b881c508a60a5a3b4c9b90bf200042cb83e5091e117425d80b703891d9e28883710ea7044c292836f04be098412c824f076e1d9c3a9856b0bb61aa45764767876e218c11689b90bb60fc43ae41378ad6267c354813717251d8e1b883c5069106ae32f81aa8ebb129450b475783662e4c0b28bd487e30fc40bb816516490fc65b28169165d0e361168757043a29fa124c65f07e20e3412446d38bca) (ReplayFast.packedGroup 6 0x722062c0a30a9a00f41b7825f049e0dc4089818d042a202c05fc36f04be093c00240a3814621bc01e800101460dbc12787d906e2049412f866300fa00b40a882f9076a165c24286bd0ba60bc40f2855b0ce211a433f40a3814600043258105007a0dbc0518371049e097c3ec8125017e000435b856b0c9626e4130823303ba08b400f81b3114e129205fc11303a200b43a1800081470dbc13089850fb20dbc12789b904be320c09b403d800200f407680a3098a0dc410180bf0a9a08cc37e88e902ed02fe000803d01da028c1b88203098a1944330834f0bc6031405f81c50d26077414681a305f20a7c27a868d06ea13f421a40ed8002192c3598c91020a19b429282330b9e0dc41c5838901f206fa051c03d0146153407740a386e200f410880a306de093c130825f02e1028e1088371007a18f431d8487018a0f5444889850c760dc401e863d090e084406283d51122006401285f7000a028c36280ec818b121c2308867018a04cc05440a38346322406180a2842302fc01e8371038a26120b8c31d02e20d020e2c4bf04221a0a01ec03d038a080e0008153055632841468d3a838b000401e865106e2071437e81dd051a0dbc12f812b01f205da0eec47b000103960728acc838b000401e8651097a14441b88113024e0714352836d0cd20dbc0b5824f08e60cec15c41c586e2044c0e2416f87f6134a01ec00102de0dc401e82b10c96077435981050cca129c00a85ce83bb00043cf803d82de0dbc13086c5007905be000816f03ba0e0c64886b70c9614bc119838b07120a3438682470775077605f898502df00043ec8371023e049c089802d02de192c04d836f049e04de00286a90ad608b40ee8137151505be32f816e83bb08b43db87d30f4a0d9c3f64075816601d42cb845e808f1ffc023816683af0f140c4c51d0311074e40580a0838b0fb40b5417786e219442e7823302ee0be43c784270a1106fe14681a2816300b40588026834734343c780a88123044c0938027034602420d8c36f0496099a0cfc24f06dd063e19084950e7d05de00a80f902a20ae417c88e90f1d05ce1b7824f01d60aa4146818e82e31c7424340618aaa01820b7c645072e0a240e8406187ee01820b6c127087217a41244137843a0884408403d938225a44df803d136104963b087df01d7030c17b8632818303042b740cd8ed60d2410983a0818312a433f40a580ce18cc1de40a382661a2204ec09d163e05dc5a9409d82e605c45974097812e05c40b28b50812f2d4c0b08b648123049c2c3407b8bc2009a038c0f305a901b627b86c880c31a14270405d92020f1c02e404f96ca0dec5dd400f91ee235a000c0010d6e0242000c001009e198c1ac836f06e2184c3ec8c8b049e00740d8859700c2028c03685e500d60f6c2f0854100e218bc06086530cf606842328637001e142c1d282c900f602940cf87d480f70ddc31a88a680e30f6c04e406d8002013c30987d9003a0184190836f04be09841278c8b06e20d6406080eb02de18bc038851f0ebe025c308806d04560492038c0a30ad60c842cb81b1074204dc0eb816d051e01ec038865d0c220332051c1bb0aa2132c22e80a282df000402787d9003a184c030832102de0304000804f19160d64075861300c20dbc1b883a103ae105c62a807b0b7e0b0c33a416f8ebe147c25d41258b2e01b40358159040503ae02780010c261f6400e859700c2322c1ac80c10a6204943ec801d0c260c8421987d901d504de2b580a50a8e1f12092c4170db103261ac80ee8183013c33180010c261f6400e859706b20dbc03284c70e750186000804f0c261f6400e859706e2322c0d8836f04c20d64331809110de01842f2867b03420df441e8325001e18f462f81dd07460cfc2818431013d0186000804f018202ec030849501910306048886f0002013c30987d9003a165c1b88c8b03620dbc12f8261049e0d64331861518fe191c20b866b0cda0d040d185e10b82007c092847f03be0302092c4bb01d203062b5809f8fae18a445340918002322c1ac80c080c3074c1a28706809f0004309804f0002018404881bf00c2027c1f78522813f00041db804f00c2024401282fb0249024625c80190046009419085e50b2e01ac1bc845d0fb2025c17a8337018611c404f4061809e02441908001004a01841f98695076e04961ac816f00020d6409b40e5931a1bd44a240ab8daa1b5a030c25900c1027636c80e481231f6404881250852071425b809d0155049620b80918fb2024409281ab885e03aa092c023004a024411d83d900020d6402786d913090246000835901220dbc13089850356049432d41ab81221f640278169086603aa0bec5ab0b522fba075c4b701d602aa0b4c5930e4216ea092c63d0c760f92048c091009e0f8c09286d902d201c43608457097505a624780f3096e02aa092c00107aa0d641f18891130903961ea835907c616fc37885bb06de322c298801f058616e2048c04f0b2e024403585eb00da009425b82f4813f072c0a3836303d102462cb804f0002024436c809f00e2184204fc025027a096404f409187aa1164048843501a3039425d40918002013c048802501a20964219813c81a300040278091013f116422e85970046009417284b709761d0405b80e90e3d02461ea835908b2165c378836f19160a642df82c30a62)) (q (ReplayFast.packedGroup 6 0x1c9c07e8222800f001c3c340af844e21f42fd85bd11f102ae293858302de32ac131858904a2104a037c03b11e5016e34c8300807704bc01d40498af20ea4371403b8c96012445b886f0cae19ac332803b0b1215fc0b986728077012445b886f0c96195c332866b02ea196c285806f070605ac055803b0b8a01fc02a850e809321bc1c180ab02e21e7c32586b30cda19ac0b08caf050a012400e805b071232240b6405b8cda016c0a68134807702bc01d81190f7223140b282c08093162c34e88a30c8a16c407f8048815f00ec2bd8719119a1d14072403b8aba06e401d40ab8c9605c405585890cb6195c33586650ce615fc0b082a70e1602bc1f341618c96195c335857f0ce619942c482910c461c0c1e98572815705840b581710d6619ac116879f050a0d5c6488caf0c9604b4055827b0b1610c432280fd055e1f520bac64b0d3a162c13d8173854e1c2c1f3416190de0582055c1fd01562a420b0cc910a161e7c1ab812d045a1ee451588cd118a23440b086da82e31e7c465416d83fa02ac46288c90ac62c520b4c3930fb500a60898028824b193c092415f8136066a09dc3f702760a72056c0ad06e206f40af412382da2092062c0c50306196a062c1230711022e32586570cca21bc1be816906e1022632586570cda1994335837d06de094c13283710b22022432285a10b620d040f080c507c212ec3f880b70396022a0b4c2bd03c219141f383e107ae105c14a849702d105b61c987b8815b04840b3837304e201fe2e28737015a0e24061807e82430dbc1b88121021e00bc2e2416b904e0e4c3dd41678dfa057e0af872f0d9617120afc389070e224c09a4157834a23920a5c1d9062d051e1ad82d2827710dc15f4139895e1b7209bc0bb04f104ce2408094824f059c39441258d3e03d42e24115800215da084c14b0ca21f3c28e8109022a009c16b84150a09046636884e4807f154c1148119007e119a077c28d0d3503062f5855702321fa448383c907fa0fb432184c303a203bc06041238e6e0e2a020c2d700820ae40d7812281df17ac0778147061e029c059849b0e9d046e01287008223306c2d78bf4814b0bbc05241058512054a02fc05f00dd03e620e8482811b12f404640ef8fe207d422f40e39056227c14885bd05a2038c13c40ed897a145418c40078c86044400340eb899a0c441a383d50911039646888c510fa2322068c5270631033e0cd81970193081c04240c7895e0652062c10f04a604ec15984210539022e04586f881830bb430340b1800202c205fc0cf027102c6357836e815f13c41c540a380020752008c2a30022064a04fc00105e50246085811b004d0126024881e80fb0e3c49b407b80021a841b740658abe0e9c1cd406184ae00b201ec5e700aa02ba016c2ad0c61006e21a848f01a1000600d800105221a7c1b880f5036100a6093835c8037006c01486490cb6006c28d8029803600a433187d90002192c01680bf0c2500b600d80290002192c1b7825f049e1f641b88663007a019403080eb024a153c016831d0181018600d800107060dbc12f803d0bd20244030801b000200a4325803d03ba08cc1468389076a09b2030c00100f60dc2014c01b056200f4014855900021f641ac83830c96322c1b8836f0242043c12784050b8a031c16186130d6607f4335866500c21c2c2f0847f03be02ac2b581b3182a0f1c5f0407b8036192c3ec803d0226049c08f85c505121acc32d866509ae01ea016c2b1049e097c18e859b0c8900a600d82b10002192c032802901da0414648856b045a08cc219809e805300043cf801b807a00a433180010fb20dbc127825f014601f4058801b005a1112058c02900020dbc12f824f0cc6028c03e837105ae1944158803d0162166c143818904721c22060c45303a5028e05180290fb200f406280c108890316158815b007a00a41b7824f06e21f6405881250a9e097c18e817501ee05ac22980a101d61c24002880a81630ac43ec836f049e0dc401e816d130902460c3829b0b2e063a014c02901dd0196254803c80c3156418e84530aea06d4405402986b2028c00087d9005207f41bf80610ca209dc072809100c303bc01e836f049e0184152848480c300f401484a906fe07f42b586a9162900a6030806500522612032c03d0fb2044c093819f01610186030806506e50186030803c814712ac01e407b80f61f82048c239007900a6014803d807a028c33186130fb20244000864b017f17841c18405003a165c359866b0e7e125403540a380020244325865b007a00043ec8c8b06e2048408780910a36192c2e2828d0d6619b419180a3071208340bf81e88147343469d81e88123032401ec03d0cc60dbc1b887d9049e098412f80a3063a0004048865100fa02fc0ba859b050e075c01e866300020244328836f049e098405f840f0566028c2a686a4817f00f4000836f04be093c331809100fa1944051837104c2055c08981c107461764246866d0d662612048c091007a0dbc3ec80c502ea097c1b883c5000209840978984812300f41b780a30fb203140ba81c1000211f46418173017e0ecc01e80a30a9a0dbc3ec800104c2093c1b886630bf205ec33f864b0a4a0242062c001007a0dbc12f824f01460c7407c80c50c961d0c0ab85970382057c1da86b30cda0e12062c0c501dd03e6062836f04c2) (ReplayFast.packedGroup 6 0x20616e8080814714cc2b64099825a04ac026836e812707c4098405580aa0e0203ec8f900fa000443d409181763124267407d800a01f2045c00511f502263d68005072220da03bc87510d6216403b85ff044e21f443985fb10e21dd44208889000a20da03bc74d0282216443580890fee01dc43b40898e9a05042b1821f0af901de43588590ac602242bc850d0f5a213c48380c100ed02264358859109e1de424e88650f5a143409d407983fa0d0c03183d080af000402b4035806a01e2043c5330ad502061d8839880ff139c2768ba480ef2124439887510d61fac4324061800a1c5a02dcbfb09d22dd202bc0050bbd01460498081016e09fa024c0050d55011611f827500021a2a001c3b70005010620e864d0a5900ee1b88c7504e500ce06180328073050c3674035863e01da019c0b706d500c6073836a805f074426f4029892a187200ac021002a09d200fc55708d500160188005003e00a4320866306e20dbc026802f0092095c33086670cbe1bbc20e85cb107215fc3bd80410476000c28b805a805f32840a9829505261e3c048841f060900a600f8005006200a42c4828306dd00a60028031003e0524014815302f20452014c0050062007c0a486510002015c05680ab00520134017825303c2009c29c85b30a361eca017c0310002007c00280ab015a013432880a3005e11bc34f401f800a00c40588031000a01441b882cb0ca20004030863f06de013412b801f006600ec32c403386ca00ca00fccff003e32b41c34033808a0f041e380330072207401a406180620144002836f06e200040268257010e0a0a028c005006202c4024c005006200044378056800b00c4000800500920184165875900a2198c20d8163060606a43154051800a193c030858900620124415875900a2095c1a0881b03f60dc2024c0ab0062000403082cb06ca0014327807f19160124332865706de022400f80bf00890226331864f00021a7c1c381030e1a32f401a404980fe02ac03080050c9e00c428c8091050e0124311407f815600c4000806105960d94002864f024a0dbc00f80490cca011432b80be8093193c2c4829309c60d0414a881b0b6219540fd80f90091018601880610156047c4c280610efe0012030c0050062000402b819d00620184002864f0002048402b83590112022a030c031000202ac0ed800500620494149800100ae10e4100866501a90126348827b092d0016018800519160dbc1b8810f009a0124030803100020014645836f06e2043c03f864b00920b2c12b823b04f60dfc05f836503fa2b82002c031013202b413580ab015e000400280610226042c06840058062026416580af00020d9405f80050bce07f41bf8ae0800b00c404c82cb015e02b40558005018a09ac12b810b09d5001612b826b000a00041f7809101a305a442a4005800202fc1b280050cfe05ec2b586a915b5031600082450b3902be04c803101560004325805f025e059a056c36f006102ae1b88030813300c404c804902b600c204cc0310092192c0008371018a0dba024c0010092015e43b83930fdd0126000864b015a0dc4089807f06dd00fe037805705b500ee01f823a806300c40248751007604bc469803b009200c42fa805707f60fd4068403b807614a4024805f0245021e321863f0b1a194426e8026807f0544398803e80df17d42c782550b45015e32180dd03a1012e06d84ce809305c4479401791de066425f8017048204ca01dc0310076012443780e30dc90126479886f007500fe32887ae807700fc01d8031064e163c37285f106be097418d804b0b1a009c34e82cd04de1ba407d8793076a03bc234403f80760e0c479403b809200ec01f80aa809323cc01fc12f007700fc35b806f007600fe0188057007e1e742fa8049010e1bb414286b91186237c47f88eb11f2139447285fd0abe102a043c031117e00fa024c031007e192c0f786e4807f239c46c808711e2158c3df8049074a00fa02bc0310132015c2fa86e5050a0fec09688d3064e18ec31f864304ba03bc37283ff0dda17d46488431012a0c2c37081c301f60e740804099806222fc02bc8e711b2122c02b80878a16143464887ee80af2364473856311e2021c2bd83a50e321d1443e803f8e5623b2018c0990062015c22180e5007e234a02bc057015e00c2072c4a90061026602b8031015e110c25a87fd11160d9405f84a9118603c404c40af880a14a2037c52111a5015e018840511a6015c290803080af00c401dc6b711e500c6037803b0a5223cc01881ed11a500c601d88d3007601bc4458365017e23cc29482e10a4e00c43fe88c300ae02660418a1280af229404c815e8063149c17083fb0be60b6444d8555054e0b3c6e381270e26149c44d855509b6100c08e80570d4e08fc1bc84ad006101be037803b11d501be0728651015e00ec03785ed050a054417c88d307f60232072c03b11e602bc07280ab8156234a072c8df0ac623cc3e0850d0442038c3ac827b11f213941d6873c81c70fec46940af807602bc47983cd11f223fc27c84e50bfa222c0fe80e305560414084835306a2313457040e391fe13942fe888b0f820884071801d045a2a42071c4e50dbe22f43b28ccd0a85001e1fd8006815f00ec037888b11fe237c05783510e961a5c18688f90c9e092c14880e30b1216f446a83870ae6))) (q (q (ReplayFast.packedGroup 6 0x20c01285c7018a02d401e8a0c80b3022c28880af012611ac655866f111a01640244093800202bc479408b815e0ad40054047808e024a034c08b012a0284034402b80160b2c015409581520252055c1bb0129028626580948113154404a40558a9a025201ec0550079009e02f802680ff0004071406b81ae136a015c02b11e500fe220856501b500ae469803f00d6153433085f5011200aa035c09511a6022447f806b007e02aa035c06b011e1bb4030406b91a61fac00388c280b701ac03f805b087901fe2d4807e80d701ac21e84e91851016e02d84e90b56309a049c03110a9023e018887f00021392045c1b90129019625f8094802f028404a400b81160004479400980620d3405b4007800e14942288584800f0124003889b023e005c2548093000a08e404a80ab0ffa22f445c88df00120192003c4a90092001c2f9800a800f001c024800b9136047c4794007812608e42aa856b000e1c44047867e800f009c03086ef0aaa08e42c180070015024e06b835480ab179c02a8092814f00c438740a5991602da04ac0a5012a004406880950a5e196c463888d11c502964728095806202540008864812b02540138978812b017c00080311095024e12184a0811f0b2c044406b89ce023a01ac03500de01ac05e4091841213ba044c0b100c1020e45c827d105901d61a984af06961bec117406f80de000446d406f8062216a035c17d022101661fa82ff0b1e167402c859e80971934295841d05162142023c00111a5010e3af87f480630e3c018808880770fe4400863b0cb500c602b8005006200ec6418914807700c402f80570a5e0dbc32e865b04d619ac31d83711916167408583ef012500c600288b9017e22d2017c0e7041d009e0178113004e13040f8836e805f0fec1b9826b04ae035c017402787f62114024402591861ff4041888a800f10042f985a504f6001c1f980d5008d006e00880d0802f127402440118722057402b400982ae22f2001c0af009208e425e879500061a9417185d1108a19bc00486c10022005c01280ed00de006c0f180d8804b19bc20a80ef0236006e0f1831a802f01cc399800900061a9464280730cde0044171810d0ba203b412686c300850046008841900061a9433684bd108a0db411c80f301a6005a008c003027e144400182e30022060421a4011897a000c28888450a0a19240304009897a000c422801110d2002400bc35f00c1002600182e304721744004830901da06dc35280170bae078c0d340178006004423886a4801300940044011800617442888239097a004400483188023000c1b68511047210541718309003606da001c4bd0f2a321411c83ed0022000c2a9854d09b200240138017032212bc6314027828a009a00bc4bd0a221ce400b80030a9a00442f583ed0472315c35180b30a0e1064174861d00d5005e11c83ed0022000c2a6800909b212f43ca8511004e05140ca83ed097a1e5411c8011000615340048027028a13642a985eb190a14442578605002e0bbc018806b041630fa018cc570a7a1c1200bc5eb03ee01d4025823718ad00262f585990061000e00885eb07da321400185110472001415d803b06120b7c17681f30166183c2238017034e029415180df09f6002201dc2bb00220fb418482df002217ac1f68c85000608e417681f3014e02cc22d80170c9a0242018c2ed01650046072885d07f600c425e8c850472004407283fb0f2a000c24080950cd6034c47940318c9223ca008c3ed097a101c1f682df01ca00ec1f684bd0f2a321428882390cde136404a80f9028a00c40638010806319bc50082fd017207e2008c145097a1e546428239012a14441d082e7029e004418d819506b607fc01840e580760fb425e8795190a144407283a100ce09a4375823f0d8e03ac29a814f188230fa072c00307da12f43ca851101ca090401382ff028a03c40cb40e5990a144407280fb028a04343d3853f038e1a8c1028425032503ee32483ed097a1e54013824d04a60182034c329004d00ee6428511047200142118217007603ec379806881f70fb42888423042e00ec07d8511042e0fb46428239000a0bfc175851f09de237207dc4bd0f2a321411c8005057619bc04a8159067a0efc1758781004d03ae075802680771444211821707da0fec25e8795190a08e400280fb0576062c33780fd0d460514375824d06e209cc01d823f196a0f7426740fd831612cc2888217188103ee288877d07da043408f824d00c101a665a83dd108601a4189400384720014331865f0cc219a4352877b000503e617183fd004d02ce05985dd014d03c62128431102d03be2c6878281d708fc38a8c7481cb12fc64f80ea816f1eb405b87a881c7001441d844d07221ec201fc3fb007d01761e1805c811b0db404640dd893220fa06dc3e9096102ae05588eb00be239a05ac0b511fd035e29285270091035625f80a901ae1d1c09440d18f721f0402f87bc818b18940aa87348183180c27240bb847e073a058c25d0f3a00142e14089800a22e404487cb06e2047c48b408982ba012202bc057017602c40008393011102fe02f88b08177001405b88b100ae0e4c0028001106102de02f80488163001445a40578092001402b805f0f8d02be289877c80af00143e2404980ae0122056c025003209d2055c00512260e3c46480011099) (ReplayFast.packedGroup 5 0xdc41b7802d0086147c018803d0002142c2978025016e002401c8449114e009c008856707220102008c36f06e20134016810f011202ac03483a318ea00fc00e400f8006003c29788cf00221034018802d0002011c015823500da196c32e80330c7a19b404a80270c4d011e000818506e100ae0078011005a081c0748c8b045d003e0088031007a000405b8863001e00aa008c003000200c400880b7008e1dfc03d4047800600040188011016e00f4023804b0006012410d8047000200c400880b7190600f4016850b1062065408b88cf0efe01fc027886d0c02017443c8b96809301241b8404b8a5e2e42024c04b008e00f45b280010062004405b8c83005a045c25783530b0220c45c980030ac6233c3bf807f0c3a0124037404b8006011c01e8b65000200c400880b7005a20d41b88117095e0d4c467877f00fe187443680498c021522023c047000600040188011016e320c01e802d043601241bd804b0a16065408b88cf0efe01fc027886d0c02017443c8bf68097012c001404f8002087c3f94049806220c2023c02d000200c401e8049008e000c024804b800200c400880b70a5e041a024c049000200c400880b7190600f4418804f000600040168031002202dc641883106f600f425783530b02151c27488cf0efe01fc30e806f0c022fda024c001006200440524047906a01061dc8832807f027c11d827a807b001400080a700060e9400083a100ce0dc407b8243007e14bc012851b0a4a02640558057005a021c01e403f80060dbc1b8804d074a019c11f83a101ee00fc11d82ad0656197201fc003074a1df41b8836f00ce08fc0008c81034200b40188076807b151c0188026801f003c02881eb0139003e007844b012d00b635b80028057218c1b94027800215942b08856804b060c066401f80be000a005cc55000700ac01680470006019402a801f0015000e0058047004e00fc18380470006002c25a8773010e230c012803d143e15a43ac403f804e002c023800311be230c47f803f06c2023a01ec047000612d43b9807d007a1f34047403d801623d4023402d808e320c0244027800e011a00fc3fb00d5000e05780050006144400f8041004e0fec15a846b087e14dc2f6879b11ea19b4446858f009a02ec03e802d011a019c01e402d81ea00b2020c0af001500f604788b9111622f40608080803f02bc00f86bb0015007e288801f0c9a107401e83fb01b900f60458511000a12f400f8041023e185c279832f09fe000c003803d0096124c038403d897a001400f808b0a22010408f80af00c1007e057800b00b202bc03e808b0006001c0028027003e026c47f882d1172)) (q (ReplayFast.packedGroup 4 0x6414e8131019d00360018025010e009c015800b006a004c0398435002a12dc31c800d0052021406780330d5a1a4a00ac0270056002c0128003003a19ac0088005002601cc21a80a3010e03a431d8001094611e439f81fd002a030c1038225032e00cc2e68676802b00ac005801d0cd6004431d873f03fa182c0a382c3006d004e0128027003a19ac002801300160e84033820500c60c2c039888680270edc28f875f04560244367814b00e90016008863b003a19ac0138025002600141db851f0ebe08ac06586be800b004c0048027000600d4005802b000a019c1d08063081a081400a82cd079e00ba00ac8bb0089004e00480110c7600743358027001600ac09b8079192d001600480270006009401a800b0056000400a875b079e039c3f38581000a00cc0098073015a0b42002c00101c200140424015804e000c01a8001007200540648001006a002445d8275047a325a01cc54b001100d60138011003a00ac00580250c7619ac2ce8327035a06aa019c3b7006a014c33c805b0d01000e3be80028057068400140279922000a012cc69000500862978002803b197400140118cb6000a007c86f00050026000801a800b008400a813c80030014001886f000600c40168001001e147c3af8009034212ec003803b109d0026001800f076e) (q (ReplayFast.packedGroup 2 0x9c016800f000600ac002800709b618e421786c90035001601a80011195000e00480110c7a0074336802700060094005802b00e603a400680050026128c2c08017110a11b421a4013896e18e419682b7002d00360f3800702710016013802b00160094001800500e600040068885084612440e686dd0046) (ReplayFast.packedGroup 1 0xc00080210035000e00180010062001400f8824800b00c441440038002004431e801d0cda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30699 : (runProg 6 (evenMask 217) (s30699,get4 s30699 0) p30699).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h89 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u61 := (R u58 (R u57 Z2934 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s30699 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4961,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z6032,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,(R Z7628 u116 116),Z1755,Z1755⟩,(R u63 Z2830 63)⟩,⟨⟨Z259,(R Z5190 u60 60),Z259,Z259⟩,⟨Z940,Z6316,Z940,Z940⟩,Z1977,Z3317⟩,⟨⟨(R Z436 u89 89),Z5420,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1077,Z6644,Z1077,Z1077⟩,Z2237,Z3645⟩,⟨⟨Z574,(R (R Z5772 u42 42) u60 60),Z574,Z574⟩,⟨Z1385,Z7240,Z1385,Z1385⟩,Z2487,Z4406⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5070,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z777 32),Z6092,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1817,(R Z7792 u116 116),Z1817,Z1817⟩,Z2878⟩,⟨⟨(R u7 Z304 7),Z5287,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z970,Z6392,Z970,Z970⟩,(R u71 Z2023 71),Z3357⟩,⟨⟨Z483,Z5481,Z483,Z483⟩,⟨(R u7 Z1135 7),Z6748,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2279 100),Z3787⟩,⟨⟨Z605,(R Z5804 u50 50),Z605,Z605⟩,⟨(R (R Z1496 u89 89) u94 94),Z7280,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R (R Z2610 u116 116) u122 122),Z4742⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5109 u50 50),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z6172,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1879,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z5367 u26 26) u50 50),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z990 28),Z6464,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u121 Z2117 121),Z3425⟩,⟨⟨Z519,Z5538,Z519,Z519⟩,⟨(R u71 Z1172 71),Z6906,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2336,Z3868⟩,⟨⟨Z644,(R (R Z5858 u50 50) u60 60),Z644,Z644⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7425,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2663 u116 116),(R (R Z4797 u26 26) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5163 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z6244,Z905,Z905⟩,(R Z1920 u69 69),(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z365 71),(R Z5390 u26 26),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1046,(R u58 Z6529 58),Z1046,Z1046⟩,(R Z2187 u122 122),Z3506⟩,⟨⟨(R u28 Z549 28),(R Z5710 u42 42),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1224,Z7190,Z1224,Z1224⟩,(R u63 Z2404 63),Z4174⟩,⟨⟨Z691,Z5956,Z691,Z691⟩,⟨(R u65 Z1703 65),Z7487,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2770,(R Z4874 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4971,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z739 71),Z6044,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,(R Z7658 u116 116),Z1763,Z1763⟩,(R u63 Z2840 63)⟩,⟨⟨Z270,(R Z5204 u26 26),Z270,Z270⟩,⟨Z945,Z6336,Z945,Z945⟩,(R u7 Z1995 7),Z3321⟩,⟨⟨Z467,Z5424,Z467,Z467⟩,⟨(R (R Z1098 u30 30) u54 54),(R u58 Z6661 58),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2241,Z3663⟩,⟨⟨Z581,(R Z5780 u42 42),Z581,Z581⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z7246 u116 116),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u121 Z2535 121),(R (R Z4582 u42 42) u60 60)⟩⟩,⟨⟨⟨Z35,(R (R Z5082 u26 26) u50 50),Z35,Z35⟩,⟨Z797,Z6108,Z797,Z797⟩,⟨(R u104 (R u100 Z1851 100) 104),Z7829,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z5305 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z976,Z6408,Z976,Z976⟩,(R u104 (R u100 Z2067 100) 104),Z3376⟩,⟨⟨Z487,(R Z5492 u60 60),Z487,Z487⟩,⟨(R u7 Z1143 7),Z6761,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 Z2285 100),Z3806⟩,⟨⟨Z618,Z5818,Z618,Z618⟩,⟨(R u32 Z1555 32),(R Z7292 u116 116),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2619,(R Z4758 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5142 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z859 u89 89),Z6188,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1894,(R u121 Z3047 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5375 u26 26) u42 42),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1008,Z6484,Z1008,Z1008⟩,(R u121 Z2125 121),Z3445⟩,⟨⟨Z526,Z5559,Z526,Z526⟩,⟨(R u32 Z1187 32),Z6920,(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2346,Z3882⟩,⟨⟨(R Z650 u69 69),(R Z5866 u60 60),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7441,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R (R Z2691 u36 36) u60 60),Z4809⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5168,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z909,Z6264,Z909,Z909⟩,Z1924,(R u126 Z3198 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5399 u26 26),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1053,Z6580,Z1053,Z1053⟩,Z2196,Z3524⟩,⟨⟨(R u28 Z554 28),(R (R Z5741 u50 50) u60 60),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1232 u96 96),Z7195,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u63 Z2418 63),(R Z4282 u26 26)⟩,⟨⟨(R Z702 u94 94),Z5972,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1735 u36 36) u50 50),Z7579,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R u126 Z2806 126),(R Z4881 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5040 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),Z6056,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u36 36),(R Z7703 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2857⟩,⟨⟨Z293,Z5227,Z293,Z293⟩,⟨Z952,(R u58 Z6345 58),Z952,Z952⟩,(R u104 (R u71 Z2010 71) 104),Z3325⟩,⟨⟨Z473,(R Z5429 u60 60),Z473,Z473⟩,⟨Z1114,Z6700,Z1114,Z1114⟩,(R u100 Z2270 100),Z3735⟩,⟨⟨(R Z593 u92 92),(R Z5790 u50 50),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7261,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u121 Z2544 121),Z4630⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5092 u42 42),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z809 u96 96),Z6120,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1859 100),(R Z7852 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u7 Z316 7),(R (R Z5317 u26 26) u42 42),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z981 28),Z6428,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u104 Z2071 104),Z3385⟩,⟨⟨Z491,(R (R Z5497 u50 50) u60 60),Z491,Z491⟩,⟨(R u7 Z1149 7),Z6789,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2291,Z3826⟩,⟨⟨Z625,(R (R Z5826 u50 50) u60 60),Z625,Z625⟩,⟨(R u63 Z1566 63),(R Z7305 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R Z2635 u49 49) u59 59),Z4765⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5153 u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,Z6208,Z894,Z894⟩,Z1899,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5379 u26 26) u42 42),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6500,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2166,Z3471⟩,⟨⟨Z535,(R Z5564 u60 60),Z535,Z535⟩,⟨(R u32 Z1197 32),Z7044,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u126 Z2384 126),Z3990⟩,⟨⟨Z654,(R u58 Z5898 58),Z654,Z654⟩,⟨(R u1 Z1672 1),Z7454,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z4853 u50 50)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5178 u50 50),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z913,Z6284,Z913,Z913⟩,(R u104 Z1953 104),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5405 u26 26) u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1064,(R Z6596 u116 116),Z1064,Z1064⟩,Z2219,Z3595⟩,⟨⟨(R u28 Z558 28),(R Z5761 u42 42),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z7200 u116 116),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,(R Z2452 u127 127),(R (R Z4306 u26 26) u60 60)⟩,⟨⟨(R u7 Z707 7),Z5988,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z7601,Z1743,Z1743⟩,(R u126 Z2813 126),(R Z4896 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5065,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z754,Z6068,Z754,Z754⟩,⟨(R u100 Z1796 100),Z7779,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2873 u127 127)⟩,⟨⟨(R Z297 u69 69),(R (R Z5271 u42 42) u50 50),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z966,Z6360,Z966,Z966⟩,(R u71 Z2018 71),Z3351⟩,⟨⟨Z479,Z5473,Z479,Z479⟩,⟨(R Z1127 u94 94),(R Z6712 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2275,Z3758⟩,⟨⟨(R Z597 u92 92),(R Z5796 u50 50),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z7272,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,(R u121 Z2551 121),(R (R Z4686 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5098,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),Z6144,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1873,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z5325 u26 26) u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z986,Z6448,Z986,Z986⟩,(R u104 (R u100 Z2075 100) 104),Z3412⟩,⟨⟨Z514,Z5503,Z514,Z514⟩,⟨(R u71 Z1165 71),Z6815,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2318 u41 41) u46 46) u61 61),Z3830⟩,⟨⟨Z632,Z5847,Z632,Z632⟩,⟨(R (R Z1602 u96 96) u127 127),Z7412,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2659,(R (R Z4789 u26 26) u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5159 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z901,(R Z6228 u116 116),Z901,Z901⟩,Z1909,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨(R u71 Z361 71),(R (R Z5384 u26 26) u50 50),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1025,Z6520,Z1025,Z1025⟩,Z2180,Z3500⟩,⟨⟨Z544,Z5577,Z544,Z544⟩,⟨Z1212,Z7177,Z1212,Z1212⟩,(R u126 Z2394 126),Z4130⟩,⟨⟨Z680,(R u58 Z5926 58),Z680,Z680⟩,⟨(R u65 Z1695 65),(R Z7472 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764,(R Z4864 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5183,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z6300,Z917,Z917⟩,(R u104 Z1963 104),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5410 u26 26) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1073 u69 69),(R Z6624 u116 116),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2230,Z3620⟩,⟨⟨Z564,(R (R Z5766 u42 42) u60 60),Z564,Z564⟩,⟨(R u28 Z1347 28),Z7224,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z4350⟩,⟨⟨(R u7 Z716 7),Z6016,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),(R Z7610 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2821,(R Z4919 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4962,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z6036,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,(R Z7630 u116 116),Z1756,Z1756⟩,(R u63 Z2836 63)⟩,⟨⟨Z267,(R Z5193 u26 26),Z267,Z267⟩,⟨Z941,Z6320,Z941,Z941⟩,(R u7 Z1990 7),Z3318⟩,⟨⟨Z440,(R Z5421 u42 42),Z440,Z440⟩,⟨Z1079,(R Z6648 u116 116),Z1079,Z1079⟩,Z2238,Z3647⟩,⟨⟨Z576,(R (R Z5775 u42 42) u50 50),Z576,Z576⟩,⟨Z1386,Z7241,Z1386,Z1386⟩,(R u104 Z2489 104),(R Z4558 u42 42)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5071 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,(R Z6096 u116 116),Z780,Z780⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z7796 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2885⟩,⟨⟨(R u7 Z305 7),Z5288,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z973,(R Z6396 u116 116),Z973,Z973⟩,(R u104 (R u100 Z2057 100) 104),Z3372⟩,⟨⟨Z484,Z5483,Z484,Z484⟩,⟨(R u7 Z1137 7),Z6749,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2281,Z3793⟩,⟨⟨Z606,(R (R Z5805 u50 50) u60 60),Z606,Z606⟩,⟨(R (R Z1498 u89 89) u94 94),Z7287,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,(R Z2611 u122 122),(R Z4745 u50 50)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5110,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z6176,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1885,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5371 u26 26) u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z997,Z6468,Z997,Z997⟩,(R u121 Z2119 121),Z3427⟩,⟨⟨Z522,(R (R Z5545 u42 42) u50 50),Z522,Z522⟩,⟨(R u71 Z1174 71),Z6910,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2342,Z3875⟩,⟨⟨(R Z646 u69 69),(R (R Z5860 u50 50) u60 60),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7435,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2664 u116 116),Z4799⟩⟩,⟨⟨⟨Z141,Z5165,Z141,Z141⟩,⟨Z906,Z6248,Z906,Z906⟩,(R Z1921 u69 69),(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z5391 u26 26) u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1047,Z6532,Z1047,Z1047⟩,(R Z2188 u122 122),Z3519⟩,⟨⟨Z551,(R (R Z5711 u42 42) u50 50),Z551,Z551⟩,⟨(R Z1229 u96 96),Z7191,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u63 Z2407 63),(R Z4182 u60 60)⟩,⟨⟨Z696,Z5960,Z696,Z696⟩,⟨(R u65 Z1704 65),(R Z7488 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2771,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4975,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z740 71),Z6048,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z7698,Z1765,Z1765⟩,Z2848⟩,⟨⟨Z287,(R (R Z5206 u26 26) u60 60),Z287,Z287⟩,⟨Z947,(R u58 Z6337 58),Z947,Z947⟩,(R u7 Z1996 7),Z3322⟩,⟨⟨Z469,(R Z5425 u50 50),Z469,Z469⟩,⟨Z1103,Z6664,Z1103,Z1103⟩,Z2242,Z3665⟩,⟨⟨Z583,(R Z5783 u42 42),Z583,Z583⟩,⟨(R (R Z1391 u89 89) u92 92),Z7247,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u121 Z2538 121),Z4590⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5084 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),(R u58 Z6109 58),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1853 100),(R Z7830 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2908⟩,⟨⟨(R u7 Z310 7),(R Z5308 u60 60),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z977,Z6416,Z977,Z977⟩,(R u104 (R u100 Z2068 100) 104),Z3378⟩,⟨⟨Z488,(R Z5494 u50 50),Z488,Z488⟩,⟨(R u7 Z1145 7),(R Z6762 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2286 100),Z3820⟩,⟨⟨Z620,(R Z5821 u60 60),Z620,Z620⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7298,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2620,Z4761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5149 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z6192,Z864,Z864⟩,Z1895,(R u121 Z3048 121)⟩,⟨⟨Z334,(R (R (R Z5376 u26 26) u42 42) u50 50),Z334,Z334⟩,⟨(R Z1017 u92 92),(R Z6488 u116 116),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u121 Z2126 121),Z3446⟩,⟨⟨Z529,(R Z5560 u50 50),Z529,Z529⟩,⟨(R u32 Z1193 32),Z6943,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2347,Z3884⟩,⟨⟨(R Z651 u69 69),(R Z5869 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1659,(R Z7442 u116 116),Z1659,Z1659⟩,Z2719,(R Z4811 u60 60)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5172 u50 50),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z910,Z6268,Z910,Z910⟩,Z1931,(R u126 Z3201 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5401 u26 26) u60 60),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1054,Z6588,Z1054,Z1054⟩,Z2198,Z3528⟩,⟨⟨Z555,(R Z5753 u42 42),Z555,Z555⟩,⟨(R Z1233 u96 96),Z7196,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2448 u127 127),(R Z4286 u26 26)⟩,⟨⟨(R Z703 u94 94),Z5976,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1739 100),(R Z7586 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z2807 126),(R Z4883 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5045 u50 50) u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R u58 Z6057 58),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z7704,Z1791,Z1791⟩,Z2858⟩,⟨⟨(R Z294 u69 69),Z5231,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z958,Z6348,Z958,Z958⟩,(R u104 (R u71 Z2012 71) 104),Z3326⟩,⟨⟨Z476,(R Z5466 u42 42),Z476,Z476⟩,⟨(R Z1123 u94 94),(R Z6704 u116 116),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2271,Z3738⟩,⟨⟨Z594,Z5791,Z594,Z594⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7262,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u121 Z2547 121),Z4633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5093,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u96 96),Z6124,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u104 (R u100 Z1862 100) 104),(R u104 Z2920 104)⟩,⟨⟨(R u7 Z317 7),(R Z5319 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z982,Z6436,Z982,Z982⟩,(R u104 Z2072 104),Z3386⟩,⟨⟨Z492,Z5499,Z492,Z492⟩,⟨(R u71 Z1158 71),Z6790,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2295,Z3827⟩,⟨⟨Z628,Z5828,Z628,Z628⟩,⟨Z1590,Z7323,Z1590,Z1590⟩,Z2655,(R Z4766 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5154 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z6212,Z895,Z895⟩,Z1902,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6508,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2171,Z3472⟩,⟨⟨Z540,(R Z5572 u50 50),Z540,Z540⟩,⟨(R u32 Z1200 32),Z7073,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u126 Z2386 126),Z4014⟩,⟨⟨Z657,(R u58 Z5906 58),Z657,Z657⟩,⟨(R u65 Z1689 65),Z7457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2752,(R Z4857 u60 60)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z5179 u50 50),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z914,(R Z6288 u116 116),Z914,Z914⟩,(R u104 Z1954 104),(R u63 Z3231 63)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1067,Z6600,Z1067,Z1067⟩,Z2220,Z3596⟩,⟨⟨(R u28 Z560 28),(R (R Z5762 u42 42) u50 50),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7201,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2453 u127 127),Z4313⟩,⟨⟨(R u7 Z710 7),Z5996,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z7602,Z1744,Z1744⟩,(R u126 Z2815 126),(R Z4911 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5066,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,Z6076,Z758,Z758⟩,⟨(R u100 Z1797 100),(R Z7780 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z298 u69 69),(R Z5274 u42 42),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z967,Z6368,Z967,Z967⟩,(R u71 Z2019 71),Z3352⟩,⟨⟨Z480,Z5477,Z480,Z480⟩,⟨(R Z1128 u94 94),Z6731,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u100 Z2276 100),Z3759⟩,⟨⟨(R Z598 u92 92),Z5797,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z7275,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,Z2556,Z4709⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5099,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),Z6148,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1874,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z322 71),(R Z5336 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z987 28),Z6452,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u104 Z2080 104),Z3413⟩,⟨⟨Z515,(R Z5504 u60 60),Z515,Z515⟩,⟨(R u71 Z1167 71),Z6817,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2323,Z3854⟩,⟨⟨Z635,(R Z5853 u50 50),Z635,Z635⟩,⟨(R (R Z1603 u96 96) u127 127),Z7414,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R Z2660 u116 116),(R Z4792 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5160,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z6232,Z902,Z902⟩,Z1911,(R (R (R Z3121 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 Z362 71),(R Z5385 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1027,(R u58 Z6521 58),Z1027,Z1027⟩,(R Z2183 u122 122),Z3501⟩,⟨⟨Z545,Z5578,Z545,Z545⟩,⟨Z1215,Z7179,Z1215,Z1215⟩,Z2396,Z4154⟩,⟨⟨Z683,(R u58 Z5930 58),Z683,Z683⟩,⟨(R u65 Z1698 65),Z7483,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2766,(R (R Z4866 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5185 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z919,Z6304,Z919,Z919⟩,(R u104 Z1965 104),(R u126 Z3301 126)⟩,⟨⟨(R u65 Z424 65),(R Z5412 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1074 u69 69),Z6628,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2232,Z3632⟩,⟨⟨(R u28 Z565 28),(R (R Z5768 u42 42) u50 50),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1349 28),Z7226,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2477 u46 46) u64 64),Z4390⟩,⟨⟨(R u7 Z719 7),Z6020,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1752 100),Z7614,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2825,(R Z4945 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4964 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z6040,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,Z7631,Z1757,Z1757⟩,Z2837⟩,⟨⟨Z268,(R Z5200 u26 26),Z268,Z268⟩,⟨Z942,Z6324,Z942,Z942⟩,(R u7 Z1992 7),Z3319⟩,⟨⟨(R Z461 u26 26),Z5422,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1082,Z6652,Z1082,Z1082⟩,Z2239,Z3649⟩,⟨⟨Z577,(R (R (R Z5777 u42 42) u50 50) u60 60),Z577,Z577⟩,⟨(R (R Z1388 u89 89) u92 92),Z7242,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u104 Z2498 104),(R Z4562 u42 42)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5078 u26 26) u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z785,Z6100,Z785,Z785⟩,⟨(R u100 Z1848 100),(R Z7817 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),Z5303,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z974,Z6400,Z974,Z974⟩,(R u104 (R u100 Z2061 100) 104),Z3373⟩,⟨⟨Z485,Z5484,Z485,Z485⟩,⟨(R u7 Z1139 7),Z6755,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u100 Z2282 100),Z3794⟩,⟨⟨Z609,(R Z5809 u60 60),Z609,Z609⟩,⟨Z1553,(R Z7288 u116 116),Z1553,Z1553⟩,(R (R Z2612 u116 116) u122 122),(R Z4749 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5111,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z853 65),Z6180,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1888,(R (R u121 (R Z2964 u89 89) 121) u122 122)⟩,⟨⟨(R u71 Z331 71),(R (R Z5373 u26 26) u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z999,Z6472,Z999,Z999⟩,(R u121 Z2121 121),Z3428⟩,⟨⟨Z523,(R (R Z5549 u42 42) u60 60),Z523,Z523⟩,⟨(R u71 Z1175 71),Z6914,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2344,Z3880⟩,⟨⟨(R Z647 u69 69),Z5863,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 Z1614 32),Z7437,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2665,(R Z4803 u42 42)⟩⟩,⟨⟨⟨Z158,(R Z5166 u50 50),Z158,Z158⟩,⟨Z907,Z6252,Z907,Z907⟩,(R Z1922 u69 69),(R u126 Z3195 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5395 u26 26) u60 60),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1049,Z6572,Z1049,Z1049⟩,Z2189,Z3521⟩,⟨⟨(R u28 Z552 28),(R Z5714 u42 42),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1230 u96 96),Z7193,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u63 Z2413 63),(R Z4270 u26 26)⟩,⟨⟨(R Z699 u94 94),Z5964,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,Z7569,Z1706,Z1706⟩,(R u126 Z2800 126),(R Z4877 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5031,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R u58 Z6049 58),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u36 36),Z7701,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2852⟩,⟨⟨Z288,Z5217,Z288,Z288⟩,⟨Z948,Z6340,Z948,Z948⟩,(R u7 Z1997 7),Z3323⟩,⟨⟨Z470,Z5426,Z470,Z470⟩,⟨Z1105,(R Z6668 u116 116),Z1105,Z1105⟩,Z2249,Z3666⟩,⟨⟨Z587,(R (R Z5784 u42 42) u60 60),Z587,Z587⟩,⟨(R Z1393 u89 89),Z7257,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u121 Z2541 121),Z4594⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5086 u26 26) u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z807 u96 96),Z6112,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z7831,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u104 Z2912 104)⟩,⟨⟨(R u7 Z314 7),(R Z5310 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z978 28),Z6420,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u104 (R u100 Z2069 100) 104),Z3382⟩,⟨⟨Z489,(R Z5495 u50 50),Z489,Z489⟩,⟨(R u7 Z1146 7),Z6772,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2287,Z3821⟩,⟨⟨Z621,(R Z5824 u50 50),Z621,Z621⟩,⟨(R u32 Z1558 32),Z7299,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2623,(R Z4762 u50 50)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5150 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z891,Z6200,Z891,Z891⟩,Z1897,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z5377 u26 26) u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R u58 Z6489 58),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u121 Z2128 121),Z3469⟩,⟨⟨Z531,Z5561,Z531,Z531⟩,⟨Z1195,(R Z6944 u116 116),Z1195,Z1195⟩,(R u126 Z2380 126),Z3885⟩,⟨⟨Z652,(R u58 Z5878 58),Z652,Z652⟩,⟨(R u1 Z1663 1),Z7443,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2735,Z4818⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5173,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z911,Z6272,Z911,Z911⟩,(R u104 Z1951 104),(R u126 Z3202 126)⟩,⟨⟨Z387,(R (R Z5403 u26 26) u50 50),Z387,Z387⟩,⟨Z1056,(R u58 Z6589 58),Z1056,Z1056⟩,Z2207,Z3545⟩,⟨⟨(R u28 Z556 28),(R Z5754 u42 42),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1234 u96 96),Z7198,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R Z2450 u127 127),(R Z4294 u26 26)⟩,⟨⟨(R Z704 u94 94),Z5980,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1740 100),Z7597,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 Z2809 126),(R Z4887 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5047,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z6060,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1793 100),Z7731,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2863⟩,⟨⟨(R Z295 u69 69),(R Z5269 u42 42),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z961,Z6352,Z961,Z961⟩,(R u104 (R u71 Z2013 71) 104),Z3328⟩,⟨⟨Z477,(R (R Z5467 u42 42) u50 50),Z477,Z477⟩,⟨(R Z1124 u94 94),(R u58 Z6705 58),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2272,Z3739⟩,⟨⟨(R Z595 u92 92),Z5792,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1447,(R Z7263 u116 116),Z1447,Z1447⟩,(R u121 Z2548 121),Z4634⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5095,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z6128,Z811,Z811⟩,(R (R u100 Z1868 100) u116 116),(R u104 Z2924 104)⟩,⟨⟨(R u71 Z319 71),(R (R Z5321 u26 26) u50 50),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z984 28),Z6440,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u104 (R u100 Z2073 100) 104),Z3388⟩,⟨⟨Z493,Z5500,Z493,Z493⟩,⟨(R u71 Z1161 71),(R Z6791 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2310,Z3828⟩,⟨⟨Z629,Z5829,Z629,Z629⟩,⟨Z1591,(R Z7330 u116 116),Z1591,Z1591⟩,Z2657,(R Z4778 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5155 u42 42) u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z6220,Z897,Z897⟩,Z1903,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u7 Z340 7),(R Z5382 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R u58 Z6509 58),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2175,Z3473⟩,⟨⟨Z541,(R Z5573 u50 50),Z541,Z541⟩,⟨Z1205,(R Z7172 u116 116),Z1205,Z1205⟩,(R u126 Z2391 126),Z4022⟩,⟨⟨Z663,(R u58 Z5910 58),Z663,Z663⟩,⟨(R u65 Z1692 65),Z7458,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2757,(R Z4861 u42 42)⟩⟩,⟨⟨⟨Z188,(R Z5180 u50 50),Z188,Z188⟩,⟨Z915,Z6292,Z915,Z915⟩,Z1957,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z5408 u26 26),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1070 u69 69),Z6616,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2222,Z3613⟩,⟨⟨Z561,(R Z5763 u42 42),Z561,Z561⟩,⟨Z1341,Z7220,Z1341,Z1341⟩,Z2454,Z4334⟩,⟨⟨(R u7 Z713 7),Z6004,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z7603 u116 116),Z1746,Z1746⟩,(R u126 Z2816 126),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z770 32),Z6080,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1799 100),Z7781,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z302 7),(R (R Z5275 u42 42) u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z968,Z6376,Z968,Z968⟩,(R u71 Z2021 71),Z3353⟩,⟨⟨Z481,Z5478,Z481,Z481⟩,⟨Z1129,Z6733,Z1129,Z1129⟩,(R u100 Z2277 100),Z3762⟩,⟨⟨Z599,Z5798,Z599,Z599⟩,⟨Z1487,(R Z7276 u116 116),Z1487,Z1487⟩,(R (R Z2607 u116 116) u122 122),Z4733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5100 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z6160,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1876,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z5338 u26 26) u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z988 28),(R u58 Z6457 58),(R u28 Z988 28),(R u28 Z988 28)⟩,(R u121 Z2112 121),Z3422⟩,⟨⟨Z517,Z5534,Z517,Z517⟩,⟨(R u71 Z1169 71),Z6868,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2325,Z3861⟩,⟨⟨Z637,(R Z5854 u50 50),Z637,Z637⟩,⟨(R (R Z1604 u96 96) u127 127),Z7420,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R Z2661 u116 116),(R (R Z4793 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5161,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z6236,Z903,Z903⟩,Z1914,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨(R u71 Z363 71),(R Z5386 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1032,Z6524,Z1032,Z1032⟩,(R Z2185 u122 122),Z3503⟩,⟨⟨Z546,Z5581,Z546,Z546⟩,⟨Z1220,Z7187,Z1220,Z1220⟩,Z2401,Z4162⟩,⟨⟨Z685,(R u58 Z5942 58),Z685,Z685⟩,⟨(R u65 Z1700 65),(R Z7484 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2767,Z4868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5187,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z926,Z6308,Z926,Z926⟩,Z1968,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z5413 u26 26) u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1075 u69 69),Z6632,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2233,Z3642⟩,⟨⟨(R u28 Z566 28),(R Z5769 u42 42),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1358,Z7229,Z1358,Z1358⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z4402⟩,⟨⟨(R u7 Z720 7),(R Z6024 u116 116),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1753 100),Z7615,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2826,(R (R Z4950 u26 26) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4968,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z736 71),(R u58 Z6041 58),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1758,(R Z7641 u116 116),Z1758,Z1758⟩,(R u63 Z2839 63)⟩,⟨⟨Z269,(R (R Z5202 u26 26) u50 50),Z269,Z269⟩,⟨Z943,Z6328,Z943,Z943⟩,(R u7 Z1993 7),Z3320⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z5423,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1088,Z6660,Z1088,Z1088⟩,Z2240,Z3651⟩,⟨⟨Z579,(R Z5779 u42 42),Z579,Z579⟩,⟨(R (R Z1389 u89 89) u92 92),Z7245,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2503,(R Z4570 u42 42)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5081 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z795,Z6104,Z795,Z795⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7828 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z308 7),Z5304,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z975 28),Z6404,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u104 (R u100 Z2062 100) 104),Z3375⟩,⟨⟨Z486,(R Z5486 u60 60),Z486,Z486⟩,⟨(R u7 Z1141 7),Z6760,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2283 100),Z3803⟩,⟨⟨Z615,(R Z5817 u50 50),Z615,Z615⟩,⟨(R u32 Z1554 32),Z7289,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2613,Z4751⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5138 u42 42),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z6184,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1893,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5374 u26 26) u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1002,Z6480,Z1002,Z1002⟩,(R u121 Z2123 121),Z3443⟩,⟨⟨Z525,Z5551,Z525,Z525⟩,⟨Z1182,Z6916,Z1182,Z1182⟩,Z2345,Z3881⟩,⟨⟨(R Z649 u69 69),(R Z5864 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7440,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2673,(R Z4807 u50 50)⟩⟩,⟨⟨⟨Z162,Z5167,Z162,Z162⟩,⟨Z908,Z6260,Z908,Z908⟩,(R Z1923 u69 69),(R u126 Z3197 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5397 u26 26) u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1051,Z6576,Z1051,Z1051⟩,Z2194,Z3522⟩,⟨⟨Z553,(R (R Z5715 u42 42) u60 60),Z553,Z553⟩,⟨Z1231,Z7194,Z1231,Z1231⟩,(R u63 Z2415 63),(R Z4278 u26 26)⟩,⟨⟨(R Z701 u94 94),Z5968,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z7576 u116 116),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R u126 Z2803 126),Z4879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5036 u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),Z6052,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1788 u36 36),Z7702,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2855⟩,⟨⟨Z291,Z5219,Z291,Z291⟩,⟨Z950,(R Z6344 u116 116),Z950,Z950⟩,(R u104 (R u71 Z2007 71) 104),Z3324⟩,⟨⟨Z472,Z5427,Z472,Z472⟩,⟨Z1108,Z6672,Z1108,Z1108⟩,Z2269,Z3722⟩,⟨⟨Z590,(R (R Z5786 u42 42) u60 60),Z590,Z590⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7258,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u121 Z2542 121),Z4603⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5088,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z808 u96 96),Z6116,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7841,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2913⟩,⟨⟨(R u7 Z315 7),(R Z5313 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z980,Z6424,Z980,Z980⟩,(R u104 Z2070 104),Z3384⟩,⟨⟨Z490,(R Z5496 u50 50),Z490,Z490⟩,⟨(R u7 Z1148 7),Z6784,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u100 Z2288 100),Z3823⟩,⟨⟨Z623,(R Z5825 u50 50),Z623,Z623⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7300,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2632,Z4764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5151 u42 42) u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z892,Z6204,Z892,Z892⟩,Z1898,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z5378 u26 26) u42 42),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1019 u116 116),Z6492,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2131,Z3470⟩,⟨⟨Z532,Z5562,Z532,Z532⟩,⟨(R u32 Z1196 32),Z7038,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u126 Z2382 126),Z3886⟩,⟨⟨Z653,(R u58 Z5886 58),Z653,Z653⟩,⟨(R u1 Z1666 1),Z7453,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z4849 u42 42)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z5174,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z912,Z6280,Z912,Z912⟩,(R u104 Z1952 104),(R u126 Z3207 126)⟩,⟨⟨(R u1 Z389 1),(R (R Z5404 u26 26) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1058,Z6592,Z1058,Z1058⟩,(R (R Z2212 u41 41) u59 59),Z3594⟩,⟨⟨Z557,(R (R Z5759 u42 42) u60 60),Z557,Z557⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z7199,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,(R Z2451 u127 127),(R Z4298 u26 26)⟩,⟨⟨Z705,Z5984,Z705,Z705⟩,⟨(R u100 Z1741 100),Z7598,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z2812 126),(R (R Z4892 u50 50) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5064,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),(R u58 Z6065 58),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1794 100),Z7778,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2872 u127 127)⟩,⟨⟨(R Z296 u69 69),(R Z5270 u42 42),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z964,Z6356,Z964,Z964⟩,(R u71 Z2016 71),Z3335⟩,⟨⟨Z478,(R (R Z5471 u42 42) u60 60),Z478,Z478⟩,⟨(R Z1126 u94 94),Z6708,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u100 Z2273 100),Z3756⟩,⟨⟨(R Z596 u92 92),(R Z5794 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1461,Z7264,Z1461,Z1461⟩,(R u121 Z2550 121),(R Z4666 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5096 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z6136,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1871,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z320 71),(R Z5323 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z985 28),(R Z6444 u116 116),(R u28 Z985 28),(R u28 Z985 28)⟩,(R u104 (R u100 Z2074 100) 104),Z3390⟩,⟨⟨Z503,(R Z5501 u60 60),Z503,Z503⟩,⟨(R u71 Z1163 71),Z6811,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),Z3829⟩,⟨⟨Z631,Z5832,Z631,Z631⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z7341 u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2658,(R Z4782 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z6224,Z899,Z899⟩,Z1908,(R (R (R Z3119 u92 92) u116 116) u122 122)⟩,⟨⟨(R u7 Z342 7),(R Z5383 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,Z6512,Z1023,Z1023⟩,Z2177,Z3498⟩,⟨⟨Z543,(R (R Z5575 u50 50) u60 60),Z543,Z543⟩,⟨Z1209,Z7173,Z1209,Z1209⟩,(R u126 Z2393 126),(R Z4042 u60 60)⟩,⟨⟨Z679,(R u58 Z5918 58),Z679,Z679⟩,⟨(R u65 Z1694 65),(R Z7459 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,(R (R Z4862 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5181 u50 50) u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z916,Z6296,Z916,Z916⟩,Z1960,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5409 u26 26),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1072 u69 69),Z6620,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2225,Z3619⟩,⟨⟨(R u28 Z563 28),(R Z5765 u42 42),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1346 28),Z7223,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2461,Z4342⟩,⟨⟨(R u7 Z714 7),Z6008,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),Z7604,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 Z2818 126),(R Z4915 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5069,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z774 32),(R u58 Z6089 58),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1805,Z7791,Z1805,Z1805⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z303 7),(R Z5286 u50 50),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z969,Z6380,Z969,Z969⟩,(R u71 Z2022 71),Z3355⟩,⟨⟨Z482,(R Z5479 u60 60),Z482,Z482⟩,⟨(R u7 Z1132 7),Z6739,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2278,Z3763⟩,⟨⟨Z603,(R Z5800 u60 60),Z603,Z603⟩,⟨(R (R Z1495 u89 89) u94 94),Z7277,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R (R Z2608 u116 116) u122 122),(R Z4735 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5107,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),Z6168,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1877,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z5363 u26 26) u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z989,Z6460,Z989,Z989⟩,(R u121 Z2115 121),Z3424⟩,⟨⟨Z518,Z5537,Z518,Z518⟩,⟨(R u71 Z1171 71),Z6902,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2334,Z3866⟩,⟨⟨Z641,(R (R Z5855 u50 50) u60 60),Z641,Z641⟩,⟨(R Z1605 u127 127),Z7423,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2662 u116 116),(R Z4795 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5162,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z904,Z6240,Z904,Z904⟩,(R Z1919 u69 69),(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5388 u26 26) u60 60),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1044,(R Z6528 u116 116),Z1044,Z1044⟩,(R Z2186 u122 122),Z3505⟩,⟨⟨Z548,(R Z5582 u60 60),Z548,Z548⟩,⟨Z1221,Z7189,Z1221,Z1221⟩,Z2402,Z4171⟩,⟨⟨Z689,(R u58 Z5950 58),Z689,Z689⟩,⟨(R u65 Z1701 65),(R Z7486 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2769,Z4869⟩⟩,⟨⟨⟨Z247,(R Z5188 u60 60),Z247,Z247⟩,⟨Z938,(R u58 Z6313 58),Z938,Z938⟩,Z1975,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u65 Z431 65),(R (R Z5415 u26 26) u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1076,Z6640,Z1076,Z1076⟩,Z2236,Z3644⟩,⟨⟨Z573,(R Z5771 u42 42),Z573,Z573⟩,⟨Z1384,Z7239,Z1384,Z1384⟩,(R u104 Z2485 104),Z4405⟩,⟨⟨(R u7 Z722 7),Z6028,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1754 100),(R Z7616 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u63 Z2827 63),Z4958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30699 ok30699)
