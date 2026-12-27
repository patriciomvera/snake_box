import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s27858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301927012) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 9150593966940080570422) (lf 2617548809) (lf 2617548809)) (node (lf 123709085556881) (lf 792724797103849480) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 8191291225207982391364) (lf 1859763) (lf 1859763))) (node (node (lf 79174300680324) (lf 1144050654123114616) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515669) (lf 1117004865827602496) (lf 1515669) (lf 1515669)) (node (lf 51133398278171) (lf 7305604284502109274124) (lf 51133398278171) (lf 51133398278171)) (lf 3211529)) (node (node (lf 5704425477) (lf 9150666008041444212760) (lf 5704425477) (lf 5704425477)) (node (lf 175926223028272) (lf 1144050653250650184) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 882806691967041556) (lf 15772442819) (lf 15772442819)) (lf 3547567)) (node (node (lf 10805829787) (lf 125358956118106) (lf 10805829787) (lf 10805829787)) (node (lf 113813212455107) (lf 101166881873968) (lf 113813212455107) (lf 113813212455107)) (node (lf 7584194667) (lf 891813892027105312) (lf 7584194667) (lf 7584194667)) (lf 3424627))) (node (node (node (lf 1335431) (lf 4832362507) (lf 1335431) (lf 1335431)) (node (lf 3288719403) (lf 116553870278714) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 999895880608120840) (lf 14295916739) (lf 14295916739)) (lf 16712130743)) (node (node (lf 1695889) (lf 7822239225953552613400) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 1035953265466703936) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869909) (lf 828759097855049740) (lf 6241869909) (lf 6241869909)) (lf 3162391)) (node (node (lf 100615985488019) (lf 589882) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235342531) (lf 8855464088253328293964) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7305631311597431685142) (lf 61029808136231) (lf 61029808136231)) (lf 3211601)) (node (node (lf 4362346513) (lf 131956831289446) (lf 4362346513) (lf 4362346513)) (node (lf 100344827939109294114947140) (lf 999876089398525960) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 891813892295540772) (lf 69826438291535) (lf 69826438291535)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 954875280517398604) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 1117009263874179130) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 936856480001851400) (lf 117112149942421) (lf 117112149942421)) (lf 1007707)) (node (node (lf 2214731785) (lf 1026904284635594776) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 981901273039798344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321435) (lf 7305604288900155785236) (lf 15101321435) (lf 15101321435)) (lf 3244321)) (node (node (lf 12416393365) (lf 15435874368) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 9150611997831264501844) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 7305793441184017317910) (lf 127008828350631) (lf 127008828350631)) (lf 3162463)) (node (node (lf 2886000675) (lf 1144014369366425654) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 693636807732150280) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485231) (lf 1071957877524906022) (lf 140203773485231) (lf 140203773485231)) (lf 116557292929035))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 131953275027600) (lf 1144042956669141050) (lf 131953275027600) (lf 131953275027600)) (node (lf 14966907031) (lf 828743704692031500) (lf 14966907031) (lf 14966907031)) (lf 140204243271870)) (node (node (lf 5570207763) (lf 8412670144302153367576) (lf 5570207763) (lf 5570207763)) (node (lf 1564735) (lf 1035951066443415624) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 6494001592850987663380) (lf 15101321377) (lf 15101321377)) (lf 3522871)) (node (node (lf 2214764557) (lf 119860458373196) (lf 2214764557) (lf 2214764557)) (node (lf 98531217785703672605851654) (lf 9372026973210245202010) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 909828290133966874) (lf 1925227) (lf 1925227)) (lf 3359083)) (node (node (lf 15369281699) (lf 1053942375476953142) (lf 15369281699) (lf 15369281699)) (node (lf 1712209) (lf 738678302235164680) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 7674737344151785357360) (lf 974965) (lf 974965)) (lf 1116976279532273688)))) (node (node (node (node (lf 286731) (lf 15704612970) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 8855491097756464660534) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 891803990382395400) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958565)) (node (node (lf 139275) (lf 10201137176) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 1053958868151468096) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 828750301761896460) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178765)) (node (node (lf 10268876933) (lf 12214403126) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 8486457149184428113996) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382426148) (lf 1071957876316946452) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211591)) (node (node (lf 10671579287) (lf 136354072559706) (lf 10671579287) (lf 10671579287)) (node (lf 8043708269824413548682) (lf 675616911396012040) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 7305793446681575456800) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 1597579) (lf 136348770959424) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 126450682888250) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 108863999754248) (lf 1728659) (lf 1728659)) (lf 2023655)) (node (node (lf 1302663) (lf 9371765728147973521432) (lf 1302663) (lf 1302663)) (node (lf 105015777091735) (lf 1144040757645852736) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 891813890684928012) (lf 6510321741) (lf 6510321741)) (lf 3293463)) (node (node (lf 1253401) (lf 15033172026) (lf 1253401) (lf 1253401)) (node (lf 55530236715075) (lf 8855491109851092566092) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400238163494748198) (lf 7674584207470803320854) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375445)) (node (node (lf 87046201075363972919787536) (lf 136355146301546) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713566560397) (lf 720657306387382280) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332299202606) (lf 7674728330355460833316) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1117012562409111610) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 999907975236206600) (lf 1728711) (lf 1728711)) (lf 893021)) (node (node (lf 5436088337) (lf 1116976278525181976) (lf 5436088337) (lf 5436088337)) (node (lf 9076653868811560468630) (lf 1053958868151468104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 828750302298767380) (lf 17114587355) (lf 17114587355)) (lf 3309863)) (node (node (lf 6107389979) (lf 17046683712) (lf 6107389979) (lf 6107389979)) (node (lf 125907840311429) (lf 9150639019429028773972) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 6125039693076896153626) (lf 135805189808295) (lf 135805189808295)) (lf 3342687)) (node (node (lf 11208532131) (lf 981884780365217846) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 792716001010696200) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 7674737338654227218470) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 131950455947275))) (node (node (node (lf 4899151881) (lf 1117015862219309152) (lf 4899151881) (lf 4899151881)) (node (lf 1499315) (lf 112155286896704) (lf 1499315) (lf 1499315)) (node (lf 1843413) (lf 7453151215494289850380) (lf 1843413) (lf 1843413)) (lf 3195139)) (node (node (lf 10134659219) (lf 8412697165899917639704) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705591) (lf 1035953265466703944) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 7453232284685629177876) (lf 1859683) (lf 1859683)) (lf 3473723)) (node (node (lf 1279072873855795212) (lf 128656551526476) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 1035941177349128326) (lf 8855491123045232099428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609002) (lf 6493992592248802672672) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506539)) (node (node (lf 3691307043) (lf 7822338321638029361206) (lf 3691307043) (lf 3691307043)) (node (lf 62128917192781) (lf 855771894291628040) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 891820490707484740) (lf 974931) (lf 974931)) (lf 12214255627)))) (node (node (node (node (lf 548899) (lf 16644137080) (lf 548899) (lf 548899)) (node (lf 10994736874783047434250) (lf 4832362554) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 101166478606344) (lf 1728595) (lf 1728595)) (lf 8121147495)) (node (node (lf 385055) (lf 125354526933016) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 1053962166686400576) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 7674566187574735667212) (lf 122610245066955) (lf 122610245066955)) (lf 3162383)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (node (lf 5570617411) (lf 9371900864724097204300) (lf 5570617411) (lf 5570617411)) (node (lf 15369789637) (lf 7453376399873705295892) (lf 15369789637) (lf 15369789637)) (lf 3457353)) (node (node (lf 14966579351) (lf 128657893703776) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478159274122) (lf 747674506507681800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929895) (lf 7305658340891777351716) (lf 62129856929895) (lf 62129856929895)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 116553870278667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 139646433034298) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 130854232637448) (lf 46734814781461) (lf 46734814781461)) (lf 206716307161204)) (node (node (lf 1695903) (lf 1053925882802421784) (lf 1695903) (lf 1695903)) (node (lf 135802102669463) (lf 1144050653250650176) (lf 135802102669463) (lf 135802102669463)) (node (lf 761933) (lf 7231799298206673846292) (lf 761933) (lf 761933)) (lf 3522841)) (node (node (lf 18143619751945) (lf 16643981370) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042054213) (lf 8265123246295321624660) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 7674593214670058078230) (lf 16577847527) (lf 16577847527)) (lf 3490133)) (node (node (lf 1008894837821472912) (lf 139654620758136) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260748) (lf 101165002031112) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192090831) (lf 7305703377987562766374) (lf 132507192090831) (lf 132507192090831)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 1080980467862077524) (lf 13221798021) (lf 13221798021)) (node (lf 4362477585) (lf 1144037459110920250) (lf 4362477585) (lf 4362477585)) (node (lf 1826967) (lf 999913472794427400) (lf 1826967) (lf 1826967)) (lf 14093884496544902529118)) (node (node (lf 14026940557) (lf 1008889885857742872) (lf 14026940557) (lf 14026940557)) (node (lf 136351858475160) (lf 1008926169741606984) (lf 136351858475160) (lf 136351858475160)) (node (lf 9371954918371161129118) (lf 7674566191972782178324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195179)) (node (node (lf 86871821664394) (lf 15033172040) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026932878448541828) (lf 9150593986731289870426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081639) (lf 7305631313796454940698) (lf 16712081639) (lf 16712081639)) (lf 3514795)) (node (node (lf 11476983971) (lf 1116992771199598646) (lf 11476983971) (lf 11476983971)) (node (lf 14966989007) (lf 936831191234035720) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792662171696) (lf 855785096081817648) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 918817895927611416))) (node (node (node (lf 352267) (lf 1080990363735162982) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 125351037042752) (lf 12282388627) (lf 12282388627)) (node (lf 1843353) (lf 6124994649384040972300) (lf 1843353) (lf 1843353)) (lf 3326211)) (node (node (lf 10403111059) (lf 8486511163792654336024) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 1144039658134208584) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 6494019607249497178132) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 4228128799) (lf 119860995244116) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 81371712356360) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 828753601639006240) (lf 131407411962027) (lf 131407411962027)) (lf 3260783)) (node (node (lf 127005338427555) (lf 8486457137089800208438) (lf 127005338427555) (lf 127005338427555)) (node (lf 62127843385361) (lf 936836688792256520) (lf 62127843385361) (lf 62127843385361)) (node (lf 811091) (lf 909835988728627270) (lf 811091) (lf 811091)) (lf 524299)))) (node (node (node (node (lf 1204357) (lf 1144014369366392839) (lf 1204357) (lf 1204357)) (node (lf 128654538793098) (lf 126450682822714) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107586627) (lf 882802288551657480) (lf 6107586627) (lf 6107586627)) (lf 7986798647)) (node (node (lf 1187979) (lf 136349643374616) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1035951066443415616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244826) (lf 828753600296828940) (lf 122060489244826) (lf 122060489244826)) (lf 3293455)) (node (node (lf 10256632915856606773254) (lf 131953610063926) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161584323) (lf 8412724216084984234060) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7674755343157132083220) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 6509830175) (lf 128658162139236) (lf 6509830175) (lf 6509830175)) (node (lf 44535388921869) (lf 882782497342062600) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 7305703376888051138596) (lf 62129856897071) (lf 62129856897071)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 126452897726536) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 1008922871206674490) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 936853181466918920) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2040055)) (node (node (lf 1140957193) (lf 83567716073496) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 1026932871938015304) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701855) (lf 6125012668180596998164) (lf 69825498701855) (lf 69825498701855)) (lf 3391773)) (node (node (lf 101715631349911) (lf 14227767360) (lf 101715631349911) (lf 101715631349911)) (node (lf 97926681079912863791333380) (lf 9150566961834990714964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 882806692101259286) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 123156108083344) (lf 981884780365168694) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436465227) (lf 909808493555515400) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735759) (lf 891813892429758502) (lf 140203907735759) (lf 140203907735759)) (lf 83571943604235))) (node (node (node (lf 188423) (lf 1008926172627337306) (lf 188423) (lf 188423)) (node (lf 11879694480) (lf 1117019159478976570) (lf 11879694480) (lf 11879694480)) (node (lf 14967005383) (lf 6051198665889813790732) (lf 14967005383) (lf 14967005383)) (lf 140204310388927)) (node (node (lf 936845490254913676) (lf 1143997876692123672) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11585104751532957909034) (lf 1080983764853276744) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457348688) (lf 7305649324896429572116) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326251)) (node (node (lf 2214813717) (lf 16107044936) (lf 2214813717) (lf 2214813717)) (node (lf 1630279) (lf 8855491117547673960538) (lf 1630279) (lf 1630279)) (node (lf 16108011748) (lf 7305658335394219212826) (lf 16108011748) (lf 16108011748)) (lf 3457381)) (node (node (lf 15235113123) (lf 981884780365283382) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 747682203089190920) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 999900284157935664) (lf 16175194289) (lf 16175194289)) (lf 1026904286984699928))) (node (node (node (lf 1400971) (lf 1080992562758418538) (lf 1400971) (lf 1400971)) (node (lf 1466533) (lf 139646433034304) (lf 1466533) (lf 1466533)) (node (lf 16711950489) (lf 6125012663782550487052) (lf 16711950489) (lf 16711950489)) (lf 3514795)) (node (node (lf 14161240211) (lf 8486529178191163850776) (lf 14161240211) (lf 14161240211)) (node (lf 139650795946142) (lf 1117021358502264904) (lf 139650795946142) (lf 139650795946142)) (node (lf 15369789603) (lf 7305703368091958116372) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 6375596059) (lf 131955623329876) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 111058526748680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 828759099197227040) (lf 130857656139946) (lf 130857656139946)) (lf 3457393)) (node (node (lf 1035927981061849222) (lf 8855419040162426601526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901350691461298454544) (lf 882795691481792520) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 999913478834339920) (lf 2023651) (lf 2023651)) (lf 13690830859))))) (node (node (node (node (node (lf 155653) (lf 15301959780) (lf 155653) (lf 155653)) (node (lf 3288653833) (lf 9150611981338590085174) (lf 3288653833) (lf 3288653833)) (node (lf 132505178579089) (lf 101166210138120) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 8781560015069509140550) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 100065759117336) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416491669) (lf 981901273039798336) (lf 12416491669) (lf 12416491669)) (node (lf 52232909905995) (lf 7674539165976971395084) (lf 52232909905995) (lf 52232909905995)) (lf 3227913)) (node (node (lf 10182981044251920580612) (lf 9372062965723380514840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 175926223028256) (lf 8043735291414593568844) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 891813891221798932) (lf 15772442787) (lf 15772442787)) (lf 3195205)) (node (node (lf 10805829783) (lf 126458467762266) (lf 10805829783) (lf 10805829783)) (node (lf 120410282221763) (lf 101166881923120) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 936849888300892192) (lf 7315742821) (lf 7315742821)) (lf 3473779))) (node (node (node (lf 1597575) (lf 9328721984) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 119852807815226) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1071953475719790600) (lf 14295916691) (lf 14295916691)) (lf 17114783975)) (node (node (lf 1302667) (lf 8043600154838469885976) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 1053967664244621376) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869901) (lf 7010555458514021908492) (lf 6241869901) (lf 6241869901)) (lf 3211543)) (node (node (lf 12282159251) (lf 13690830906) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 9150611993433217990732) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 6125057705276382412822) (lf 65427854647335) (lf 65427854647335)) (lf 3244369)) (node (node (lf 6509830161) (lf 136354877866086) (lf 6509830161) (lf 6509830161)) (node (lf 100344827939107644646129676) (lf 1071933684510195720) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826438291503) (lf 936849888569327652) (lf 69826438291503) (lf 69826438291503)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 981896878281670732) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 1144030862041055290) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 999906875724562440) (lf 14295802005) (lf 14295802005)) (lf 1007675)) (node (node (lf 3288473609) (lf 1035911484024553496) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651925142) (lf 1008922871206674504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 7674539170375017906196) (lf 140202833862875) (lf 140202833862875)) (lf 3277089)) (node (node (lf 12416458905) (lf 15704342592) (lf 12416458905) (lf 12416458905)) (node (lf 125908377182403) (lf 8855473099850629562452) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 7674728322658879438870) (lf 135805726941383) (lf 135805726941383)) (lf 3244383)) (node (node (lf 3422871587) (lf 100060390490166) (lf 3422871587) (lf 3422871587)) (node (lf 6375989323) (lf 720658405899026440) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 7305793449980110340134) (lf 140203773452495) (lf 140203773452495)) (lf 119855827861515))) (node (node (node (lf 1630343) (lf 1053965467167572064) (lf 1630343) (lf 1630343)) (node (lf 16107577488) (lf 1117024657037197370) (lf 16107577488) (lf 16107577488)) (node (lf 16577716375) (lf 7010429357724455305228) (lf 16577716375) (lf 16577716375)) (lf 140204243140798)) (node (node (lf 1812127763) (lf 8486457120597125791768) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244535) (lf 1053965465221333064) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025113761) (lf 828753600833699860) (lf 123710025113761) (lf 123710025113761)) (lf 3359035)) (node (node (lf 6241394709) (lf 123158993305676) (lf 6241394709) (lf 6241394709)) (node (lf 12027736546106405347334) (lf 9150621011627589025888) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084331) (lf 936849887898239002) (lf 61030211084331) (lf 61030211084331)) (lf 3391851)) (node (node (lf 15369281669) (lf 1080963973643829302) (lf 15369281669) (lf 15369281669)) (node (lf 53331750412361) (lf 747685501624123400) (lf 53331750412361) (lf 53331750412361)) (node (lf 958515) (lf 882809992917844030) (lf 958515) (lf 958515)) (lf 1116976279800709144)))) (node (node (node (node (lf 548875) (lf 16107233392) (lf 548875) (lf 548875)) (node (lf 58827831894059) (lf 9150666024534118629430) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080978823360118928) (lf 909818389160312840) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 958549)) (node (node (lf 253969) (lf 112160387203096) (lf 253969) (lf 253969)) (node (lf 34638307680295) (lf 1117009263874179136) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961242) (lf 7010483400919983849484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195149)) (node (node (lf 14295441557) (lf 112162400469046) (lf 14295441557) (lf 14295441557)) (node (lf 4765294659) (lf 8634031101774372962380) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 7305793440084505690132) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3227975)) (node (node (lf 12819095707) (lf 139652607492186) (lf 12819095707) (lf 12819095707)) (node (lf 8634004080183119200394) (lf 693631310173929480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315693645) (lf 7674728328156437577760) (lf 7315693645) (lf 7315693645)) (lf 3375481))) (node (node (node (lf 1335443) (lf 139646432968715) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 128649974579258) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 111063023042568) (lf 14698569923) (lf 14698569923)) (lf 16577781943)) (node (node (lf 1433735) (lf 83567179153432) (lf 1433735) (lf 1433735)) (node (lf 135802505339063) (lf 1117021358502264896) (lf 135802505339063) (lf 135802505339063)) (node (lf 794717) (lf 936849886958714892) (lf 794717) (lf 794717)) (lf 3326231)) (node (node (lf 18143619768341) (lf 15301640250) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505150531) (lf 9150639015030982262860) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911075) (lf 6494001593950499291158) (lf 16040911075) (lf 16040911075)) (lf 3391829)) (node (node (lf 123705863954585) (lf 139653681234026) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912724033677) (lf 738671705165299720) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361574202983892762670) (lf 7674737337554715590692) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 1008922874092453972) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 1144034160575987770) (lf 4362477615) (lf 4362477615)) (node (lf 1728663) (lf 1071965570347876360) (lf 1728663) (lf 1728663)) (lf 1711434936395595868)) (node (node (lf 5436219409) (lf 1143997876692058136) (lf 5436219409) (lf 5436219409)) (node (lf 12416639129) (lf 1080980466318344264) (lf 12416639129) (lf 12416639129)) (node (lf 14967070879) (lf 7010483405318030360596) (lf 14967070879) (lf 14967070879)) (lf 3375401)) (node (node (lf 50031738740763) (lf 13690830920) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 9150666041026793046100) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 828750302701420570) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375457)) (node (node (lf 11476967587) (lf 1026920777310011446) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 101165136265224) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 8781559997477323096102) (lf 1974385) (lf 1974385)) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 1144037459715145824) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 116553870278720) (lf 1466531) (lf 1466531)) (node (lf 2040021) (lf 7674512144379207122956) (lf 2040021) (lf 2040021)) (lf 3227907)) (node (node (lf 10403094675) (lf 8634058094784834912280) (lf 10403094675) (lf 10403094675)) (node (lf 96111964126363120197550110) (lf 1053967664244621384) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 7674593213570546450452) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 1302559) (lf 131955086458956) (lf 1302559) (lf 1302559)) (node (lf 44535120453701) (lf 8855491124144743727206) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261412394) (lf 828752502127362080) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342701)) (node (node (lf 6912598055) (lf 8265060179407863906358) (lf 6912598055) (lf 6912598055)) (node (lf 62127843418129) (lf 882793492458504200) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 936856486981271620) (lf 974899) (lf 974899)) (lf 12214951990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046683659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 116553870213178) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 855777391849848840) (lf 6107603027) (lf 6107603027)) (lf 8121147447)) (node (node (lf 647199) (lf 126454038577176) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 1117012562409111616) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245001371) (lf 6125057699778824273932) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 84022336846697872777953286) (lf 125356540198966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6644359235) (lf 8634058123372137234508) (lf 6644359235) (lf 6644359235)) (node (lf 15369789605) (lf 7674737328758622568468) (lf 15369789605) (lf 15369789605)) (lf 3195211)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 765688905285599240) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7674593222366639472676) (lf 69826572574827) (lf 69826572574827)) (lf 3473785))) (node (node (node (lf 1089541) (lf 116557561364552) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 1080976068271767610) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509879364) (lf 882809985133166600) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 206716307161204)) (node (node (lf 1695919) (lf 1080947480969297944) (lf 1695919) (lf 1695919)) (node (lf 105015642841255) (lf 954875276826345544) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 7305586274501646270484) (lf 1826911) (lf 1826911)) (lf 3195163)) (node (node (lf 1261025489527668744) (lf 17046683706) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 55531042086981) (lf 8412697198885266473044) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 828759098526138390) (lf 16040911047) (lf 16040911047)) (lf 3539285)) (node (node (lf 123156108132504) (lf 100059853570102) (lf 123156108132504) (lf 123156108132504)) (node (lf 112713499443340) (lf 855765297221763080) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192090799) (lf 7674638259462424887334) (lf 132507192090799) (lf 132507192090799)) (lf 3473791))) (node (node (node (lf 882795696851353733) (lf 1080980468130512980) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7583834161) (lf 1053967664244621370) (lf 7583834161) (lf 7583834161)) (node (lf 2023623) (lf 5534689831825006821388) (lf 2023623) (lf 2023623)) (lf 14093884496544902529086)) (node (node (lf 11879587985) (lf 1026904284635660312) (lf 11879587985) (lf 11879587985)) (node (lf 34638576115755) (lf 1026940568519524424) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 6125057704176870785044) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 119857371897994) (lf 15301640264) (lf 119857371897994) (lf 119857371897994)) (node (lf 1026937276495052932) (lf 9150612001129799385178) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081637) (lf 7674566195271317061658) (lf 16712081637) (lf 16712081637)) (lf 3375461)) (node (node (lf 12013854883) (lf 1144014369366474806) (lf 12013854883) (lf 12013854883)) (node (lf 16040730831) (lf 999881586956746760) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792661942320) (lf 882806693846089776) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 954846692946640920))) (node (node (node (lf 614411) (lf 1117019160485757030) (lf 614411) (lf 614411)) (node (lf 1515699) (lf 126450682888256) (lf 1515699) (lf 1515699)) (node (lf 2039961) (lf 6493929530858903093260) (lf 2039961) (lf 2039961)) (lf 3350935)) (node (node (lf 12013723795) (lf 8634085116382599184408) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 1117019159478976584) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504023779) (lf 828755799856988180) (lf 15504023779) (lf 15504023779)) (lf 3309887)) (node (node (lf 6375612447) (lf 123159530176596) (lf 6375612447) (lf 6375612447)) (node (lf 1477224663142137864) (lf 81372115009544) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407411765419) (lf 7231871362397781671968) (lf 131407411765419) (lf 131407411765419)) (lf 3285391)) (node (node (lf 127005875298467) (lf 9150539923744552026166) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553310987325458780586000) (lf 999887084514967560) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 936857586492899398) (lf 811059) (lf 811059)) (lf 1105992)))) (node (node (node (node (lf 1335429) (lf 131950455947322) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 131948912050234) (lf 128654337392778) (lf 128654337392778)) (node (lf 12470404363979179180050) (lf 891809487940616200) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 17114800375)) (node (node (lf 1187975) (lf 819738698957897752) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 1053965465221333056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489179290) (lf 7231871351402665394188) (lf 122060489179290) (lf 122060489179290)) (lf 3326223)) (node (node (lf 10268893331) (lf 136351656640566) (lf 10268893331) (lf 10268893331)) (node (lf 15235326147) (lf 9150593979034708475980) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 6125039690877872898070) (lf 61029808365639) (lf 61029808365639)) (lf 3342667)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (node (lf 59928551710789) (lf 891789696731021320) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 7674638258362913259556) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 128652189450312) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 1035944469373550650) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509764628) (lf 999903577189629960) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2039993)) (node (node (lf 2214731789) (lf 954846689523925016) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322663) (lf 1053954470104891464) (lf 135802505322663) (lf 135802505322663)) (node (lf 12913153249393756454942) (lf 828747003763834900) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440925)) (node (node (lf 10805780631) (lf 14630469696) (lf 10805780631) (lf 10805780631)) (node (lf 97926681115941660810297348) (lf 9371927890719907987540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 891813891356016662) (lf 15503777959) (lf 15503777959)) (lf 3473755)) (node (node (lf 1335331) (lf 1035927976698921014) (lf 1335331) (lf 1335331)) (node (lf 5436465223) (lf 936830091722391560) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 909828290939273254) (lf 140203907735727) (lf 140203907735727)) (lf 100064618266635))) (node (node (node (lf 319495) (lf 1035947770123173978) (lf 319495) (lf 319495)) (node (lf 16107577518) (lf 1144040757645852730) (lf 16107577518) (lf 16107577518)) (node (lf 14967005335) (lf 6124985642184786214924) (lf 14967005335) (lf 14967005335)) (lf 140204310257855)) (node (node (lf 1204243) (lf 9150503878454858579992) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 1117012562409111624) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457348640) (lf 7674584206371291693076) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359031)) (node (node (lf 2214813709) (lf 16643981384) (lf 2214813709) (lf 2214813709)) (node (lf 56629748359235) (lf 9150639022727563657306) (lf 56629748359235) (lf 56629748359235)) (node (lf 16644882660) (lf 828759098794573850) (lf 16644882660) (lf 16644882660)) (lf 3506533)) (node (node (lf 8338730055520019054755) (lf 1008906378532159542) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 101165404733448) (lf 14966972615) (lf 14966972615)) (node (lf 132507191877809) (lf 1071957878195994672) (lf 132507191877809) (lf 132507191877809)) (lf 1035911486239457304))) (node (node (node (lf 1663115) (lf 1117021359777448042) (lf 1663115) (lf 1663115)) (node (lf 1466517) (lf 954875276826345536) (lf 1466517) (lf 1466517)) (node (lf 136354475966616) (lf 828747003226963980) (lf 136354475966616) (lf 136354475966616)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 9150611964845915668504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019320927797406) (lf 1144042956669141064) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772475619) (lf 7453277320681902964756) (lf 15772475619) (lf 15772475619)) (lf 3440961)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 666609718516678668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 7231916398394055458848) (lf 130857655943338) (lf 130857655943338)) (lf 3482023)) (node (node (lf 1035927981531652230) (lf 9150566945342316298294) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123709085573325) (lf 891802890870751240) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 1071971072872398928) (lf 2023635) (lf 2023635)) (lf 13691347020))))) (node (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 8855473083357955145782) (lf 3288637449) (lf 3288637449)) (node (lf 132506252353681) (lf 855775192826560520) (lf 132506252353681) (lf 132506252353681)) (lf 135255098540210)) (node (node (lf 112159850864778) (lf 10201022488) (lf 112159850864778) (lf 112159850864778)) (node (lf 1351829) (lf 1008922871206674496) (lf 1351829) (lf 1351829)) (node (lf 52232909905947) (lf 6051252709085342334988) (lf 52232909905947) (lf 52232909905947)) (lf 3260681)) (node (node (lf 10268876947) (lf 12214288438) (lf 10268876947) (lf 10268876947)) (node (lf 1441187619047604256) (lf 8265096220299510841420) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 909828289731313684) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 12819112095) (lf 128657491050586) (lf 12819112095) (lf 12819112095)) (node (lf 129206375243971) (lf 936845487368699952) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 999900283084193824) (lf 7315742797) (lf 7315742797)) (lf 3506547))) (node (node (node (lf 1204363) (lf 116557561364544) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 123151745351738) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 104465953177608) (lf 1794259) (lf 1794259)) (lf 2089207)) (node (node (lf 1433739) (lf 8264961083723387158552) (lf 1433739) (lf 1433739)) (node (lf 101717107957911) (lf 1117018059967332416) (lf 101717107957911) (lf 101717107957911)) (node (lf 761947) (lf 7231916387398939181068) (lf 761947) (lf 761947)) (lf 3227927)) (node (node (lf 12282224791) (lf 14227767354) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 8855473095452583051340) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219142) (lf 6493992586751244533782) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3342673)) (node (node (lf 6510092321) (lf 139653412798566) (lf 6510092321) (lf 6510092321)) (node (lf 114912724082885) (lf 675621309442588680) (lf 114912724082885) (lf 114912724082885)) (node (lf 110620845065368920025317422) (lf 999900283352629284) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 1026932874287022156) (lf 4630814725) (lf 4630814725)) (node (lf 16040452263) (lf 1008926169741606970) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 1071964470836232200) (lf 117112082825364) (lf 117112082825364)) (lf 1007725)) (node (node (lf 5435957257) (lf 1053925882802470936) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 1026937269984591944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114603743) (lf 6051252713483388846100) (lf 17114603743) (lf 17114603743)) (lf 3227943)) (node (node (lf 828750302635278484) (lf 16107044928) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125908377247941) (lf 9150621005030519259220) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 7674737329858134196246) (lf 135805726941351) (lf 135805726941351)) (lf 3277151)) (node (node (lf 6644097059) (lf 918834384642506806) (lf 6644097059) (lf 6644097059)) (node (lf 7449731147) (lf 738672804676943880) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 7674728331454972461094) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 123154362793995))) (node (node (node (lf 1677860873) (lf 1080987064931844192) (lf 1677860873) (lf 1677860873)) (node (lf 1466419) (lf 1144046255204073530) (lf 1466419) (lf 1466419)) (node (lf 16577519767) (lf 7231790286609372577804) (lf 16577519767) (lf 16577519767)) (lf 140203706269886)) (node (node (lf 5570224147) (lf 8634031073187070640152) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956091) (lf 1117015860944044104) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101206689) (lf 7231871355800711905300) (lf 15101206689) (lf 15101206689)) (lf 3391803)) (node (node (lf 6241394701) (lf 125358016593996) (lf 6241394701) (lf 6241394701)) (node (lf 12027736546106338197510) (lf 9150666047623862812768) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 999900282681540634) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)) (node (node (lf 125355399856260) (lf 1116992771199664182) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395977) (lf 792721498568917000) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007735) (lf 891817192172601406) (lf 1007735) (lf 1007735)) (lf 1143997877296545816)))) (node (node (node (node (lf 286739) (lf 16107266160) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 9372026953419035902006) (lf 58827831861283) (lf 58827831861283)) (node (lf 1080987069898670224) (lf 936839987327189000) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023543)) (node (node (lf 385041) (lf 119856968712216) (lf 385041) (lf 385041)) (node (lf 34638307680279) (lf 1144030862041055296) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357895706) (lf 7231844329804901122060) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244301)) (node (node (lf 14295408773) (lf 116560447045686) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 8855392030659290234956) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076771388835266596) (lf 7674728321559367811092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743)) (node (node (lf 14966579355) (lf 125359358771296) (lf 14966579355) (lf 14966579355)) (node (lf 8634058124478226456714) (lf 720652908340805640) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13429734148749317144652) (lf 8191237162221244547104) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408249))) (node (node (node (lf 1597587) (lf 112159246352456) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 131948912115770) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 114361557975048) (lf 14698569875) (lf 14698569875)) (lf 2023607)) (node (node (lf 1695879) (lf 83567716024344) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 1117024657037197376) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 999900281742016524) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 13745439023113) (lf 15704342586) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 9150666036628746534988) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007367) (lf 828753600967917590) (lf 15504007367) (lf 15504007367)) (lf 3424597)) (node (node (lf 123705863905425) (lf 136355548954736) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968260804) (lf 747678904554258440) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507192090855) (lf 828755801064947750) (lf 132507192090855) (lf 132507192090855)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1026937272333533268) (lf 11074183301) (lf 11074183301)) (node (lf 7583703087) (lf 1035951066443415610) (lf 7583703087) (lf 7583703087)) (node (lf 1827015) (lf 936859778536783880) (lf 1827015) (lf 1827015)) (lf 2089087)) (node (node (lf 10805715085) (lf 954846689523990552) (lf 10805715085) (lf 10805715085)) (node (lf 16711622839) (lf 1117009263874179144) (lf 16711622839) (lf 16711622839)) (node (lf 17114587343) (lf 7231844334202947633172) (lf 17114587343) (lf 17114587343)) (lf 3424553)) (node (node (lf 50031738707987) (lf 14227767368) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026937276964839618) (lf 9372062998708729348180) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175128805) (lf 7010483408616565243930) (lf 16175128805) (lf 16175128805)) (lf 3408225)) (node (node (lf 12013838499) (lf 1035927976698970166) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 882787994900283400) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 828759099868315690) (lf 62129856716849) (lf 62129856716849)) (lf 819738704125280280))) (node (node (node (lf 106507) (lf 1117018061242564708) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 119852807815232) (lf 1466515) (lf 1466515)) (node (lf 1745049) (lf 8191020978444014092300) (lf 1745049) (lf 1745049)) (lf 3260675)) (node (node (lf 12013707411) (lf 9150566928849641881624) (lf 12013707411) (lf 12013707411)) (node (lf 96114251522628260181950494) (lf 1080989262411497544) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 8191102047635353419796) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 2214846491) (lf 136353133035596) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 9150666053121420951658) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 7674584212968361459744) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3162479)) (node (node (lf 6912663591) (lf 9371864823832450269238) (lf 6912663591) (lf 6912663591)) (node (lf 62128917192777) (lf 891800691847462920) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007715) (lf 999906881764573252) (lf 1007715) (lf 1007715)) (lf 475143)))) (node (node (node (node (lf 1106053) (lf 100064618414134) (lf 1106053) (lf 1106053)) (node (lf 95668988559498) (lf 119852807749690) (lf 95668988559498) (lf 95668988559498)) (node (lf 5704933443) (lf 101166881308680) (lf 5704933443) (lf 5704933443)) (lf 8523800679)) (node (node (lf 647215) (lf 128653061865496) (lf 647215) (lf 647215)) (node (lf 65424633159703) (lf 1144034160575987776) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 6493992581253686394892) (lf 120410684874907) (lf 120410684874907)) (lf 3244303)) (node (node (lf 10256524826167014998022) (lf 126456051843126) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13356277955) (lf 9150566957436944203852) (lf 13356277955) (lf 13356277955)) (node (lf 15369543845) (lf 8191246162823429537812) (lf 15369543845) (lf 15369543845)) (lf 3244363)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 44535388921925) (lf 792710503452475400) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929871) (lf 828755800930730020) (lf 62129856929871) (lf 62129856929871)) (lf 3506553))) (node (node (node (lf 872488965) (lf 123154362794056) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1117004865827602490) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879316) (lf 891817184522125320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 206716307161204)) (node (node (lf 7600842271574581133446) (lf 1116976278525132824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015642841239) (lf 981896874993221704) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 8191029990041315360788) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 88520954929301) (lf 589888) (lf 88520954929301) (lf 88520954929301)) (node (lf 55530505150469) (lf 8486484175180238897236) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040911015) (lf 7231916392896497319958) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 123156108132496) (lf 100060390441014) (lf 123156108132496) (lf 123156108132496)) (node (lf 114362968211596) (lf 882786895388639240) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203907735783) (lf 855785095410728998) (lf 140203907735783) (lf 140203907735783)) (lf 3506559))) (node (node (node (lf 1105927) (lf 1117009265149542484) (lf 1105927) (lf 1105927)) (node (lf 7583703057) (lf 1117018059967332410) (lf 7583703057) (lf 7583703057)) (node (lf 1630359) (lf 5682263784414951669772) (lf 1630359) (lf 1630359)) (lf 14093884496544902398014)) (node (node (lf 14027071633) (lf 1035911484024619032) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 1035947767908483144) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 6493992585651732906004) (lf 53332689952801) (lf 53332689952801)) (lf 3260715)) (node (node (lf 119857170497674) (lf 15435874376) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172895966150788) (lf 8855473103149164445786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355549855972) (lf 828752501724708890) (lf 136355549855972) (lf 136355549855972)) (lf 3391845)) (node (node (lf 15235080355) (lf 918834384642572342) (lf 15235080355) (lf 15235080355)) (node (lf 13893198023) (lf 1071939182068416520) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792527724592) (lf 891813893100847152) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 981868290710913048))) (node (node (node (lf 1155211) (lf 1117019160754192486) (lf 1155211) (lf 1155211)) (node (lf 12416606373) (lf 128649974579264) (lf 12416606373) (lf 12416606373)) (node (lf 15101239449) (lf 7231799293808627335180) (lf 15101239449) (lf 15101239449)) (lf 3449251)) (node (node (lf 14161207443) (lf 8855446045267516456984) (lf 14161207443) (lf 14161207443)) (node (lf 139650796011694) (lf 1144040757645852744) (lf 139650796011694) (lf 139650796011694)) (node (lf 15772459235) (lf 828759098391920660) (lf 15772459235) (lf 15772459235)) (lf 3350935)) (node (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 12348989448) (lf 1663051) (lf 1663051)) (node (lf 129207851638955) (lf 7305658338692754096160) (lf 129207851638955) (lf 129207851638955)) (lf 3309935)) (node (node (lf 819750800901554310) (lf 9371900852629469298742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901283135817486237712) (lf 1071944679626637320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 999907981276201030) (lf 679987) (lf 679987)) (lf 1138760)))) (node (node (node (node (lf 1597573) (lf 131950724382778) (lf 1597573) (lf 1597573)) (node (lf 1053937981793255562) (lf 136347495432250) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1745107) (lf 909823886718533640) (lf 1745107) (lf 1745107)) (lf 16712130791)) (node (node (lf 1302673) (lf 819738699360550936) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 1080987063388209216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410617757850) (lf 7453232280287582666764) (lf 120410617757850) (lf 120410617757850)) (lf 3178773)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (node (lf 13624729795) (lf 9371954907919625748556) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 6493974572352735019030) (lf 56631493189671) (lf 56631493189671)) (lf 3490125)) (node (node (lf 4362346521) (lf 136354743648356) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 909804095508938760) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 855785095276511268) (lf 69826438324327) (lf 69826438324327)) (lf 3375485))) (node (node (node (lf 1409392645) (lf 136348770959432) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 1053958868151468090) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 1071961172301299720) (lf 14295916741) (lf 14295916741)) (lf 1040507)) (node (node (lf 3288473613) (lf 981868287690801176) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 1080976068271767624) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424664121374) (lf 7010456383720266088468) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490077)) (node (node (lf 12416393367) (lf 15033172032) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115943860034904068) (lf 8486511196778003169364) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526599) (lf 936849887629803542) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 2617548835) (lf 1080963973643714614) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 999880487445102600) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 936849888703545382) (lf 140203773485287) (lf 140203773485287)) (lf 9060286475))) (node (node (node (lf 581639) (lf 1080983766396960858) (lf 581639) (lf 581639)) (node (lf 131953275027600) (lf 1080992560946430010) (lf 131953275027600) (lf 131953275027600)) (node (lf 14161600663) (lf 6272559594774731063308) (lf 14161600663) (lf 14161600663)) (lf 140203773386943)) (node (node (lf 1543675923) (lf 9371864807339775852568) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 1144034160575987784) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401323032608) (lf 8191093040436098662420) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408183)) (node (node (lf 6241394715) (lf 17046683720) (lf 6241394715) (lf 6241394715)) (node (lf 56630151028807) (lf 9371999951612480929882) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644964582) (lf 882806692369694746) (lf 16644964582) (lf 16644964582)) (lf 3424615)) (node (node (lf 1351717) (lf 1026920777310076982) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 882790193923571720) (lf 16040714439) (lf 16040714439)) (node (lf 16174948529) (lf 7305793455477668479024) (lf 16174948529) (lf 16174948529)) (lf 1053925884748972056))) (node (node (node (lf 1155085) (lf 1117024658043895920) (lf 1155085) (lf 1155085)) (node (lf 12013838485) (lf 981896874993221696) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 7010456379322219577356) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 1220629) (lf 9150620972045170425880) (lf 1220629) (lf 1220629)) (node (lf 1144019320927797406) (lf 1117024657037197384) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007363) (lf 7674638249566820237332) (lf 15504007363) (lf 15504007363)) (lf 3473729)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 666609718919331852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 855785095008075808) (lf 129207784521898) (lf 129207784521898)) (lf 3359091)) (node (node (lf 8486322024707295297670) (lf 9371927874227233570870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353743) (lf 936838887815544840) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023603) (lf 7305793463174249873470) (lf 2023603) (lf 2023603)) (lf 14228185172))))) (node (node (node (node (node (lf 155659) (lf 15704580202) (lf 155659) (lf 155659)) (node (lf 162730942447652) (lf 9371981917422762115126) (lf 162730942447652) (lf 162730942447652)) (node (lf 1080987069898670284) (lf 882796790993436680) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 991349)) (node (node (lf 112159649513604) (lf 10201071640) (lf 112159649513604) (lf 112159649513604)) (node (lf 101167016476820) (lf 1035944469373550656) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232909840411) (lf 6125039685380314759180) (lf 52232909840411) (lf 52232909840411)) (lf 3326217)) (node (node (lf 14295408787) (lf 12214337590) (lf 14295408787) (lf 14295408787)) (node (lf 175926222913568) (lf 8412670172889455689804) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382426180) (lf 936849887495585812) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162439)) (node (node (lf 14966595743) (lf 131956025983066) (lf 14966595743) (lf 14966595743)) (node (lf 129207314784459) (lf 666609712007053320) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194661) (lf 1071957877122252832) (lf 7584194661) (lf 7584194661)) (lf 3539315))) (node (node (node (lf 1335435) (lf 123154362794048) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 125351037042746) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 107764488110088) (lf 1728707) (lf 1728707)) (lf 17114783927)) (node (node (lf 1695883) (lf 8412535036313332006936) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 1144039658134208576) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 882806691430170636) (lf 6510321749) (lf 6510321749)) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 14630469690) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1613893) (lf 9371981929517390020684) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 828752501456273430) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342675)) (node (node (lf 53330676293657) (lf 131957099724906) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724082829) (lf 693635708220506120) (lf 114912724082829) (lf 114912724082829)) (node (lf 110621361578709332567638062) (lf 7305793448880598712356) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 1117004865827602439) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 1026940568519524410) (lf 16040583343) (lf 16040583343)) (node (lf 1827027) (lf 909835981346619400) (lf 1827027) (lf 1827027)) (lf 958573)) (node (node (lf 3288604689) (lf 1080947480969347096) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651826838) (lf 1035944469373550664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321375) (lf 6125039689778361270292) (lf 15101321375) (lf 15101321375)) (lf 3260711)) (node (node (lf 1269787) (lf 16643981376) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 8855491114249139077204) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 6051252716781923729434) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 3422904355) (lf 954863182198341686) (lf 3422904355) (lf 3422904355)) (node (lf 6375989319) (lf 747680004065902600) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 8191237165519779430438) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 126452897726475))) (node (node (node (lf 4899086345) (lf 1117015861950873696) (lf 4899086345) (lf 4899086345)) (node (lf 3959873587) (lf 1144050653250650170) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568218308758) (lf 7305577262904345001996) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1148553160883421374)) (node (node (lf 5570256915) (lf 9150539907251877609496) (lf 5570256915) (lf 5570256915)) (node (lf 69823350956087) (lf 1144037459110920264) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709957996704) (lf 7305658332095684329492) (lf 123709957996704) (lf 123709957996704)) (lf 3440955)) (node (node (lf 1279072873855795220) (lf 126457528238156) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 15503777987) (lf 9372063005305799114848) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176133265261609034) (lf 6125057710773940551712) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)) (node (node (lf 1368103) (lf 1144014369366540342) (lf 1368103) (lf 1368103)) (node (lf 62127843418185) (lf 101165807435784) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 936853188446388286) (lf 974947) (lf 974947)) (lf 12214255623)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 10994520702000933650442) (lf 9372062982216054931510) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1080987069898653840) (lf 999890383049900040) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523817079)) (node (node (lf 647185) (lf 123155503644696) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 1026940568519524416) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584816600607743361050) (lf 7305631306099873546252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326221)) (node (node (lf 954846693886673028) (lf 119858981978166) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382180388) (lf 8191237155624174780436) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3342663)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (node (lf 8634058123378647646346) (lf 738667307118723080) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 1597603) (lf 116553870278663) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 136347495497786) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 122058139484168) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 1433759) (lf 1035911484024504344) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1144046255204073536) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 828744804740546580) (lf 761941) (lf 761941)) (lf 3490073)) (node (node (lf 18143619768329) (lf 16107044922) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505183301) (lf 9372062994310682837068) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 7231871356900223533078) (lf 15504007335) (lf 15504007335)) (lf 3473749)) (node (node (lf 88521290481808) (lf 139654083887216) (lf 88521290481808) (lf 88521290481808)) (node (lf 936861435992506508) (lf 792714901499052040) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203907735787) (lf 828759099599880230) (lf 140203907735787) (lf 140203907735787)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 1035944471588290644) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446959) (lf 1117015860944044090) (lf 62126769446959) (lf 62126769446959)) (node (lf 2023647) (lf 1071967769371164680) (lf 2023647) (lf 2023647)) (lf 69826438225983)) (node (node (lf 11879456909) (lf 981868287690866712) (lf 11879456909) (lf 11879456909)) (node (lf 16711622809) (lf 1144030862041055304) (lf 16711622809) (lf 16711622809)) (node (lf 17114587295) (lf 7305631310497920057364) (lf 17114587295) (lf 17114587295)) (lf 3162411)) (node (node (lf 85232590957989897410068490) (lf 14630469704) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 954875284410613892) (lf 8855446081551400173658) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16711999717) (lf 7231844337501482516506) (lf 16711999717) (lf 16711999717)) (lf 3490145)) (node (node (lf 15235063971) (lf 1080963973643763766) (lf 15235063971) (lf 15235063971)) (node (lf 14027448519) (lf 891795194289242120) (lf 14027448519) (lf 14027448519)) (node (lf 1657386792662171728) (lf 936849888971980842) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 83571943997464))) (node (node (node (lf 221195) (lf 1080990363466727526) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 123151745351744) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 8781316788803793485836) (lf 2040033) (lf 2040033)) (lf 3318163)) (node (node (lf 14161191059) (lf 8412724187497681911832) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 1117018059967332424) (lf 140200551833775) (lf 140200551833775)) (node (lf 6778806339) (lf 8781397857995132813332) (lf 6778806339) (lf 6778806339)) (lf 3162431)) (node (node (lf 2214846487) (lf 139651667968076) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 9372063014101892137072) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962059) (lf 6494001599448057430048) (lf 131407411962059) (lf 131407411962059)) (lf 3244399)) (node (node (lf 88859811120685952352403462) (lf 8043735279319965663286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750363153) (lf 909815090625380360) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007699) (lf 1071964475802632260) (lf 1007699) (lf 1007699)) (lf 475147)))) (node (node (node (node (lf 1138821) (lf 1008906381149601846) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 125351036977210) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933395) (lf 855780690384781320) (lf 5704933395) (lf 5704933395)) (lf 8523800631)) (node (node (lf 81605370723245044590002182) (lf 131951596797976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437260579116744491030) (lf 1026943867054456896) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489244874) (lf 6494001588452941152268) (lf 122060489244874) (lf 122060489244874)) (lf 3260687)) (node (node (lf 10256632915856673923078) (lf 128655075131446) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 13624713411) (lf 9371927886321861476428) (lf 13624713411) (lf 13624713411)) (node (lf 125909249589412) (lf 8781541973183208931348) (lf 125909249589412) (lf 125909249589412)) (lf 3260747)) (node (node (lf 4362346527) (lf 139653010145376) (lf 4362346527) (lf 4362346527)) (node (lf 51132727140427) (lf 101164465094664) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826572574823) (lf 828759099465662500) (lf 69826572574823) (lf 69826572574823)) (lf 3539321))) (node (node (node (lf 1409359877) (lf 125353386082376) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 1144026463994478650) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 909831583300042760) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 25233924212)) (node (node (lf 1187857) (lf 1143997876692008984) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 1008918473160097864) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701903) (lf 6051225691885624573972) (lf 69825498701903) (lf 69825498701903)) (lf 3375389)) (node (node (lf 10268893333) (lf 13690830912) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 8855419056655101018196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 7674638250666331865110) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 1008894837821472912) (lf 954863182198292534) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1695823) (lf 891794094777597960) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 882806693175001126) (lf 132507192058063) (lf 132507192058063)) (lf 3539327))) (node (node (node (lf 73735) (lf 1008926172358901850) (lf 73735) (lf 73735)) (node (lf 62126769446929) (lf 1080990361923141690) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023575) (lf 5903624713299868942348) (lf 2023575) (lf 2023575)) (lf 140204310388959)) (node (node (lf 14027202705) (lf 1116976278525247512) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 1053962166686400584) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555735073) (lf 828752501322055700) (lf 53332555735073) (lf 53332555735073)) (lf 3309867)) (node (node (lf 981871590588432522) (lf 15704342600) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839556) (lf 9150621008329054142554) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355549855972) (lf 828753601236353050) (lf 136355549855972) (lf 136355549855972)) (lf 3424613)) (node (node (lf 12013887651) (lf 954863182198407222) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 720660604922314760) (lf 14966972619) (lf 14966972619)) (node (lf 16175194321) (lf 936849889374634032) (lf 16175194321) (lf 16175194321)) (lf 1008889888475185176))) (node (node (node (lf 1269899) (lf 1080992562489983082) (lf 1269899) (lf 1269899)) (node (lf 12416606357) (lf 136347495497792) (lf 12416606357) (lf 12416606357)) (node (lf 16711852185) (lf 6051225687487578062860) (lf 16711852185) (lf 16711852185)) (lf 3482023)) (node (node (lf 12013756563) (lf 9150593950447406153752) (lf 12013756563) (lf 12013756563)) (node (lf 139650796011678) (lf 1080992560946430024) (lf 139650796011678) (lf 139650796011678)) (node (lf 15369789635) (lf 7231916391796985692180) (lf 15369789635) (lf 15369789635)) (lf 3375425)) (node (node (lf 4228112411) (lf 128657088397396) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 12349038600) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 7674593220167616217120) (lf 130857656139978) (lf 130857656139978)) (lf 3342703)) (node (node (lf 1035923583015338118) (lf 8412697182392592056374) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 101553901350691461298487312) (lf 101166075904008) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 1071965575314260038) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13690830855)))) (node (node (node (node (lf 1204359) (lf 9060286528) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 112155286896698) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 936845484885409800) (lf 14698586323) (lf 14698586323)) (lf 2040055)) (node (node (lf 1433745) (lf 819738699897421848) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503480342) (lf 1117015860944044096) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321755) (lf 8781397853597086302220) (lf 6510321755) (lf 6510321755)) (lf 3195157)) (node (node (lf 12282175639) (lf 524346) (lf 12282175639) (lf 12282175639)) (node (lf 14161600707) (lf 8634103159368411021388) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 828750302432985110) (lf 65428391780423) (lf 65428391780423)) (lf 3178833)) (node (node (lf 6509830169) (lf 139653278580836) (lf 6509830169) (lf 6509830169)) (node (lf 44535388872717) (lf 936825693675814920) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833839) (lf 882806693040783396) (lf 61030076833839) (lf 61030076833839)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 954875280248963148) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 1080980466318344250) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 909834881834975240) (lf 14295916693) (lf 14295916693)) (lf 1007723)) (node (node (lf 5435957261) (lf 1008889885857677336) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1117004865827602504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932668928030) (lf 7231817312605183361044) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522845)) (node (node (lf 10805780629) (lf 15301640256) (lf 10805780629) (lf 10805780629)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1071957876451164182) (lf 131407143526567) (lf 131407143526567)) (lf 3539291)) (node (node (lf 2885984291) (lf 1116992771199549494) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 1071938082556772360) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485263) (lf 999900283486847014) (lf 140203773485263) (lf 140203773485263)) (lf 112159246352395))) (node (node (node (lf 1237127) (lf 1026943869403299936) (lf 1237127) (lf 1237127)) (node (lf 131953275027600) (lf 1117021358502264890) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577716423) (lf 6493920523659648335884) (lf 16577716423) (lf 16577716423)) (lf 140204243271902)) (node (node (lf 1812111379) (lf 8265096191712208519192) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 1026943867054456904) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321425) (lf 6272640663966070390804) (lf 15101321425) (lf 15101321425)) (lf 3424567)) (node (node (lf 1812111373) (lf 116561923440716) (lf 1812111373) (lf 1812111373)) (node (lf 12027628456416746422278) (lf 9150666044325327929434) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16644964580) (lf 891813891624452122) (lf 16644964580) (lf 16644964580)) (lf 3457383)) (node (node (lf 6778298403) (lf 1035927976699035702) (lf 6778298403) (lf 6778298403)) (node (lf 16040845519) (lf 891797393312530440) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 7674728336952530599984) (lf 132507124760752) (lf 132507124760752)) (lf 1080947482513244184))) (node (node (node (lf 9887797105876965343236) (lf 1144046255808168048) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515685) (lf 1035940071326974016) (lf 1515685) (lf 1515685)) (node (lf 52233044189211) (lf 7231817308207136849932) (lf 52233044189211) (lf 52233044189211)) (lf 3178761)) (node (node (lf 5704458261) (lf 9150638986443679940632) (lf 5704458261) (lf 5704458261)) (node (lf 35738356162593) (lf 1144046255204073544) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 8781442893991406600212) (lf 15504007331) (lf 15504007331)) (lf 3522881)) (node (node (lf 6375858207) (lf 123159932829786) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 101166210834470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 882806692772347936) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3391859)) (node (node (lf 3288653861) (lf 8412724203990356328502) (lf 3288653861) (lf 3288653861)) (node (lf 132506252353741) (lf 999889283538255880) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 8191246189211708604484) (lf 1859795) (lf 1859795)) (lf 15033171979))))))
set_option maxRecDepth 524288 in
private def p27858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c923a3c7470ee91d163b987448d871dcc36146698f3619a2381c79b0e05192e3d4864a8f3b1e9c32547878f3e192a3c2c79d0c951e0e3d2864a8efb1e8c32545f78f0e17da3b5c7850bed1c9e3c185f68ce31df42fb458d8ed6163220dc7270835004e33880128cdb19b4009466b8cd6004a334c66900253cb616a817704560baa74bc0e300b23a5a768c0611da1396e03c8e5a9cbb01e472e4e5780f2395a71cc0d51c710e2603d8388810f01d404341f580c207d21c5c07b07150e3e03d838e83fb01840fe41f980c207e20fbc06103ed07ee03081fa842b01e410a421780f2085a10cc0790431387603c8e1c843701e410d436980c60da2093c05f024d020e03a8082810b01d4042415180ee05420aac07702a93cae02f81830272049a794c63b05a13c9e28080309e4b060c0d7408180ea0202791c0491e4301d406680809e3f13942064f1d89ca06ca78dc4e103653c66212849c8de71d1c379471b8dea1c6a78bc0dd0256044a78ac077031a3c4270fc1c903c91b4636882128d2f01e470f40978d2e025a789c0d7079e02d2788c0d707a202d2757ceaf00fd3c3e2e683f49e1b01c475d4f0b8e0e19fa778c05700e63ab477e4e9f861e3bc2384c7090e271e6c389470b80f208d405a438d80f60e3234ac0971d3e0452348c0970d221a543cc87890cfe1c2c035800506bd3c2615c82fc872301ec1c84f0780c208dc05a4f0586e20fca781c17700de038c1488eba9df33be41c84f01806a01fa77ec3b900ae0c3c77e4eff80ae3bf61b783609df71c7c1fa4ef9804602d234dc69b012d3bde14182c29deb110c09b847a9de7015c09781149de315941bf4e3389aa38ca777c6830e453bb634880968eff1e843bf85f69dd70b2c1614ee989aa0fe2773c5cb04c13b9617289b88de31dcc378425d8bba097274ac013012e3a5433446d78e8e1b5a10ec07904391c163c487049dc7176471b470f8dea1c3a770c5d904c13abe75780968d271a4c04b4e33812e0fe471986909dbf3b4c1834e9983923a62107c2d5041d3a360308e8c9dbb01c41074ecd8c0e3b3276dc2e506013b663d786e58f421b9276bc7250dea1a3a76ac0cf04b13ace03a80cf1d653b4e3c786fa8ce719cc3924ed1846e07d2319c6331d9f192c3c687a10f3d18d63038413094218d233cc6790e613a3611b8e8c9d9b183c31947378f421cda765c25306013a0635286d28dc71b8c3d68e808f1f1e443c746998d32025a395c7a10e5519f6180867d0dc53b261ff85de9d8f099c17482da9d8b033474d47ab8f5a1eac73c4ec387a602d2747c09d01463a3a760c05f031e0aa40934ebf84221b4604b8e950da11b3e3cc86ce9d7b070429081ee8d8b1e2436246838f121a0a75dc059012e3a7c08c4eb98f5a1b8a75bc0d509ca06da345c79b0d1538862fb864b1c421df275ac64b1c421eaa759c04901013ac63cd86d09d5f1a443cc86889d5b1c3c339c0970ce61a6a755c695012d3aa6185809706c21a54753c7890e153a9618783649d4701ec1e680b49d433a7c04b4e9d9d3a025a352c7890d493a7e35287890d293a7634b8e4b02253a6e03a8e8e8d431e643504e998486018415381f48d6b1dcc35a4e9782ea044a359c79b0d6508760e5821c8e0f1e643834e958f361a4a0a9c07702a51b1e04e82588d4f1a9c3b986c69d231a843cc867e8d3f1e6c34f4e4180f23a42364c07b1c8119be33786c89d271ebc3b1c7a10ec53a4611f821882af01dc07881569d1f011c0404e8d839207d2745c061048607240fb47798ba219de33b87789d13183c3298e0f9c1e18c2708c07702ad0bde3078e1085eb0bdc05782f49d0f02c417c46e18b6a198233dc67b0dc13a160e981d50c0918d621a87310c6a19e633c87949d0712ac0cf84da9d031bdc1814e7f823e0b1273ec6110c6139ee0a481669cf3183c7364e659cca1b8a33ac78f0cea1bec1804e7784a635e273ac1cf006119f633e86f69ce701240f246558c2e1952738c6f70db71eb436d4e6f8e561e843a64e6d8c7a19523c0c7810bed1aee35d872d8f221cb2735c61b0cc139a66128c1105aa2f6a357c6790d5d399e39e87510dd51ca639487358f5a1cd2732c7ad0f15398e06982589cc3122c72fc5f70e721e443c04e5d847e085272dc23d042d103e1c383ac880f101c050840e9cb30064016834e9caf072c10a4e5588c2116407d4e31863a38c2729c07b07aa0c741c846ef8f321bba728c0a1016206c2727c0630c520da2726c70d1c971dcc3534e4986d2391e29685370c09391605380ad0061390e32587570f221e8a0e7c1cd039e1812720c3d7072138fe31d814308f538f61ef80b49c7704fc23d47418f321d0209ac13501d2043a0dcc09b015206d20d9c1b9013a06ca71cc4e307a2103271bc0d304c138d61f987071c671e6438f4e3180f60f541c44e2f879e38b6031831506d138ae1e7840c9c53192c180879f0f421be2713c1e303c200c2712c4a30c820ddc2c28e238912192c39a8e218f5a1e7270fc241043138760e882149c37181c31985091c331e343aac7a10ea9385e32084a306ee123a70ac49f0915384e303860f0c7a152c2c78e118c66194c707c78b1c1b1eb43d546378c0e18da705c6070c2618d2704c421084600c2703c64304ce0b8c16c43a18b1212a41d04e0583da081a318c6070c610f9e1f383ed1635) (q (ReplayFast.packedGroup 6 0x1c41108698a0af07240fb5055878a0c3c829c52106c941462908362a09f038c34a504da01a0e42825c07307861d42824c0bd018e2e32823c561042d411630a8652a087034c820c185016940fe2ee825aa07b034c81dc187016940e611a8e56a06f36046ea8de5206b061480e500f8b0e403a3d5c7ab0f15211670c8630906f01447ae482d906e20b41988844906f0ccc1968836a0670e641ca8c649d7b3af416850318c0e3b3c705502f8ba240b633b8792a0571cb43b24ebd8c3e3af27d5cfab06bd40a61ee865e853f03540668c6a852f0a5c2f5829ea04f088c1138cee8a7b1134190865f0a7a0da2812c36f06c51b663b986d89d7b06141798ebd013e06da811c74f0f39408606283b90d29407e06e80e318a9407611c82f28d2b016434a501b80a200c275ec2f305ea091c75e5019898a0bd280bc4fd202b18ac30241bf844206fc108500587aa401265accb5089a32ca809c16f1d433a8408b5011831608fc179426388d20d3a12dc263013e096a807c4eb0a1118d63078634a01b109424c500b8b26194a804c6b90e99401e1208e56a00b0c741b443578eae1d921a6c34d003a0d5a801c7830cee1752800c0d101053ffe02583a91ffb0c5c1a74ffb8e621e727dec5831f793fe639587550a0e17c42194ff7883e111216ec2e505b93fb630784f5070e125c7f685769feb0d142224ff3823e3fc631684669fdf18b41614fed8b1e12cc328456d8f061d842b64feb84d20a1a7f4c3450a2d3f9e07581509fcb18b408f82c29fc71cb43734fe189ea15da7efc387092d3f763a684d89fb71cb421a4fd9847e0be27ebc78d0c613f5627c84f700613f0e2558fc29fa7107c24b456b80e601c42c0856a9fa3062c0a84fbb89423eea7e7ced306053f360ca84e69f970c9c1d64fc983163e5a7e3c64b0bca18c27dec07300e23ef27e2c78f0ec93f0e037806d1f8306940b44fbf8e721e3c3184fbd89da15b27ddc413091d3ee631286669f6f01cc1e287509f6b01d406680b48e4f149c3af87269f67012c04142ed85aa0bb27d8c38d07220c5c1da479b80b21e6c72681189f5f13ec2bb4fad80760db41b08fab9e1601aa7d4c01f1c213e9e0c48fa581e205427d1c0f702a13e860bd829102253e7e28a83509f3b109426084969f3706040a84f99817e00fc1cf807e9f2f05440a980f9092d3e560698f4e9f27035c1304f278a063c9a2a1c53d0a8618127c8c1851f193e3e0948f8d81a606ba2edc5db04c13e2e06981af015e096218fc321063e18127c4c07104561b4434d80110e1e0d7a368c07104560b543684f879de20d3a7c2c3cf06d13e0e3b68739091116e62dc865e9f03104c24446c7815e1b1a7bfc0d704b93df61de87509ef7033c74d4f7980be063c05a4f778c4a13143314f4f83063d3a7bac5bf0cbd3dce00a80809e8b063c11c8f449ee316bc2bd4f6f84763b827b6c0b308113dae2ee840c9ed3064c1794f678472064c7884e3d832638f27b2c4fb0af93d8e185835e9ec316c405a4f5f847209627aecef106a53d1e1ef8f46857b0af47adc2b50c0938f61238e3c9eb313d42be4f478cba3d1a7abc5cb0ab13d5613a86049ea70454725866c9ea30f3c2044f4f827206ba7a6ceb90f093d2e0248e9e9e93073c0f24efb8ea23bea2fbc6ed0bed3d1e12385c68b4f1d1c2d34f4585520bca79ecf3d05e50b5e16b8e209e870f747164f418cba0be279fc2f505e6189479ec2470cbd3cee18583609e73189432f4f3781d2049a79ac6ff0c953cce2c387669e631c7c1f94f2f8cba091c17d4f178a2a0d4a789c73509113c1606883ab01053c0e28a8f01862a0d4a77fc64b1de71bfc1814ef186360c643024eed82f21d42774c185035d3b1e3128ebd898a197a757c0d508113a9638e879c9d2f04bc74b4e9f81a20202744c63b0ab9392631682c0857f0afc2fe82c685d71b5437882ea9c2b01b475747ad80c639223d4c3c11de1083e038820e8f4f031478247a5877a3ba23d1c0731d3d1e861178f028f3f017475e479b87863a9217bc63d05ed1e660b78f168f23018c789478982de3bca3c3c3bb1dfd1e060368f008ef7190c76347778c7a3a2232ac63d0ca901ae02b806a8ad718fc2b5456d8c7e15b22b4c63f0ad1159e31f8566891b190424644898c821222285c6090a151436304850c80ff01b403f421180e208420a7c06f029d0d8602e836086f701cc1bd435f80ba0d7a1b2c05d06c90d8e02e836283df016c0f7411980b2046208ac0590229045e02c811682270164089437980e60de21bec07306f90e861f483a0886f182c21b443b8c1610ea21cc60b087110d63058434842701c4109437f80e60dfa328c63d0ca10b6632182d8891f1904247448b8c82122a3bac6411c290b7e32182de85bb190c16e42db8c860b6a219c60b0865194e31e86528a1f182428745078c12141a284c6090a111db63c887808ebb1e443ae46df8f221b7a366c7910d991ab63c886ac8eaf1e443ab47678f421e1a35cc7a10d7119ae3c4866a8ea31e6477647018f321db237fc7010dfd1bb638086ec8d7f1c0435f46b18e021ac23a7c7510e9d1cf63a8873c8e631d44398471d8ea21c7235ec7510d791d863bd87668ebf1dec3af47118ef61c423acc77b0eb119c63d686708deb1eb43b0458d8dea163220dc6f508351dce37a87768e931bd43a447258dea) (ReplayFast.packedGroup 6 0x207a6bec2911d39207e40a8ba9170e056c5d34815902a2e340af8bd6902b05840ac8b8a8f7f01b403987bf172e0ea461547cf8d2a11b43dc42c78462088c61885d918290446163863b022211ac055809b00c6018401180150f9e30a46dc90b706a6154c1308e448f9f02ac04d8061004600541b7836b1806309c1a985530a2a098484547bda16e30a2088c11108e61f3a088cdb30152026c09481b70c760b1c031806100be01543de881f102a36046b88be71a3e36141dd8291018a04446be8f2f1b0e08c47569050a17f129c26d50bd807601ac19c87030d0142ee03190bb06de0dc468550bb80c642e65db836b176942be02f90aea16f0dbc1b88de89f9b161c8444fad8fae0fb43ef4db38c420b347e64db186163eb26c8c06300c230246c882051b61364e0308c0d1b2608146d942c780be0b1c094846b0c7218ec65790af96aa42bc5d8805f216b04ac5e550af80be2d545f34caf803e00540874b5596aa04bc0988cae96ab33240968d1e907307bc35381188f9b017c5e98bf302562ef231cc0a9013606da163cb550c7218ec41c806100be008c00a847308d61f5c3f287cf0fa6185425384d90e963834736865105c2165c16387df0f9a154c3ec835303da0cc46db4b5588e61f6c2a8854f08d62d52855c301106b1bfc3db481f906a1f3c0d3881e907318ec41c45db8156026c2ed483988d620e284dc06917cd4236031805f1a7630a40978d80a1172fdc7eec1ff18292dae0308c0316d636ba7adc2030402365a41cc61b015602a401180151f9a3d6c2a8855306a620e45a382f31cd520e603180611be636f46168deb06da20540f688389eb702b404d840d185a01847ad8dbc9f9b018402f826905892d563e787df0fae1f645aa87d29eb702ac04d820304c2375a784c063185208046d04e4580c630a41018dd496d708146c74b59802a00840f24b55894e426c7ee4b47815a026c8464b438d0a1c341b7835f000a01aa59bce7106051c563828714964b39141b44a5d87ba0da252bc4fb0afd28fe29d90569467090c7844a098cba1722502c3a913430c5c1c448b38c4e198243cc227017a3aaa43bce8503e91c661bd85a50e8e1c62438c487029d21be0ba80e30231207602c817d0d31206e21383250c09203611481ee901705ec08c46e9834e16fe7e78636856b184430985e90c0e3ddc76384c505c2091c15a846914ae207440d89bd143628fc2e185bd05e202d452e8a2d0dd228cc20084e7032a06b445984af0b7d1ba62f485e5095a161484545bf81fe0c0c21a872d0df50ad67bb8ec7048e184443b88710c26202c50282f110de2dac2df80b5056a2d5437482e1098a17ac2f485e50c0e052416d86e70dd61bb4396873d0c96123c1ba8469168620344d08b2490ef3ddc30986111d8e202c50282f1056a1ba417085eb0bd2179430385c30b7a2d640a482db0dce1bac376872d0e7a192c24783751eee3b1c123887710f202d426285e908d22d1c4068b29134310042738fb5076120361cd84329017184c48c8ec70c22202c2e189a0901720343068f77098a3b1c12382b50ac20bc42e28a090c0e1ba42c7880b130e42bc4b5480b966e100440580b4966f139c1d8880b1f6928261c88e5309fa109c7ad8466856b3ddc763824705c213142f5900d028e062c16d86e50df20bcc15a84e7032a0c0c4a24a05940a16f450446e99eee0b8426286110c2617ac2f3864908d22cdc23e900d028e0b6c37486e50ec21be44a290ab056a3f3418142b58c1a126c21284c5201a3b1c7ce83d91eee062c12382b508ce4274031831d0b7a02d4200838a856b3b1c1ec8f77048e183415a8f7908021814859c3d90ade0c941c54b37894a12bc59b50758bd6179c24c8497028e0dd416d90750acd42c627d85eb0bd23ebc2bc83750412122473382d8a15f17942f383770b0a42b63c187610acd1cee3b0873aa1573b1c2c78a0513f216f47ce8a0906ea159a854c06103ee009c05a4e61894a190413381491cc1429e2da90a58c46197a851c41d214318b4302509f89da141a84ec425092e4014233509b8b0e129c1988ff8a13317c4218850ca00f13d47ac90070aed3a961c383b2893f127c25a8488874312a475283a08b2316442788566a12f0b9c18150958096021a7b2c07b00f23d926fbcdef18620db46fb5093980636dc1b68db8a12336b46dd85651b81423e30384ab0c651b8631186e0a11b175c206508b865a41a2844d02309b51dae3b58cbb8e6210ca404ccc91976056c630480380f601e42c5858510063d6440448438962129442150878b521d1c34c5085998a056c62c42f78c0e0ba417b508380f601d41ff83b0a103181c319507f89da142224dc07b00ee130c24d507d882610d283dc07b00ee107c24e50798a56181283bc7830cee173a83ac7610dd11de63bc8782a0c71e0c3ac85069d6b3ad43294ccb80f601e47b84c8b901216044064c7d98fa418c665815f1915353637286dc98fb31f46a650738cf60a6a838c29b0c6219ee33d87969e9b05247a682daa0df10341d8506d896a122a78cc07b00ee3c62835c6790869320e0b0815919053f6e7ed877ca0d33fec21950678b5e177a832c6070c621e343aa87670bda142265ec13d024d31f665e816118f9418e0ac815b18c5418611e81d103ed417e11b9056a0bb1e1475c82d8a0b7075c0ec8604a0b3))) (q (q (ReplayFast.packedGroup 6 0x2efc81380c7079214846ba83650016003c34a4d758e1a3a9c7258eab000e04526acc0ad013610242068061175a017c5d28063176e015423d841d191e11145d483a5075605bc5dc8b8700e60f0405d85dd168e2ebc5df90271d5a415267dc4d3050230d467d828517ed354627685830a11348631b87e09a130184601885b180d3416055809b04b133ee056809b186a33ec20685dd1a0933fe0308cfe9a0b01841408cff9fba300a67dc3e319ef0a046164cf38abe1574678c4f30a2d33be2498e1099bf13ac2834c35986a0a041f180ad0136018c66f8d13081a018c68985dd19f201841018ce699bf0f8c1b6871919b7343466f8cef16b2336a677c061040233aa66fc06119d6145466f4ce997fe337e1008cda8e3302b404d8409081a2d1c38c806119ca32d62ee8807840633da38cc3930bba172c1d28719100d323e0a18638900f01846778ce90156008410a857b19be159440347198e32080c67f47198e32080c67d47198a4208c41e480ab00420c3c38c85610aca085c1018cf0986b0f8c05680ab0136018c0308021186a341c6818ce3081a10241b685cb072634041d28b471a0a34241e0830f0462148438c85610aca085c6794c35986a04fc31c4c358222017c61a8129211a0db423d8c818886312e69c812f1afd30d61f18111186a1f8431b87950e9e12ac26c4c499be6311e1b68dea986b0f8c030846d17be0db461a8dbd1bd631165ff8c3f8402368a61ac36d015a026c030840d0bba2dac5ff8db7181f080c6e94bff8046005478b4b6b9eb62daa5efc0ad0136018c6f98bd3881a018c0308db90bba39125e0c0a91fcd0f8e1f1806301be30a485b8063185201846dc82011b4221fe28a8b5890e714540f247d181363dca285c151082b10546a8815f191d10560b0815919010f8e20a837101be0444031805f07c604a4285863910b635040978d888a170f8c094841501be02a404d805f0fa206c428547d1826204bc65a450b80c6017c690812d199d0f8e20a837101be018c0308023002a00841f1850b08da1f441a98dc3040207946d347d18fa20dc403180611bfe370c22784470402369c2898f548fa3018c03081430fa235d4673806300c202a400f815902a235623e8c5150156026c0318201040609646cc450b86e2037c1f283ed02221f843e886370f1a1e4c3c587550ebe383428587d908f61f7620e8ff48a171f7c28587db0fba163c2da87e50c1e1942285c61109d614a4100850a8fbb018c03086290a9613a427d85070b061f7226bc3870aed0f8e20a837101be0f8c1f783ed022205043f087df0c6e1e343c587950e5638343a784d710bb12ac26d44d78f7203f41f080ab0136018c030805f00aa135c21d87d3088637fc6a08dc310a237f473c87e50cba09642ef4851852208bc809441581be018c624885107c60fbc20a81290282050c5db8bed00c6017c5e7816f01ba018460480ab01521a54118822f18963d0461a485180c601cc0378c4717be1f2624987c2882b018c06f80a9013610540d88bec882b037c031805f179e05bc088847b00c230241f183ef082a0a045db80dd02561f3c11882231896176460d4415833e3eb206fc3e307de0fb4088836f06d6037c43e86370f1a1e2c3ca872b1c1a1d3c4398851094e10ec21984db0bd2105c20a841310ba1f240958bc10fbd1f263e4806100be01545e98bc7099221fc736865102e208bc2908bd59d5a0d925e0c12902de0454355870f06ca14642ae487388da0fb406f8fad022221f431b87950e9e3a0a42dc141109f110c23d4523828606da28ec2e51cf1037e1b5836f07c60f941f783ed022202b4054801f01be309c621851d109e1344291864d00be2f340308c0700aa01bc0ba87a11866197462282310a42421a427c41f0f8f0a04222451d86d6017c1b78bcd08f638fc094814117d642ec0b780dd022a1a8c389851d08fa05645ee8493187e1f0618783788a3b017c5e6816f00c2301c05680a9003e134428e85239c222f7228ec06f0f42413c61982310cba311206fc36f07c60f941f7811100c2017c6d9847b0252303c06f8c03185e2f2c3df82c709921f0c5ed835b82ea413a06fcdb302220fbc1f283e306de303c312847b0252008c00a83530a2a1534288806100be38fc0a08bff088e132430282650f860d6c06f8bad174a2e9c28e816f0f42413c5d982310cba2efa1adc06100be2f8c5e18bd70a3a05d43d0904f17d208c432e8bf481bf0994011801506a614542a6836f07c60fbc030805f09ae1f045e38bc50a3a01040de85231782037c1ad823104462f542ec8bc88f8702a47d445238152017c00f816d1c222f021adc0550d261a6c334870f06b6148a3e0c0dd02de0454355870f0a461f040548061003e05647088bd88f830374132851d03d61a52291c84f10e60d9431b830f0f161cd47c0885a8a3b01cc03787c70f821f0c7dd851d0a46182c32084131cbd2ffe32f85d917fd303e088847b0252018c030805f1d4230bc6078bd31c7e2fcc8608c3b1e5e18b4164860308cd430605580a905f13a860888023002a0d4c28880ab0152111c227860505f211ec094827300c2017c02a8c0317961efc61282c702f60a44750508b815602a417d4f2f80aa0a4411787bb202536ce1b78db297ff01846078bff03fe30826d9c0a9013606d422180a90136007c00a808102a2) (ReplayFast.packedGroup 6 0x344c5d384d309aa148c6674ba780c62edc5de863b00be32cc0be83bd018a01846738055004600546078ba70d361c9466d835107260fdc622c5cb0abd303e0318bb700c2339c011801519ba018c5db806119ce12cc1c98c0f18ce0ea424b841f19b1303e031805f19662edc5de817d077a031402a80351c292f06054809b028606ba5dec06100c6339c111823119f2345c2ec884c974f02b4031806d00e6319c5028d1096ef215c14746798cf218da5bac06300be17fc2fc846696e70a3c17e8b7310ae018c27280a9003e00546678b75200205445de4b7580c612cc05483a50756319c0ad8f9719812dce147885716e50a3e1478b7516ee2ec45d380ad013610345ff85dd19fe2fda5bbcb77051e2dd45ff8ba7015a026c20685dd16d52e9e2388cae96ef2dd40308ce317fe080466b4b75851e110c0308ce3176202b404d820308d23dac67a428f80c60a3c2218bb11a060dbc683428f80c20a3c6228c2c851f0bf45d384b306de2ec46078be7019213542738c0f17ce017c5e5817d004600541a783930f7e2ddc5ba806118060f1c02a8caf178204a42398bdb10a2219c071828f022a1ddc3558749097d2e9e0318ba71be5303e09f8c0e974f018c5d38c28986b180c2fe846696e30a046734849815602a4179483f8492080c6c847ab8412381a1f8c7ab1d990bf61f882fd109220fc26f8281185d20fe42482fd16e220fc6288c2f06d605046078c42909b02ac04d8260907f0bf41f8884916e230d4055809b00c2138441f836b109a050423a8c0317ce33a41118259182933a61b58c27004600541a783930f7e01846018bff17ee032402f8bcb02de0eec055809b00aa1d4438f83f70b9607fc1308c14909b0a046078c26907f0bf44248cf6905b20b441f832f109932b6250907c990311a46574c3f8ae6085a5b8c84900c630fc614484987e20bf4031806110920c9c1b8836d16e231246e48201050636aa5b8c06309be0a046fa484987e20bf403180611092137c640814108ea2dc45d38c45988a36f25d3c06300c20dbc5d34c8187e20bf442484df00c630fc6078b71a16e37aa432cd8306de360242dcd8906de362a424c84910b60dbc4328b71181f110c6574b71828204fc6c248659c0213946c6485b80c637fc6fa885788862192424c063003e005442b8dff109237d242bc36f10ae11a442d8ded10cb0504657485b804600541a783ab195e05045e08d6502b632b242bc01f002a38046fc88498886050408748278886043a1f8c2fd186a017c0888867104e0fc443086110c621e34395885706da2dc4424847b0fae18e4640484988da2124257843a90af0bf41408c350222219c1f888610c2218c43c58e0d0f1a1cac41382fd00c2300c617852118622d1c616836b184e110c424843b0942194442b84c910d50fc64138c350222219c3e282fd015a026c031806100be01540118015181e33a4193885b088634246178bcb1c7611ec1a9862917ce04a42a68511081a21942a58c2d07e2163c1dd8851184a1ddc32e886a99d330d417e8827181e02b404d8061187e300c613836b185a10342ee854d182a07fc5ac8bf6987f0a0417e4c0f86de0444056809b00c2008c00a8c0f10b6110c1a98bff0a9a103461f8dbc981f0db41b780ad0136018c607840d18922dc60a08b70981f018c03080690fae05046248db717bf1774607482785fa33a4413811100c611ec0a08c29216e2f7a413c82705fa30d40858b70904f0bf461a8063185205043eb8063191e2fb40ce882699d30bf4221811100c6018442d8ba79b722ffc78442fd99d20bf40318bb7186a2dc417e8063174e344c2368063176e42ec0308cd919cd33a617e8063176e2e9c6898371217601846738ce908ea33665ff8cd899d3018c5db805f196634542708ccf025e340c31d87e108d21f4c26284c10fca1f5476684a10f1a1cac21d4cdd86a2336e28a8cd9840233625d3c06305fa345426f8ba6977b018c5d9ccc1199e056c6334ba785fa2dce0318bb700c2339c056809b081a1774431c20319f10bf617e836d10c61c641b6836f19b52dc603487d690c70bf41b6836f00c211a44318ced1a1e2ffc1008cdc90c711a403084df19d633a468642fd85fa11bc08842fd986a2ef45d3847110ce1f140948b7300c22eb402f8ba516e22ec405580a900aa07144318bbb077611b471f8ba902de03244289013051e2ecc1448bbf0cba0bf2431c1291b66218a5d3c061175a017c5d28447089e356426284c109c2137c5d48bbb02de03241dd81c50f862e9c03780e30f423aec5d98289211535665b98061175a017c5d28b71176201543e288671ab22eec85d83bb1c8a38441478bbf1bfa146472f8baf00c22eb42ad81ff0a2a2eaa72fc5d90ab937f63e28dfd10c13846054809b01923842722c05f174a02a404d816f1c2306dc5d44dfd838a2dcc0308bad00be2e945b88055051e37f45df826520f107160308bad0156026c1188223177e3b845d741c3838a070c3384dfd9d563a9c1b2800f06260c4475d829519f50a3e29082311d563a9c1b2800f06260c4475d8295051e33ee31886710f15218e0a18ba884e709cc302485f864e13a428884fb10be218c2c18506986b134c1f18c35022233ec5dd8bb11ab2050c5d481291776134c6d9c05f174a05bc056809b081a01845d68063176e01542ee8b47175e)) (q (ReplayFast.packedGroup 6 0xd3a06fc7bb04ba09dc17e8c2d06d6309c0308c0300c6017c61784e101be04444338295102e0afc17083f110d6197432d8c31058a1484300854b10c10a560888867185e017c5e580611806018c1488295184a0fc4318886b0f1a197432d875518621484430885f0a952dae3dd825d04ee0bf4616836b184e050402f8bcb01ba018460180631f4230942858c2f09c2037c088886707e221ac32e865b18621484430854b0c02217c1628759102e1e4c14a86308f77097417e8c2d04ee0eec0a0805f1796037407e814517ce1ee40b780c90f76201e35281148f77017c5e5816f00c2300c02a801f1d5608bc0ac8b9b18490bf602f825d179601846018277028203f417e8c2706161eec3558e4b0e1e2dac0a28be70f7205bc5e884d309be201c6174bd180be2f2c0b7827700c2300c056809b00c601542068b47058e17746fb8c150792031c04b4b6b84ee309c18580611806018c2728b471bee0f2482947bb97a209740a0805f179603745f3816f02290bf60a0805f04ba2f2c06e8277177a2e5c01e87bb07260e9461583c1061e2f4c3518b6b02ea0bf45ed4bd380c2300c055805500421c4c5b9837b208e30425b5c25d0282017c5e5883f81ba04523ddc0ad0136008c00a82630811097613b836f00c6018400a802104ba31246de820110e6368a12ec27706da02ac04d80610f7636dc101825d1ba51eee5d3887f16d5142e0be811484ef02a404d806304ee142c41f87bb216e37cc27281b497a313940dc47bb8282017c031883f1a76037413b812d00c236e401b87bb0d3a08040818da08f7720fc13b814100be018c69d812d01ba142c5e88df3018a2f4c2708df502fa0ef43dd82e1032a1a840898289206e018c03082031b712f4e0dc850a8f77017c0318d3b00c236e402a82bf1bca08bc14887bb1d392f46056809b09ca2f4a5dfc09b002a020a081cbff085e040a5dec0151e092ee62728c8e87c7134c1f14bb782c2050241fc27704fe341441f4ba98d4a03743cc81e90cd520fe41f80631b2208046cc450b828202a4031801f0fa2142a1f1c4d507c52dce03881c10cd10bf6054801f02a109de17e827710af02a404d81ae85fb018c614814304ef05040318bed00c605845b941c58bfe11120a0c1c5028209dc42b82fd0c76323c1408ba91b6604a45dac47b1757107422242fd815a09dc04d8857081a05040e282fd00c6018402f80551852300c5e58c27078e05f41858b470bba37dc60a852106ca1c3c05e8baa90af05040e2806310ae30a4613836b1859215e0e2814110ad2ebe0318bad97d62fc41b58bec8ffb0dac6064719973e0dac5cc441798320dac60f42778282071417e82770ffa105c38c4ba78bba213220bc85709ca2ea42598283082d215e1408856817b01b411180bd0d351ff613b8141038a018c6148c2717ce0dac2728c2c84ef09dc2698141038a0bf403181730ffa30a461383c706d60c2c6168807174e2eae3e88b96974f015400f806d01761a6c1178c2502b62e6e7e88bda900f018c61483c7015a02ac387874906ca12fc28c85210c9a201c6184b738fa22e6a3fec1c502821ff417e4b7180be2f34431c36b17a1215e85d8bba900f175c2e347fd84fe12cc3fe480187fe33ca3fec4170e330a045da441796ea11a428b87fd0662200213bc14100c2300c1408bac8283018c030814104ee2dc46dc42778282018c13b84171a060a1478444178156018c1408f7f10c509de13b83710282018c6f982811a250a3e314846684ef018c0e281411bd20a04685414180d20dbc1b682fd038a02b404d806300c2215c0a08c491b6e09dc5ef840c84ef0f1c2388416828307141b6806104ee05046728d05100d09de0e2836d06de0a3c13b871907fe3204686471985021c64686427785fa07141b6836f10ae0f1c056809b082e1034686836d05fa12cc13b8e88882f05f4269846f08d21f843e986370f1a1cac21b84170826281608a887d89761d24355427780c6017c3148467087e18ec13b86790fc1215e02f8d39050232c213bc1410fa609dc5ba8629086e1044302428f838a0db41b7828f05020dbc1b681c5015a026c0318061189236dc5ef840a851f02b404d80611a1a339465a840a838b008c00a81c5069e11b417e84b300c6017c0118015038a0d3c21e84670c5a3ca414741c5851e215c0e2452380c230340648be2838b0a3c0e28523064e18ec5b98bbb06e60ffc38887930c6e21f4502846917fe2eaa5b9c28f038a2dcc2914ba598b62dde1018c5e96e718ec6828b7307fe157c28a8b7700c2080c1028cd296ef0184670820119a92dce5bb8cfc8a47071417e8b73064e0184291871919d634141018cfc96ef01841018cea8a470f1c02f8bbb174a2ddc1d283ab02fa2ee45c380ad013610340308bad00aa2d1c2ee8bbf175e41547538878838b0bf45b983c7051e0dbc2918345038a134c26a8e3f175107165bb85151756071402f8ba502fa0e4c055809b00aa281433980cb04b22eba339c67307ed2dde0368073170e0ea45dc4a058b9601845d681ff109a2eba291cb7306de0a3c31d82fd07260f1c011801506a6148c62281c500be2e940be80ad00aa2ddc5d480c907ee1c7c3a0904b0ea212ec5dc806d08fa28145c34b7788d2323a291c28f16e60dbc17e80a90136134c26a852317512dce14782fd0152026c0318b7316ee) (ReplayFast.packedGroup 6 0x8c1b7801502060d4428a8be104ee0dbc0308be31a0a07fc5f2410386de01845f18103068a34145f2811196b207fc5f0410387c2008c00a83530082144442b84e7088e113c13940418c7611ea010c2770282037c0818021022209741dd83e1028601840208523181601cc1558d0518010aae030814317c605bc09480dd003e1a541128c0502b23f445ec40418042008c00a804108ea0d3c0a0827701be040c088825d07c21f441d8404184ee050406f81030042044412e83bb028604a406e805508da11cc020816f01920f8c08a87c510ce1a9442886950d82088c0d481bd8cea18da020c023002a0d3c1c983bb01ba02b4055805517de01cc1878bff1a0a2f845f28041037a032c11180130d2a1c3c38d817d02f641541b2837b17e62fa45fa85190ac22822150c253035109760a1825d054209740a18129174e0aaa17ed02309b90aae03082ab02c22f8a155c07d02c22f945f7904904460f04155817502f62f5c5f4801f1fa10aae02a816100fa01b406e801f1d3a0a445f48fd1102909760a1812901ba01841558bbd173a2e345c8807307822e9c12e8b948557050c5f882ab1a0a307a155c16f189a0f040398061181a04a406e8055018e088c74e82890522212461c41118042008c00a811108da0d3a150c16117e1044668280210752044408180df02860184150806d173e2e345c88b9507c61f1423a8bff03fe2e3a150c02107520e4c088810301be050c13b814105422fc45f28b8d0776032c155817d02ea2fcc3e48bd6855700f40308be30446015470a42a180420ea408881030252050406e827700c22edc5cf8b91172a0eec12ec2230d3d04461d287988043040c06f81430252050413b8d0505fa008433481110cb60a84056809b08120e9c12e83c902c22d1c5d1425d815a026c20483a702de0374030805502c22e445ca8223018e097474e42a18252050c010865b0222037426f847505560a841d38417078e05845d04417882e05845ca441781ba01840b08b91082e2e82150c01520020a82155c16f00c2301c60c8c430446031c1e38694854302b4011838b071220b440a84f51092125415582a10c09196e08880dd00c200545f18be50446196c26f8bf302fa0f1c34a9049074e400232dc0ad015602a404d8409168e0e9c40a87c31092124c17c82ab0cbd044606e811106161efc049808f07920f1c32d8807102e1c645fa87fd17e5205e61187fd1841201e61e8c3b0ffb137c5a34719815a02a404d801f05fe06a4269816102b2054420483a71715044606e80ad01362fac60c8c3302de031c17f865b0352134c0b08111081119a613b810305fa008468280df028604a40a080dd00c20154334871907820c3c3df8c0717d63064619822302de031c6be47bf81ba018402a87bf17c62f945f4822302f60a4474e87d120911efe06e806100aa05bc3df8c1718020a441178e9d01761f3e3e88b948f7f010c06e80610f7e3014112869e8f7f031c0b7805504462ea4755471980c201545f78c0b183a30dc0b780c704460bfc148865b03523a7426983c9168e313a334c66901bd1a7e0b780c70d2919a61658848882f05f406382230d2900860368071015600843e8821517250bf6081827705fa01b434f42fd84ee040c17e80df02862ebc0b781290282037438c841700aa310418580430cd206f413f8bfc8e331a8c08a441784ee040c682841701be050c5d781290282037400f836b07c61c6417f8c3302b23f445ee4719818e05bc32d81a88d3f1f4438c465b900e1b0217ec0610ffa301a081c10305fa09dc1b680df0286018432d8d7310fe359c5d382051add196e682810301be196c0a182030d3d1e66056809b004600542048475069d1a7e100887f1ad1196e081827706da037c0a18261840635ea081c2fd04ee0db40a081290cb6080c13087d1015a026c206820306da040c2ee81611949040e101803701ba1e64351869f02c20804682810319291e66056809b081a015410180dd0f323e8414481610bba212465142618156008c00a84750fa21eec1a783ff02c202ac04d820104c22ffc64a47bb82c23dfc652465b85fa09dc1b68141025211c43e8865b015a026c20483a5081a05bc06e8061168e177440b87bb02c2325a3ddc0610f9e1efc3dd481787920f046e547cf80da01cc64e47bf80c2089c0b08c9e8f77030401b806100aa1a4c34f816102060814649465b80c2058464d42fd84ee0dbc1b6814101be050c0948061058e0bf46e28d0510fe364a17ec36f0406196c10082fc8cb70db41b7865b0d3b34141018dde8cb700dc06e81030d3a1a8406e878885fb34146cd42c786da0dbc031806110b635dc43f82011ad90afe3958432852b08046cd425f849201841018d9317fe371212ec289109106e60ff8c1e82230e9c5cc40df81be050407e90af0252215a06fc27702820054010825d05fa30b41b58c2701be01044398bf681bf06e414a825d0282017c5e580dd05fa30b413b83bb06d6309c06f817d022230545b586a30f76018460180ab0136015415f8bff17ee06f4334830f18560ea45cb80bf0d2a0b1c12f42bf8152026c23481b48373097417e8c2d04ee0dac61387bb0152026c0118015069e06e423a81ae852b097413b82fd185a0dac613806d0f7e2e5c1c98bbe8223017c5e580611806008c00a822301961a543e787bf0726)))) (q (q (q (ReplayFast.packedGroup 6 0x69477f4b9d828e40325cdc3cd07b2177a5ccc3cd071515b62c2856c972b3fec21d4b93863a0f541c547b79de61eda5c8c413149914267218508971f091c2ef4b8d8c7e13b42c190ac9717175c32f482b85fe193c4154b898c4a181230ec61d0a9523be0d2819d11dd2dd6314854a96e70e441e683b496e306745ac4b6b834a0b8c4164b69834a2d66173882c968f062c17c4b438b0e2302594c42700612c8676f8630963f185c173865294a30c941c84a4d8c7e13c43088cfa8a47184429185909413165c3bb41578312055a502c0d5081923063b3887f8f1a18da43cc81b072121ce275858720c515b6278856c90e3375c6bc84d51bb1127e209849e90d710a430248678c3616e2394c4131f761ca421948618852048c7f8485f81963bea42dc583152d1d2e39a874a90af3cd418248518b261dda424c1a5105b3f3c70548178b2e411240ac1810169203602c90128adb18fc2b64807834a0bf23fec63d0ece1e3476647e5833e23023e9c6090fa51f860d281668fbf069426e900902cd1f6e30d86628fb3069455647d7830206d23eaca4d0b3a29423e9c63f0b0613b42b6453d88a614f23e8c0511f3d1b460bb86d08f9f03145a147cd80da21e23cdc17d0f350bb611582ec8f5303143d447cb80b62dca3e4c17910e11f161e490508f8708e4821420f8456083a3d2c0c90f491e8e1e087a28f3f08b43cf466983a619a213bc05104ed04461dc8110815b063405647bf831a33ba3ddc23b1dc51ee60c78a328b2316042c8479985ce19523c0c0b90f01017e297805e8e9308fc72b4719847a3872388c13b1ca11a760e481f48d2308dc0fd46758d2200040058faa8cdb08dc76a4669854607e232dc1c903f118e63a885d380160d7a291cfc50c61125681686368863180c16244179d2201aa1f1c0d101090dce1ec82410ae61712163c1c110190afe264900c852b0a5415f85890b0e2c7a15fc29516d2162c59442958b0216142c18b2084ef1454139c1cb03c9098e034890284c3107c24c425f831a3f9a127c4a51cf5070e3028ef1037313fc01841418c1e093a088c30d072a0de2081c53314b9037e0e88e5a817b145402881e4815b0f5c24984d0815714041c2857680bf17e42ff8e8500ab08dc0fb404180960202011c58b0a0d0086020802101be09dc0a08c8f00460db43e8805f01562f0a011c0df0082323c02f802104ee008c02a8bc2815705845c440558042017c5db87d11711008e02f806106de02ac0118d3110fe0152055c0ab00be01845d3887f015a08041028d2a815b018402f8d2304063492055c05f00c234bc5d382031a69010601082770282010405584e500be01840568d1b174e080c68e40ad86da017c0b080ad0fa231d2056c05f00c22ef46388ba7040631ca055c05f00421f445c4805f004201042728bb717850106010804100be09dc01180ab10fe2f12055c05f004201040558d05179102ae02f806103fe2f1a02ac2011a510106010827700be0dbc0208d051a6d0106010805f04ee0dbc03082031a61008e02f8b7106da0dbc6a1402184ee01041b6836f00460084030869d1b89008606f8bb90042050401180df01fa02b40a0804104ee0db401180ab00c2137c02a816f017a371c10187d10f7502f62698141008204b413b836d004203741e3850b08d21aac23787d30e921f8425d82bf0c6d01560308d73174e0982020c0230042050406e80df04ee03f400a8055025618ec020810309ca137c5d38b7517ca02f480083ff0abe09fc28b40bd89ca02f2081c0230282008402a812b10ae2eba05ecb8d209202f2056c63b17690156011802101be050402a8041808203f45d540558042037c02a863b0fc1015601080230282037413b84690fa618dc3c6872b00aa0dac1dd83f709a61f542608c4302fa281202ac021004618dc3c987110f16050423487d30c0e1ee406e827700c201541b9830b008610c419887d902061f943078111181a137c05641118c7a38340e1866d1c96142c7d08e6c8207008423487d306621f6401184c5015b2dd41f185168047008c0a0802102561f2a011c0df0c76040c193802104ee050403180610046005408881b9015a1f8412f835317fe13cc2a686290a961f7c31b858f0f261c4433b83730ba6080c1028d6684bf11a40a0827701be008408181b9015a18ec20b41b98222037c31d8103004205045dc887f037204b412f8469082d097e19380ab004600541a9854d1c6e097c14a8d928373037c43f8bb90222040c01080ab00c601846068bfd0c7213843148b750a963b8c0dc411184e6037c31d8103064e008413b81410046005405687e10fb61844318878d0f261e5439587110e9e0dcc088846904c60b1c3e983a51f3a1f541fbc4a1082610ca088c3f70fad02b631d80dd01fa02b404d8061025a2f8c5f88bbd174e2e345f29049017a11ec2048345022102f60308be3044601b402a84d309be1f340be83c7017a3aec3a48289052212fc5f4864d2115105e3eb8d210f2a1d3c1fbc4ab09b90f8e13f80de857f1e342508413057d093e7078650820700840a08023002a040c09583e30fae098c0a0810302c20e4c0108141020604ac3dc83e3019205bc13b83bb06de037408a86950d561a9439286c107ee06a42e5824f109a1f3a155c1ff17c509ce5e080de84bb18ec2af41038042215c13b80df0042) (ReplayFast.packedGroup 6 0x3e5e2a38d648f9f0eec3e742ed82ee0bb27adc12b1eb5159e2c1856699bb160c66e4b31895e2cc27c4c583213d39b631e8e6c94c318f45304f8182ee3e227b9c6091f993a7602c8e9c9aeb01646ba4f5b82de20fa7aac371007601aa7a0c12f0f9e0dbc7258789001e000c7d54f3580de0d6a5cac60b17293cbe0278e59021d3c5e0ce86ba9e27186c32f82470fb53c261298e289e0b013c1a746bb894a104c07f84350d76093a77dc23b20792db626184e690bb069442e4b2d965a2db42c48b2a965b16042c28b2c9df315e438c854a9de701d403d83b29dc701dc03d849c9dc3048c1624edf8786121c3e04d899ae6362276ac5fb0bfa03ea737ce6f14fa12b45414bdd89422f7253aca730b3a29d22a2c5450c0910e6209843891370b9444d4ea183260be2639cc73094e12b455b4a0f941e2ac2749cdb504023092748c4f9174d29fe0f68a7e996b18b465a47399a86177a24fc739093d3a0e0e48d369cff09a480b4e7b8b6638442ef4e7989824032737c4a1094629ea5aacb5517ce42d45d841c3883a070a530c6430c7e2982736c6410c86292a72fc5ad0af1396e2f58e6c90d718a44354deb841237aa6fcc07b1bf1391617382e51209390e17282da9c7f35cc70a4e1d894e137270cc099014a096270ac425214137fe0598dfe9c2308d411d85789c1f08d410a4e019b1a3d7a6ffc0a104b137f60c480f1024d37e618b80309bef0c5c5cd8388974f006c0178ba69beb0c8c1c44ded9b66334e6c48cd29bd7163c2bc4de98dca1dfc24282da9bc3047c69b8fef1bbf090c0fb4dd987b60da2507ca6705c6283a6e5c6071181371e17283029b6709a48504c1f983e377c1b68de090cb21945f34d9b8c1e41cc7664d598c5635cc3024d2b9a5635626cccd7d0c09365e17289b49b2700dc0354d2f843636147f04d179a5e345a6c8ca8b05ca29026c6c09f013a0be26c5c447089e073a6c4c62d10d52e463038b909b0b15f42d982149afb09ac13680309ae709bc6b94d7b80963c12152c2a50c0935de22b844b0c09350e04f80a10b9134be6a18d2e9ae709c40184d6d87a210226b2c24503ed0f9625483e49ab3287417489d087cb0f9426e4d43840a07fc6014d418c5a10a413886049a7312cc0a04d378c5a39fa69ac603058134c617282d8916f0b8c45b4d2f9b5e3d6c60a467580ba19d24e3ca1305d2271a695c2e705ca26fa694c9f51486381c5464d25824a3fc23d8c6df0f61348e07680ef0c0934860c282f88da307043684b85970a400a1c0c3b11f620e043644d1d882612846524bcd9a862f341b78d409a37183c3098a0c804300843f9456789da159a68bcbf71b1e080c6cb4d15989e18c2689c2e7060134463048b429a130ccc6844d0f898a429a652cca50f09343641a86528f6f0b9c3db8b1e9a17342c25084a3161d342e59c84ad162934261988abe88030ccc1988ab487f710041fd80b4987718fc2518c3a9a0b18a430281b989fa06e219fc33f088933fe20e844500a20d4467ec02f03c9070e31481c2992f12cc64b4cef8b0633ba67dc375091133e609482d099ef160c4d44cef8c62386483f4ced86660cc455e4ceb9e261d4a5e3c2e70b262f1a674c0970e8a12ea673c07b1df133963ab900e99c339bc1fb4999933216042c1899a99bb13b42b44cdb8c7e390c84f4cd98c8218fc4c246fd8dfa0c0266bc1ed0a4d2eae1ec88788e773eec39d856697532ea45d54beb86662faa37ec6770df933562c784b31779334e2138e269983094c49a4cbb884e2e221c6c3d7071932d62138604995f0dd47e54ca58e6a122a39cc7390e5a0fda651c4b305c21f6a64fc3771c2e12342f884b30ace163c5de4c9d8b262c7a64dc2530ba119463b387af0ca1325e2c7865e992b12cc3314c9392be16144bb477588261dd2647c01b005e0d3a640c5e9178131d6279901498e72acc2548ac296bb18fc5ae4c71882641b233cc9770b0225e221bc679086d314603a807b0132029c837472989421ca2627c60f0c2618445034c4d87ae0f645de4c4980e64082622c6410c7e2d6a621c7971f8d2dce5b983b2988308d410b4c3b8f0a1cd470b4c39862e0e2a4d5c9ab0b0a25ba4d3c9a70b0a16044b54c33935216044d64c2b935216144b64c23a156194a610d02f1d9930762cb85ce982f2c7c17390aa96bb18f43208b5c97bb19045ee49a7934e16244b44999934e161c4cc47e189561f823efc4ab0fbd304631584ff0c09303e0678080981712ac2528b50980b1e3c73e4bff8bfe17ec5ff4c0187ca13625ffc1f30a952fd62558a9e97e718a43024bf18b0624fa58dc4b109562c6a58cc4ab09622c6258ec4ab09622c723aec7650eba149a5f7c41f00a201342224bed8b3a2ebc7499044966312942558b30908b160c422909e97d7427c5f4ccbb0eb52f8e199833115752f5e1e68bd697bf01441a94bdd88262f025ecc3331ff12f5e1ff838c97a707fc62d4bd1895a1e0a5e4c4eb0c22386a5e3d0ab163d0bf60d382fc978b18ac1624bc38df61ab40994bc18c1641a25dfc3ff09cd1ac639986b102652ef630d865e9773163c856471d8e3a0e2a5dbc7830ec22eba5d4c58317511c7605980a10e392ebe278859d0acd2eae4cc858b12d12ea62c289648e3b09645cd43a38e3a0e8a5d3c34f0a2d2c1625784ab09622c125d1c4b1161d2e862588a7a973f)) (q (ReplayFast.packedGroup 6 0x117e7bf8c6a817b2e1c0608c63015e02f462c820518be43c4637823321de319c29d81f720c2317422f807118da0f2c40650f1813a3dba877c16b04660f246ba880d00e243b60058c5d06ca146483040bd970e030405781c9147e415c63385190a6a31bc1e48db1017a3192875c28903e941962bc90649fa33f4462e50e9844a08cc62f8c6f01ae0f4c78350e787720c341bd50e5803607da41cc17b00b20a440048eab1d761b1400681ee8013001c004883890df087c11b823918b6318c0e0829103de1a9c437485f8b9a217a871cc6f21c30f241e590df98ce43762268c6c8de70bfc34c86f305120ab47968c5318aa04bc74e80db02a1436e0b7817118a60ae463150d981ae31ac1dd83bd18ce118463650d787760ef4633845f18d94356094812f024e314a719c3bd1c65434e6308e9918b143460b882250ea1433e0a88c54a19b01c41158eaaa197080c62d50c98402431e63082ad18b5406e778901aa18731841568c52a0b308145c3476f9466316c0e480cb0ede3a9c3a383c900ba430c28c906120ae3174121905918c605ec62981f9218b0ab463050c386de40de1e483628db308b410886d90b49404e08e82c29fa3074461cc2a718c12f4e1448c5d20223152519c203170d1ee61d28c388e0303c47e8464d877619343b787011d4e1c7c1b0901306120c2c1c98bd318c9193611385cd01960eec2d285a90ac2193451983611d4e1c8c1fc84d3015a31540bb817518c61ee46294a3382d60c24364849318aa05dc0ba8c631466314a5e9d037092631543e8817702ea31646318c5317a60ae47958c60a0f3081462c4f2ba0f2315c795813901e231540bb8ebd18c541e60b68c55027a37f27cacf9518ad3916290830b07920d9263cc4e108cd296e2989078940f162c4b7480998f220224e6c9cd14b60b8c50349bb939a0b9c4dd4d2b88a6112430248cb916e241c48f82e9129122de722891d05c624ca22fc45908be3a12454c89b116e232a44dc89b1151283e6958a0e999311943024c7d98fa430c63c8cc8a1870bfc63c8cf49897312c6134d19a18634641ce8c6aa1870e7c1ca8c68974f04bc08b4355805e07545d383548b230e542c885650e421c4c1bd4591872a164244ec6951aea003c1af489b913622726cbc6151a192a3611b8258836f061c0db4a4385ce365a4fac9f514860b8c5464ab7895612c455b472f88661cbc3ac802293770b944dd5085803600bc1a94b09895e12c45844ef385ca41a261dc5851875093e0d2824e97e710745f94e6585963faa6b0c41301fe10d242cce0b1cca381a421c84320f6210625784b109562104841884a908712ac2528843210621626a3c3451de533160128017021d2e363048b8c996f05246b04a5780f601e452b4c87a10a32da642cc851a8e057c6624bb382be321a20ac4151765201e2558806a183110c1a950bb814a028c17950b5814a028c17c50afa00a3e141d850ad868a07147f450ab8c7e16142588766947312ac2578a38984300b4215849d893a308424b4a8589562a12522c4a5095629127acc07900f63d62850c4c91e7134361728d0d1b8d1de630387789e170374285441b9e160862009c41b0025427e1d58fb2a11b05ec41f508b89d6418a83fc0c51ea941f62c18cda8b7313342dc50738c560b22837c6170c7a0ba475a506d89f615e266bc61919ad41ae27d85bd0af141a63218e28a0cb0c8c248839084bf127412f84969ff33fe47eb50558c0a152c159ce8504860acc0fa4d899b1200c277dc3df1df5414e31284cf0cc519ee17486131f8e19ec7664fc783da3f1a828c05700b201745e7504f80ae030c11080968e2b0c341bd8715067133ae250841309da0ccc011837719d5397e174826705b131ee27d8e5e98f331e48278c7a9a9f17641b94d3587fe0eb2663c5ad1f5d31e60b08c7a955305840ac8c78943317ec69a49cd9552286417489cc997318640f68faa8cfb381c171867c906b20d484b4c8d8c1612bc3b34c7f98fe057c0ac8c8c98ff31fc0b08d4e9913316c65c815b198d31ee644815918f5413e0af8d4a9077159441d5049807201aa823c1fb03ee0abc742504581c60452821d05b042940de1eb89a0a05f14d40fb502d86360d42813d05b1cb9408e297860484bb145412e5021861e0f041b05015806a01aa76ec58712a530e61e68c389d07099c16d4c21831a05420e8c1d1047a07d240bc81704a642aa60ec05f20be145a5cdc3cb0b550a7602c805b053929361c3849c8ffb130c24c47b3848a07ea2c8c3b907e915ae16582691d063782284c60920ca179c2f285088ad3183c31e90808a4f0a6414e817b02291496358843a8907189432f84c9072f0f5c1c442eb8b1e1dda169cb9b0b6215da12ac75f0f6509362528766838f164c307860709e23b343bb814118421e343c9817f04a6093412a87630ebe19dc2b585910ad214942938c1d0786017418781ed0d36071c38d8a4d0ffa120c1cb8378838f0b4c0e382eb1db9230630384b11181399e0288df89bc30b2c6f0448b9cce122a809c0cb1e1d403e74281f8a01314ec716421987820c3c1af41d9843208540ec8576a00305f408c4fdd89ea15e27e7c5af0af132561708c94874316241d04fcd8ae60e2a7e3c26705313f1625790809f63300c2908c289f5b41ac3184fab84ce0b8c14c4fa9838a145a7cfd05b042d) (ReplayFast.packedGroup 6 0x2e1a008c01118c6151462d8a3318c23d1462f41a39dce1692008c54518b6016c0788c5500de048406d802b02ee0044047828b0d6a083c1db83dd07be0f6434d8c6718da31a438d84870f920c3c16a81a306fd083e00880f501e6296c01680110626023c0788c5500de04840bb854518b6016c07980f5004a007c03380b505261a6436b802b0622085c62e81c1041d0c4602d856108c618142b883108627004404780f118aa01bc09081770a8a316c02d802d01e603d4012801f00ce02d4149869b0e360a2c35a80db005631b41898c69090e1f2416a8c5d042e15c42b0860506fe0c3c2328c6686273154189849907210c4e02d85610ae60c463688c5c85270a4c63683c70786319c6348fd119910a4e2308c67077631ac14983c118d10a4e14984032166118c302428b8022023c0788c5502ee151462d805b00de03d40798121005a025c1458c6d06220eec2308c66862300b407980f5002203c462a817700de04842a28c5b00b6023c04b8025003e019c1458c6d18d63c443dd42938b8a171c2b786570c090a2e1e38c670a862972047c01f004a019c05b825d016a0f4c635401181e231540bb854518b6048400f80250056019c6378011016e097405a8c6b079e0f441e68c6718da31a4290864f090e023c3b8871717361e8c0d1c561042e3172047c25d18d60f4463683cd18d2121c0478745097a134c0d1871118ad004663780f118aa05dc2a28c5b00b601bc0908b7b16fa1b5472986991d5619bc753811b08aa319c29087c506ca0044189831103de0a4c1458c610ce22e1c3c580690c6218ec47e4e5381e603c41e583c918da395463346d58c5231bc0788c5502ee151462d805b01ea03cc015860509f6085c62e81c105aa083c037812101b61b5475886b50d26053c1e483c508fa319c7298c688a8b43142a245498a8215243024545805607d2090ce5d043e00ac0fa8e5d0a8a31bc1198120a03f0dbc5c345459cba087c015902e8a7f14fc2a24e5d98b608bc631822918ba00ac72e46598cb215c43024fd187b215bc8264f2b82fe3cac1548c629f2f074c0ea8d2a9c6705cc7194bff84de2ffc6084791877e0f241e28c6b18ce31a403d87909f2b317c12285350f0f415c83c400582f604bc00285470cfe1a845d3454784ba01ac1b78c6700be34aa002c17b00b209740008005000600e40898c590d561a9482f870f0a321e1c633854718de0efc1198eaa9d87318c0bd8c5302e23e52754c25d07c231a468c83b907e535d611d8ec28f7728cc62f47a182763ada20bc36b1d510bb66ba835e832314ec62d40bd8cde0b1a033cb87082e02f4635825d0322319c0338c5b01620dc46328e2d089a1464299845518da31bc62986f105da08c441c8f3518c6062c62a4417817a31ac20b83bd18da06442268c66882f2e1c3d08c57017a31ac12e806718b61eec0378001000e31540c4818b18a6318c09784171f413a2639283f28f77064463387bb18de14cc0338c5b0406317c63085d91d111eee05e8c6b04ba0644633806718b6016c0b582ed04623aac341806b00061a5422a8c528f4302f4635825d00ce316c0b58183030206145c38c5318aa407c631806f045e0a4474e820305da317c3dd8c6e84bb03145c3419180ce316c3d08c53031e318c117816b0312315403780bd18d6060c62b80c9032231b402d8b8706de38cc2e583bb1d563a9c12e85211f2e31ba12ec36104020c2c62c8c6104ba31927cbc0bd18d61e84629818318ae03240c48c5500de05ac0338c5b00b6063c631822f032231b45c3836f1c66172c05880af0a32171c3ed855c9c6f0dac7b147a1817a31ac3d08c57077603246d8cf41170d1e8605e8c6b0776019c62d8181030a2e1c62a8c63018a1e82378c3c70de2319a05ec0bd170d1bc61e583c318de31a418e8102817b019c62d80af040602f215bcc3f18d108b60618b86824330e463141178a7607da033c067170e045c62980af05da31bc63086f1055a1a7208bc0af022e0a245c3806705da04bc0348c6f18ae1bc40c081870392415c80f8c6d1f2e14646339001078e1aac3878362817b3dfc62f406782d602bc5c3806720ae07dc83081fb18b21bc462e8289040a43246378071045a317c6298c61054e3dfc05e8c6b18ae435c0628181203e3a72033cb8700ae05ac05785190a6a14ec29c8c6f18ce0f240338c53031e06240c18c6318aa315c119806f018236c43498c651d6204840fa81d10376083c62e41218152028c0f990c9056e048480d8c5880cf14d4637853b18ce0f245c38067022f2e1c04e80af03ea072462c820504b2317a033cc6718de14640b58289022e1aac387836306ca019c005800f1d3a08cc1168fd118c51bc662c820521e2317a176c6f105da315a378c0af025e314c63086f118b60ab40fd81f50a72112c74246f1a1c204bc629845518ce03040b58057031e318c119818918aa01bc7558ea700d21f1222fc45518cd0bb687080af030606040c28c5318aa318c1768c5b0f42030c062845f18bd0bb60978c5700b201940c28c630466061c636864f0796060462a806f02d602bc04b869b0de21dcc71b85a90a3207ec830828905da317271bc0b1013a02bc2e58e3718be173478f8c6a817b2e1c0608c6302d602bc02b80bd05121a740e881fb18b2317429d8535040a319c6378c5f07924334341904906de))) (q (q (ReplayFast.packedGroup 6 0x314c0028c62827b0a9c179412189ea145a08cc13d024e022622584570549007e5c38089003d036e1228535215102f606a85d707a63c7a047c3150205022611d8f7e80cb05cc8254055970e015403285db18bd015600b806700aa08ec78840178012009c00b802900f631a41e08c670a662c92032c061219501565c3801f98be080c7ca8c5a80231a7483c4009805a0644633805518aa03dc07c8009076e0f241e383c1077631bc6368c6918d6124c1c8856f0c0a195c26f80ac80130024636808900ca015462a819118ce0044629801f011e317c78a8c6b017a36c462b40bd81120024636801f011e317c0128dff207902260448c5b0322319c0088c53024202f40bb8c6f0a4220e40b68c62817b02cc0448c5b001231b40c88c670022314c06d808b04ba08b46358c5f062208ec11a811918de31743548521017905de0448c5b0022314c09080db048e09046318c5d02f60a44786416d84721eea047c0f50113022402a8c5501f203dc0bb4089811208dc62f822d0022314c1218c6302f608f462e80710242036c015816c8113015462a80f9005a006400f8025005607d40fb852f1ab1019600f802500ce02dc12e80b507a231aa004c02b0012316c044824321d6002462d808904860044629817d0322319c02a8c5501f203dc09080db00564004355870f00ca3aec03880730016317463483650a32037c0fe857505761812032c02b00c902260048c5b00560224047822d18be08dc032c0650a3207da047cc63011e064463380db0022314c04490010d561c3c352800918b605f402a8c5501ee0164090802b1d7643340058c5d06ca08f428c8fef03f9023e0c88c6701b60044629808920021aac38786a50012316c0be80590242023c75d90cd21d9023e02a8c5501f208b462f8237208e146403240898012316c1448011032212cc02a8c5501f200ac14781f88013004462980090522022463140099466317c0c88c67011e31bc29082930022314c0be812101b601940048eba8113022462b8a3318be0644633808f18de148414984b300aa31540088c530242036c033828918c2404417d8c5d177a01c410780c1170d083e0be8cf90d2902265198c5f0322319c0478c6f0a420a4c0088c5302fa0484033820f0112002441c82890515083e5198c5f0322319c0478c6f0a420a4c0088c5300ce083c15b80648527004462980db046a08e462e8c6305220a4c800420f9466317c0088c5302fa048406d80671f1e1a52047ca3318be0044629817d0242036c033823b011e083c75d82b785120c4a107c02b00e201cc15b8c5c829f090461f405580aa316c3dd814f18de0044629806f0322319c090801f004a019c11d808f041e02d406980d7170e315c635812f07760d6a107c14f18de0044629817500de0644633805902420edc1ec83d30d3631a4635870f061e407c1af414f80aa316c3dd814f0322319c02a8c5b0a420044629823510de31720a7c19118ce015462d85210022314c033814f041e0194189c29105170bcc631420f8022314c02a8c5b041e0a44631814f06fd083e0c8828b18cd053e0c88c670792015462d85210022314c0ba806f0242036c1448ebb00cb0644633801118a6036c00f802500ce02dc12e80b518d60f441e68c6d0f3631a202ac02b029e0194116805518bd01960a783130056019410743138322319c00f802500ce0f241e383bb18de31b463582451e223e545c3414f8056053c1218c3903e9053e0a7825d045a31ac62f82371efd053e28c8c630a5e14d40a7819118ce31bc145c3c9041f0044629806f02ea036c0908eba829f06446338c6f07920044629817500de016409080db005a00ac144820f18be08b40fa81d10d261a6c0598c5d0d661c3c16a814f08fa15e41c88c69061e0d920c8c01118a606441458c5b0522318c5c3828900ce0c4c179437f80ce0bca189c23916ed0a2e29d828a86230044629801f004a019c188428b805a0a2c1b443119ece035c6318f070522316a145c19105120044629812101b600ac05983b707b60f541e781fd18da31a46358c5b02fa01cc12e829118c6318434a81291d7a2e1c0978c5683230044629812101b606441db83db07aa0f3c6368c6918d605f4039825d1d7506465c3828b18be00b41b4820303210a2e1888c6b003e0094033828b01ae35d48714311a1ba097401683690a3210a40088c530242036c0be83bd1d7601bc0048c5518b603dc2a4428b8022314c06d802d051608dc11c823518b6318c62e83690a32202c149c6a7058d0a2e0088c530242036c016801f004a019c05a80b701a62e1c62b812f02de3a740378c5501ee03e43d6420f846e00ac875416d9d76019614481f8802300440328c6f0476317c12280f59466316a032c16d002203c462a806f01ea03cc090820f18be08dc14580650526391c633429398b6016c1e4869304ba04e681f8c6a80cb0a2c008820f18be08dc62d805b01e2315411c8c63046a317416a816d00de048472986930526319c2908c61170e03040328c57027222ba149c011016600b41b4428b81e23154008820f18be08e4631823518ba0b5411b8c5b038205b4059812101b600b475886b30426053c2b0856508fa0e44634420f9466316c01580f301ea318415681f902ef14e4811416d802202cc0788c55003e00940b6817718ae318c3e18243174a) (ReplayFast.packedGroup 6 0x80c1008c5f18b2318406b80d318d6315c097816f000e1d4433f800900061a52003c01118a600140698c5702de2e1c097807100de2f4c0034009800a02dc050809b01322e1c0048f5500d631941b7851500a2319c780863b1c5a0c5423682d11ae6070a006c01118a6001405b80a1170e015c631817b00c6317c06b80d318d6315c097801f18b60a44100800d18b1007e0318c5f003e318c01ccb871d1a316401c80050022314c0698c57025e035c635817b016e015c76881d103a6317486686830a8d018e00f8b87040a080c0318c590392316a031c005013e2e1c10181f518b5007e631801f18b6018c0378c550012019c0a8406385120044629817b000a02dc04f8b8700ae3aac75386a50232018c0898c5f18ca081462c8a3f20ae319c28c8032823300446298005170e0024033829f18ae3a5c8674113970e001404d80990012018c62f8c6105460abc83c80798392406a031c005170e034c107401f851200446298c6302f6001405b80a1170e015c00f82010406316462f80d718d6003600387511d563a7433f86c5000600347aa806b03de31941b785191c5a319a003c00501ae31ac0088c53016e2e1c038800718ba044c13b8e4b18ca1a147aa401f8022314c0028b87025e315c0698b768023001405b8b8700ae0024033801101ae034c6358c57003e1c1c08c806321aa07f46308c5b055211546318c6702e208bc1b7863880c7018c03c8c5a8233001486c801081eb135425f4063a18a00440028b8700f2316c0bb862900c501e622f801f0e0e001400880d318ae035c63580b7170e0dbc1dd87c504320d8c6378c690a32353c62e82290cea05cc0c84063803e1c1c002801101ae31ac04f8b8702ee146443b845d18ce4364812401f800a00445c3801f18b605dc314844b1d0a3b44863801f8e3e2e1c1008c5918c2001400880d318ae035c63580b70142026c04c8b870012019c22a844b08ae114431d811918ce073c636851306de0eec00f84d507e61e9463283930b963aa42ab832509f60e2a008cb8718be432c0048067002243140934011823e317c002809f00222e1a00bc5150ab1001603180f500c608b45c380570012018400b80a5043e091411e824318de31746318071000a31ac1df85cd00f2319c1b7820518b207243b781390a3214e42d485a50c9e15946308c6d18d2007c326841718c904e60318017048a00141248c610c76177c2ae4079800a31ac00b823d18ba091463780b300c608b45c390090a763194802822b18d10016031800518ce14ec7c2832100f2196c65a866918c101e683c8b86800b005c0028079014a018c0308b870012081462c8c610392196c157801e800b2e1c03c8063000a196c83c4005970e005c11e8c5d0486318c0028c5718c218ec2728143176901e600b824518de08f462e80710486318c10f80b3014a018403185390a5e07c409c8c690346319418580788347036c63d87b8827331bc62e8071061e01e628c83c9045a2e1c02b800900ce081462c8c61003e31941b683611d4e0464755817b18a5007e13a901a802f0184031822d170e015c033801718d63a8c634807300f2319c1e0830f040a007c62c8c6118de415c74c869d055a089c28c8c6318a605ec5ea4079802e31ac0308067079e02d4014853b1f09005e0318b8700ce005c63383bb00f2146429a85390a5e31bc11385cd040a3164630876f1d321a7415685a90b4a318c1518c530ac2193c302817b18da1ea463483d70922339a03cc0630f0e2e1a031cc5f00f2018c62d8237002d018e1478c6b18be01e40318067052604e41df83b918de31a411d807b016904e662f81391ede31ba09ccc5f027208d462e8229051e31ac12e8b8700ae0a940388eab0d8a0b1c144829318c201e4031800900ce068c634807b016a08e46318291197a314a0d1cc5f027208d462e8229051e31ac12e8b8700ae0a940388eab0d8a0b1c34c86d70d361dcc0e081a30aca08e42d5821305d2318a152cc61054a317a149c23518ba08a45c38c61051e31ac12e8c5f00f204e402b80b3076e0f6c1ea83dd18da31a463781a31e5605f462941a38aca01c434d8773034508d611a8c5e851f40fc62f40db874a102a03cd03f1bfe319c09c8b8700ce31ac12e836f07760a3c6348efd1d4e1c8c06d8c5d00f23c1c62d82930b960fd481982770402316206dc209051e31a46338b8718d60dbc6ff8067056e316c02f80db1e0e15fc41d8c6e856f04e45c382290f523184152cf5f1d850a4e033884d0e150a3e6ff806700f63c1c62d8b8718c2080413f8c58841f05b462b41398272083c11ac23504b1083e12e8f6f18de083c62d852118ce14648028c69170e31741158c651bfe38b2115c56507c20f1401d83711a320c3438a85910a0a3d5a107c51900ce08dc6ff90a8822f3a140fb403387760dac79d40179f2e045a002cc610066317c115807103fa030414482ad000a314c635880d01ae08dc03383b70f223c1c00b8c6e806708ac03881fd21b60304144806100ae0024033820518c2316437981c9076e083c019806b051e3194028829280670edc0308009006600ec63282939bf2402463483c118cd083e17f820e851f0db4145c6f121bd083e00480670cfe1bbc79690ce83fb04bc861417782ee1a420c8c45118d905de0698c5701ae31ac0b6cc61000b0a2415682a70546)) (q (ReplayFast.packedGroup 6 0x358a405c151005603e41018dbd03ca07d463a81f681533e8c40580a9070635f23dec07104423aaa384c7bd0e1208625dac3b100820eb25d3c99d0b1625b25d2ccf713392e7e2ec8fdc973716243c24b8f896638925c3c3871f5d105e20b83028dbf1b7c65c46bb833e1aea5bec1a516f705243714b778c12161c1524b3785c62cdc65c4b61918e353465c4b4f82aa054c0ab80f9005a02c41b48466967f06340a946e385c61b8c4634b298c4a0c5440683688bab0fa42ea48f3894a2b423baca4314611d2e3ba874b10b915260aa80f9005a18b4405815302ae02c40c68d25031615241b447b580fa1f021f6c3ed100d1cfe39f873d0dda1ed44794a9b85f208e45c746b38d660c0a548c6010bfe048c07d448b894a2852218c4af0292104c2458e82823304641218430950b01447814a4da0323cfa51fc52d1c5918d607f8634946712ac5cf48f39cb6390a475c4ab149d02ee05d807e91cb069484b48c785c63a0a44dc4c9057e18943318877113523160d28dc6917b18042a248af895e2a12455c563042122a6470858311c915262a482c890ef109426490a1057e21dc24b83d91f4e14f47f8485b90b62a6a44dc18b05451b463688a9b033a23ca43ec8f5034a231a3ecc7d916c921de21284c9057e18943318b8910df062c7d1485790764272426ce7909823e6c273483b88a23e9c80648398b5e428241ac5fd0c063e7a406c4cd2051202e07b81548bb7162c2ed47f3894235823e4c1a70d691f160b78ba687070e0c61047c380e2413a3e0c4ab1f811ef61e087c08f770e5487347a9877638da0b6c4d302d91e860c187a08f4702e480a479b847234822dcc6250b711e463218de88f0f09a4669476b8c161daa3bfc4a3193d1dc602e8f8086b70f1c1ad476f8b062faa3aec60718851d362508c7084df09bc608474590fa20fa38bc0cd1f651c561ea871188921eb2385c04d1ce91bf60ba90448de7012c18b83a906a1036e1e680da843b09042b9821c886317ec21846f182fe193c84346ef8f7a37ca36ac24303f51b460cf81a5118912a625483331ff11ad66e386b39da63b32353c4a70a8f320484042df8a8e0b7a34ec76707da1d3483b8c9709b11a661748a088ceb18647e3467181fe1492334c1a7217d076e0f981da8caf182c7ed464d894a05246524639833a371a2edc4ad17b1064630581908ba303fc7d645cf84ce3d322e2c8350f31170e20f8bef1e9116ce1a6835300960ec22d5c14916c116a66c38d3f025e30c22c8c583128515d62de8fae8adf18243058ac48a8f01c475f454389ca3aba25fc04f21810c16235894d060a12fc31082cd04d2154449a89210a8617fc2a281371f4e2224228819d09321aec4a7454585860b1412181168a8718843028495129a067435d8425129d12fe140846b060a242423784730aa222244aa81ed057606cc49a819d03f235c2182c305092b11cc4444305860a24d2232cd711a5a04bc601430582520c14166846f12a206cc0d3895904b639da182c95908d6253412d828104a62424232846f1242254417184a71ba241a418282f488cb182c4a6860708d6256a231c1491d050c160d382e10b0216242c38edd12ae252c20784f507ba25544a78253060a1be437d872b0d9a118c0908fe9064e0fdc4a644638fea1fcc0ee8e05121211861348dec88bf129c305864310ae328c84444179ce20a62207c54f12a5102e170866687bf190c133877e87bb13241edc4251fbd0f4e03385ff14990dfe6768acb065e2c321b0c4a918010c4e1dd8f408397107c1c3825f0889018e27a806702423a940e5804900c50c4629a87b285f7170c32f42bb803600ac08742b784863da2157c04f1eb90aae0258f5c854b190c3b342a39e7a198a14fc2e305d229e2149c099014606d2147c77d0bda141a077c0ef1651020e0238082851710b42158e2684ef16bc3128660815700bc10a821b048202aa13ac27504ee2f941008d6e84ef081415542759ad22f841018d6684bb00ac00c81e4847b190c84042358b5e1982118c2e3045f0674416422d8b663d82011c333004508ae1a38444844717b470d421384d20b2c0848286834709a41658fe482db068c0b68ec6841f17a42f284af1fb5074e13482cb1a6d05b60b681a38c1e262a0bbc6fd0ba105b60bb81a30b6a05b40e9897e83fb0ed41d883170721074e0e98f7705c22a4423888eb03e306742df41d38b02074c23485e90bca181c5418471117a0646257819083a716042c781d307c212542e741d3898a183433184e705c2070e0ca85be834718444c1419181fe3f6a0bbc6110b7a260a0b6c2b5169d050e4d6899507d225b209ec07b07ae40ea09ccd3d1a0e04b461641198bf6180c16141139aca15e204dcbaf09e21d7204ac181036101e67f0902d0aed0186030807880cf0e1c2be40638102027c068840f042d015625784ab167d00e63058d1c803f18042fc82c080230ef40bf8750801b091c8204009913622a417382e91155001e0648f7c800b0ea47d940038006001462d82230462317c63785d904b500160048c57000602540028099170e019c0038c63044a43a462f8c6b02da00e2004c00501a6317c001822518c6088c62d905921a5000e001828b07760f241e38c6b18de015463640038006316c0068007800a027c033813d18c1000e006801118a6001405b8b8700ae) (ReplayFast.packedGroup 6 0x1d8439a82d50efd0a5636f877c84cb0d5c5de420b9442186c2d782b3046a2ef40c983a1041208fc83082f30b5e2ef430d823505c2099462d905c8047095c0a5856f052a008c105876f15ad082e199858b095a1232011c3330b1612b430d85af056608d45de82e103260e84104823f05e60c9401187530eb63ae439882d90bea10ca011c02309d2082c2bb429595a6104c14a90a7056612cc7128aea852b2b4c20984ad15d20a5457584f107362e3c5de439b86ee161462d8bb8852b289c5388ad30c3616bc11a8bbd05c212cc1d0820920c20a542f582d90dd611cc763874f11a619a456f42958b5e2ef4259861b046a064c1708a270826316c1cd8265052a0b6427486eb0aee1cf467d426584ca0b3422882c487433dc462f8fce87370b845138c5b13ba0bcc133823f052a13a47e74257829615bc12b8ab3156a104c55c8a1f18b6156c85384b305662aec2c1864c85671b842da862309f60acc66342958eda3e0c373837505b208247b84257829615bc12b8ad315822b6c200858b095a0a5483e8ad6852b100462d85af1d8e1a9c5684257852a095c4a643578b1e2e3216bcc5b180a1df2159ce310712415214ac4a3052a052c2b78c5b158a2bbc538841305662bac2c283771876389425990a715d2184427882d70ad90ace5778413094616bc1598ae9214e331c37084b306ea0b8424490b11f7d0ace2518611056616bc20984a31cfa1e34372872b0e6e0fdc1cd84890966197c2fc86271f9e1eac4ee42b398b618ca14aca271446288412bc3330b162f72105c269071218120a5c2b3052a082c0a58ab5143e29a455e856f18b62acc2098257066b12cc32642579566128462d87830cee2ef40a6c58f1935052e159856f0816052c56084010cb22b5a0a5c40b05660a5410583eb0ade148c1ab8acb14d60d5c417883106ee128c62d8b9b0f062e343e987350dea19dc2c78595041a1dfc5de814b029a12cc24484191d8e2b0c1d08539066a095c33587bc8a47128c20582b3052a2b245f1848d8826316c5e0440b8566082c1f5856f0bf62b121f5ca2b144e2884511835786660ddc6758cd506ad082e159829504162ad455f8ab30657316c2508dca84170acc14a856f18b615fc5608a2110622b24565882f158a2b341bb8523158e188c535837709462e6c66d87d3171a1cd475c832b066a0834105858f0b2a0fac5148c3b091a17d4259840b05b528a60a5814d1d290fae1f582572005148e2918aca8edf0ccc32cc4ad20f915fe2b782b30afe17ec14a84ad0ade316c3c1877d0eb21e3c1998f8900462be42f386308c3b12cc85245fb95d62b4c2098149187515fe2568a2b144e288c209876e8aab00e42598c5c85670acc1c485750ab112462ed887e871317ec6fa84911ee90c96511857f14510ace2aa8e310abe31341c48325056619644a542b38c3618142de861d056639aa2bfccdf0eb61cc41fb45558aaa252c2bf865998b631bc2b78953129a128c635833318b617067fd83f68aff13ec2de857e8aab19642aa861b1cd6416c2e0821498df2b4c5608ad915aa100425688728aab15d42aa4c6d8c22420232cc23f042a07640eb865898d716242c58aec810f021c84a8049024131a65668d0915dd319e631860498cb06944684c6380423c9a630c4c30cbd317e280839698bb16f4852475d8dfe1d7262dc643124131663208e2281af035c7834c5786da371262ac30b066d314e2f285ef1f59310e2c38c8c987f35ac6d284d51b4530e65f38c2f09aa30b2610c64f05313046209819098030eec1af448189824272009c4810025022e045806a97d7325441644a98b1612a25f2c2e306052f86094847a85230a4468f4bd9894a0a925eac4d70bfe3f7a439c60910e520d611f883497a70bc48294ba387321e021abcf8906ae159a546ca8d190d05660ac815f02b633420acc00302b2324240ac07710292a36642816102b231da44ec14914d90bb644e800b05d9124624883d71be9019626a806494cf094c4d6485f8c12182c5a0480b87720e641f98ed700fd1f2e70484448f7f32d46c4435b80de0d6a3cdc62b085b09a4775442b885a10ac018466f94162ab41718a6286470c8c73f45fd87760efc1dc8e028bab0efc2e683f88a7316242ea42c7880a177a11dc63d0c86299a108c1c1045208420fcc3d91f9904e60378eec80cb0ee406480651e6103e62578ba281e70efc42f40159a0e00547d38d6301e604e47f540f3802a3e9c6b18d0701f203cc14381399016057c65540f9802a3e9c6b18d0702b2057c6c18cab030603340da8471024d005600a8dd701f21efc7918da3040a30b200ac0f900ea1efc75982871fd63c842fe8015206a379c46586611df6198a07cc7bf1a0e32ac07c828704da3e6c0fc40f99a0e32ac01e87bf1a7a037407c8dd72072034c5468dcf1b7a04e429c8de705223e8435186a90f9619bc18482c70a3237fc12c823b06d237ec3cf8df28a73061411c879b05e609a431382c483f3057c6b140f99956341c3df815f1ac63e6c015801901f203dc61682031b7a079428986050a7218b40fc47bf9a0e360c3df816119551efe616880b1b461efc06782051bad1efe405828704da17f47f58d83028a341c69e812b010a2ed40ac8d631f46062c3df8de70cc60022405c049010203346c18d07185a033c6eb809d013e012413c880b02b2))))) (q (q (q (ReplayFast.packedGroup 6 0x316c5668aef15fa27945178adb095e161c2e7470b93ce278c31185870ad11bd63188ecd0c26279a159c2b31dba2bb2375c4af094a2b0214fc6eb13861bac14f8a108dd71dd41718a4313cd1ba682d821a8cd71824831431f863e1eb2011c66b08d6008a373c47511ad19ae335846d004519ae444895b0dce19ac25584a511362b42335c6e70cd6254c49a819d0c4a1bac20c895104ee0b8437446eb8c0e316c3b38eff0f1a0b8473e86e10cc62b8425990888dcf11a4011414b846a052c32f46df8ea61bd466e46bf894a4202353c1491c2d19de25284b1156919ae011846b0abd19a60858e648ccf1e5c37f8eca8cb306741298b208aff289c5388adf13ba0b8c0d2857e8c9b0b8c463815d0b7d18ce07d822b0061188e25289d88c3b1294511460d944e2bbc53888d304622772132c4c904c9093662d824d14d917ee01c858115d517de29590a28be7188c2de86668bb7028405881ae864b31ac1928ab88b2b121c38444cd9a66349c1028bca85f7189426682fa8aff2bbc538882d13b915d60678084804300843e5456d80422052215c0210855155601087be8a8f0084385428b80420a2a09ec021027903be01080ee837300840dc453980423412291c0211b3108b6010822c89870084733400d80420032254c0211ab1129e0108fd48943008477d449b804237e2247c0210f0d12360108e3e88c30084230445f804235f2209c0211ae50fee010903c87d700847da43dd804238f21d7c0211c4d02d601080b480630084018437f804238221abc253066b067418343338a0232ea192c58b0b0e2af201cc5830b0e2bda011c023056a00e216bc23f04690ad626490a704cb189442b4039807225320e1c147057d00e64ac8935007224840e18edd12a20694129845e838711bc01c414d895e12c4559403992b6256401184c90386008c490814d129a161c01c860d0c22197c331858f05c209942538ae118ba109483a8ae284cb161c19a40398b0e00e20e1c023029a161c13289210ade0ad453583250386130c306861118c2198c563858f05c216f421290751591070e010849b098618c43c687970dca1bfc16b89d70c4e318433182e1048e0bc41fd81c316d90b5e46382e302ba0c0a15ac14d18b612bc6884265829a15bc1328acb15662b34258832484cb053462d826518e60ad416b8abd15fa0dfc635854685af15bc62d858705ae2afc1ab8ae485af15bc6398324856b29a453b825714dd099662d8265157a2bf415a8c6b095a4202132c14d0ade0b5c2c38023098615bc62d8abf18d212b4439877d15e61d5c62e8f8915f105360118333158a053456f8aed094e09941ee8aea829b008c562856f095e2bb476e8a7115de316c3c1867702990cce2b78023158a29c455c8aed095a31ac62d87830cee0ccc56f835787d2201a199c4ad18d62bbc576814d98b640c44ee8627029a318212bc4ad066612a42f385e90e5d082e2ed8fd6807318c43c68c5b1919008e4a682570072008c105856f12420ebc4a7856f06ae24d42a883eb15c21aec23988d487d709a4598861b18b605244a8874b09662ef42d785d708322eac7e5908a875f15441d78a6d15a22b544ec81a5166d0ebe62d841306ae0ebc53989c309d6099c30c81ed1cc2335439343af875e2b845be89de875f104c62d84eb02920ebc4ed86bb08e6227a1d7c2670c3217dc4634257924200e44a78479126a3c5c444416d82922d8201cc94d0416008c490816d1662253c2b78953126a00e420c89510b5e05243a584b31e7100e62098c5b007229dc5728149100e2f743c2864b07c20c9c39a86bf091e095c3e0403998b60ebc0a480390efa12cc3c790a71cfa29ca1d7c41318b62f743be83270f1e39f41d783e10c9a201c25990a715c10ebe62d864b0d7e1e1439a81490c9a123c2598375214e0ebc3da8ae082db248410580230ade102c62d895308320fac56d816d1f89122600e86c88833160c4ab43eb98b605241f5440b8b5e3b1a200c4fb1df10fae25084130f0a2f0439a8327091e0dd469a43a182921fcc7f18e82873708242bc420b929a082c011856f1242253c4a989590b0e12842098c5b0f061e143ac87351d7205243268fbb09660dd45de87db0b1e0b8483b82db07c217cc7e5850687130b8c519435795be1aec23988d28657012c790420b929a082c4a7425780fa0dd41d7420b92b6082c19584a118b6095c57b85831b95095e2b7820b04ae0cae2508aed15d6099662d85811b962bba105c56f0416099456c8adb05af12bc192426584160994159c58712b109962b7820b04ca0acc16b832b15e616f41ab433598b6372a192cc5b1685095e62d825685af0994159841305ae2bf453b83250c4e0cd21abc62708260cd662d83350cbd0c9662d84a10f0619dc0a642d789420b5a159c4a10826316c15987670c961e34376832506ae382c53b435798b6381c104903120d62bca192c9df0aea16f41ba861d18b10ace250841318b613ac15982670c323882159cc5b18da2792132cc5b144628b4517825789422d0a105cad3144e2bb41058ae91dba316c0a4855484172b4c5768aef0942316c3088edd2101008e011894a82970e8411f81d90712409a011c257029615bc0118ac1158a128c2c5820b159209942a88ac684cb288453583770b16128c62d8473119a09942628ac3034e1e0c3c2856d1dfe) (q (ReplayFast.packedGroup 6 0x11a4276c62f05a2221c244c1b3127a24d40cf909a87070d0c22f4013802622ac49f432983da35c214ec2031ba1004e309863f0b060a74705884519de1e343cb83270ec61bfc81880130706122442f83ff1a6a0dd42b3858f0bbe092436380cf1ebe215c7c6808106521992244cc8d1182257a1c1c4891471004e234842f0c7e160c14e861319de40c442283271086122452283df1fee0e0c083810d0f8220bc00944899c161e5c37f878b0db6184c1718fab03fe0c021efc4b112450a762c186130c7e18c43c6829d191a24e2194cb6d09110a7630986310f1a1d547c483270c7e160c14e893d0ec6181c6e590ab094a24ec7fb825f021a0dd42b3858f126e217c1ff8c0f0bbd0a762558dca841b2434656890e81cf03fc2578c53191901162c089448073161449b4013883a18fc3098583108a40c4193844501ce184c6778845008a18fc2c190311c161e343b18fbd09da1d5401c83290026291412f83750ace12ac3ea40e78c26211467780451c161e343b18fbd09da160c3aa80230b760ca452280139c161e2c36d878d0dca184c3038267118e216410683df053a039c00945bb8c4a16ec6fe82be915b1614485460d9fd2351c30690ac91572244118892a8fcb23bc3f28a968a7b203429e47c18c061f022eac0cb0ba9088e2f2822281eb0ef407a435583920d5244fc3d720c90c4e0608312838f16040e3489d8316054a42fc3ff07692036312880c8843181c42f433f88420cfa38ac31d0e290a3e304828e8137167404d40f3844e03ca247c5ff091d088e322822290b7031c868400782e6001a07ac17301e90d5600d835489df09a46f04329865213bc28346d18da2160c47787e510b520c631486011062117a2e8c5d11b9521ce3028ef108823c1242bc307060206740044851864e3e2227ec4fd197520c61b3854a905f3c642128538902b12945254807895e12944f747d3894a249a3e5c4ab12211f0613583250456117a3dfcc8d1219174632185e50bde18fc51e85d111611ed625284b11625093631b878d0eaa1e3c3038dcb051e0932107c607041e3f123d6c4a513f11e1e2528b028eff12bc2588b0a8eeb12bc2588b0c8edf133c79c476d937627323adcc8915522ecc6a4457f895e15fa3abc4ab096227aa3a5c4af09622c4239ec4af17411bc61e586f08e6b244c2c189168b2316445f88aa28e5f12bc25889e88847108c1d74727929616144ab40398c5e00e220cc41912a516ae2d58a648e1710a41d746f58bde10ca375c2f120251b9e691810e8b77132484e42ef85de16ec459437f86860dfa215c42b092d183627b860c86ff13cc1a5837e8d3f176c273469989ea3502089d061022516c62d889a08c4706740d288f087cb06941f2461d875e13dc230460d89f20c922fdc4f308c1173e2c28377176d1716017801d03c915fe2588b06849b190c12644cb883a119a0ecc1d90af5097e20f825e88c710942658d2486ff0dfc2544325821a0c92155c3ad05560ec2213c3ff0b6634d2107c0ff041d0c960838030853718f475a424d8c7e294a11ec71920d508be2138538845300e44ad420b973a1dea01cc023053e00e41058229045e3b342bf878d0f161e5c37282610dfe3a0c0a48a6d118a2b42117c20b00460a7c766878d0f161b9411782611d062274766878d0dca3a0c3c5826116b206740a48475119d08be23a824c8453008c2318475045d082e01189e7136a270c35a819d034a227c23a89da8073008c14f80390416184c14d86310f1a1e2c3cb86e50db61bfc192812908c60fc43bb83cb0afe099c3bd8e5f1b360a6403780e3038208a411e8b590d3e0c0211ec613115e08f44558e810df915fe5088b691449118e53c884915cd0c9601c847b0537082c01184710c260a7c1178ecd07e21ddc3c6878b0f2e0f2c37286db0dfe0934133877b1cbe0a6c14c806f01c608a41928b591db62dc434f4325828e052473c8a6c849b28445b888ac845f29e411788d88417008c14f89e713ba26d44e189d70c1e0fc425786b5096608f40ca81a50b16276c5df89d48073008c62d803904162c045778afd13ca28bc3048587049a2b6c130878513ca29dc2558ae5054a0674373426185d2383475c86550966098474142a58b8a1b8c2598261828e0982126c149094a173a105c023053e082c30982a5007218c43c687970dca1bfc7418147064a118c1f884b304c209340a48ad8849b181c2c3824d04a6344a231c6e51d062bfc53c8b7702ba20b2192c60d08ea15fa105c02313ba0a7c4f1858713ce183c62d870b210212c410542a58072008c5138a2d0b0e28c44da8c5b053e40c43bb83f1096218742c984b3143e107c7ef8a2a8417214450487770b1e188a01cc95b08c615bc37586f50c1e3b343c6878b0dca3834192803913ae2b2c1748e5f0b0e1a6480582a504122b1c56484b109f6019c55940399d9a1e34372860f18b6082c393877b1cbe051c10485fb157a32341e980388bf73b343c68c5b18850c963728c5b158a2bb44ee877b1cbe32340a38209064a0f4c2fd472798b6310c4f146f58046316c57889e715fe2b3c30985871f891bae0118a27144228b45188587095e15a2311c9e113be2e1c4ea45cf8f0a3ae43bd446380460a7c2e786eb00460a7c2b78c5b0dea1e34372876712a6161c3118a2d08c62b62311c9e3136a188c5bb45cf8ade) (ReplayFast.packedGroup 6 0x350c163494b940e162c48b8d131215245e2c58936920b235c464490195f22afc1bb8ada8f57371c68686f90b1e1b943d58fdc912f42042c389ae8f973d9445887ca902b110c44b448b894a122c54a881505c627f2245c8fb05ce0ba424548fb9dca27221d0ca63141624045a583a116bd234e47d8b4116a6295478b8aa4915b26b42c3899c83b340140ec802f1209225e32686888d771aec44b438386960e0a3c1cbe711a635fa06cc0d901691d663c18b9517821d6484c45018a0202ae05588ac8b8f027c05085c6920b140446746518c7a194247ec9750b16257a477cb4b0b262d321f4c3e911de2d0247bc4af0ff5200e25784a516711fee4fa89c705ca0b9c4db457790061fea120c57d048215da477c32d06622c8a1f4c32f06622c3a1f3c3e707d12386304860b11c1235e0cf819d153d235647b81a51191234e1b68d809173319445c48b188be02ac45841d986d2297480280b303b1108e2118be6919f36142bb48c38c46230a466c5350af110c62188b40916f19043218a488d77161c448892b12ea260435d898c912f225c497897913261aec4c348b18c0222b422f48af8c82190c52348ad870a15f2455c8fd168a30445ab4893912616242c389649127266c2c5896a90c72d2c5af8a6312021aec5b248598c2e07b404d48579eca1f2a422c5150ab520be1b68daa837318a40dc854a905b233c46c84b511a11fa622786048fc3110c79742018402207a385c61903da1f82296c52d1a551966028865889532e2465d870a825704ac25447cb89f608ba095c7cb175a04ac3f447e186ee026a001c415103e0db463f80030fc2056c65f422f90d608bc01847fda00a29747f047cb825a1f2c3f047eb86e20dbc6ee47e9a1722eea3f0cccd06da333a3e5c131025e32c41b68cb28f7f13ec5f94787805a0d4a1f4cafd157e0fa457244018b5a10023adc4f90a2d080654682010eb509ce1398c7a8ec707441888fdc8ddf1bbc60144a9979a12a44318bce8eaf31ec39acfdd0ab51bbe6dc836f1b79090612082148d5f013c3734689809e0d4a211c4231b05199628a86588bb737546e9836d182916ee2dd85da8cb333f41a9464d805a0074087436b97f62ff41b58bf88bb73034603836b181116ee2dd837106de370a2ddcc571b91159e01b80350005158e60c836b183512a61b8836d1a8912263778489188e30b2218ca55140610c45a94489a16e0dac613442386e235fa1abc60b0f061d6419885070be22f02148c4a70826428a147cd3507221b242ed8bbe846342ac3c3420d894a2cea0bfc4b112bd05a625884a512c104063aa87631f1232bc2b34045a02e06e42544013808a245c00984710201059625889c4820301143e580450026059410680e7072618dc3c687950f2e1ae43a786ff121a241c3f387e91222069442e8e1d060e0c0c25983bd02fe032c12587510d1204040a3900d120a05244874101834a1f840808168841b011431f87351b9505960228757008a18fc4568dca808b01142388012808b01140b2820c81cf351c08580e6841b01144a1416593222dac496415d8c621e343c78755051d01160098471002611b40ae8613008a18c43cb86ff0f1a18fc14881650b0232320b2c92f02ca264a080c10100fd057630980450c621e5c37f878b1c1a1e34372863f002605742368471052208c445b882d034a265c494820d191908c630986310f161b6c312854d046224a465c898e8463184c31887950e9e08c2148c973124a05960d28be482bb011431f8613002611c423681652102160c0ae41658c2618c43c686e502c908361068e06846306945f5885c841b158c58f40458c7e004c236820d008a11c43098290841b184c009846d08e224e445782310c7e18c4840878d0dca247c13383570a9a09941064357923e232c4a487770ac60b62118c01308da164431f86130cca4202106c941172224ea0e1c4f10b3a335a0b3ca7b07ee29f20b2c64d1471058e2c2892282bb26345b5892a81cf0d14306833f08461112009c013122e004c44a801301ce07c4171892c81cf250c009c0131106004c07386370f2e1bfc0ae83571231057600980e702ba18dc3ca86af0f1a1cac35c863f0c0e06740f890ab1216058c3248165121a232c07f8167038608320b2c7eb068a18340f181e1004203f409980691211058e31b878d1b961efc25283450c1a16ec487415d8e6a18fc6e586370f1a1d5430387cb12261efc0f890ab094a3e24485890f064e217c20f8ff711963a3c7f387fc81cf241c009c63f0c5e0b4430386130c621e5c3c786ff0026039c12d8887112e16043be8253060e05740b281631ab6328467a8e8f1fcd039e11880e70c261962073c2310b02184c318878d0912039c49c44898c5e0b4423484888f83067c49e42318f82004c118892e8fab13cc5f947c180262512332c4af127113b6317855e852322bc84040138c2618c43c586db002613b41488665110a32e42a688928ccb07c41708f77116d16ee1428ff6852313b4317801308f6184c318878d0c0e42ac0d987950e9e18bc1688291111e222c44481a510ba12ac1a284b309ba35fc1f0837118710a4631782d1033a07c42a6841d11960b843128663201e11441488d7089db221c30986310f1a1cac3ca86af09da16ec49a893900d212bc07f87f3087604cc49d832d032a13045df89368b77))) (q (q (ReplayFast.packedGroup 6 0x11ec29a8ec6838b01540a5815303e61074115835682a7054c02a814b0c4e093468790a70b6a08042ff84f31e92013402881c508f509362af805502a6052c279826904fe35dc5e2422b80aa189c13487d5083a3d24086822a82cf2cc44cc86410809054e0b3814b02a6343c23d42019b6611645ba41538296059c0a9847b031b226c7638f770b7a0b844cc82a282cf01540a58269214613fc27e8167064a38641408d1682cf0154234814b04d2428c27f841d0f7e054c27e86271fd6226c17d818d088a336443c83290a7a0c9c17082a9099619742af81670c6601d442183b107c208045d2886d10d21f8c414860905f9080612686d10b7e16420b3c1b3115a08020a9c05504d2052c3ea84f30c4e0f9c0a5805504d21f5423d805504d2052c63a816705e213cc28b84250852055427e8ec70b7a1a5c0ed815306920afc03a8099035e08020a9c05504d2052c63a84251d8e16f43ea854d080a269c4b2414b80aa189c0a5826505ae07740e490571d16359405280af05de3ddc7dc84c902a61984134861d08c2048c77b8a9085af0154132814b0aba0bbc0fb82bb1fd60a9c7bb847a84cb052c02a862704d2428c20e81d505c60b5a0a5c14b050a09940a5855d08f63b1c14085d91a2d09962ad80550666099466c814b021a041c13490a30aba1834253857706cd0cce02a855d0296189c13483331996116c1d0855a88b709a4851850306490afe01885f30aa9059e3138a1908b60b220a5c55b0a7e11ec02a88770296157476385af00aa14fc3128cd92106210415f414b8ab6015444d855d0b720bbc5e9853f029611ec76384c507fe16bc5df83eb03f9052e29f847b00aa226c2ae853f17a63fac3138f770552059c0a58405928e2624498897b1e2e22620b3c4c5035e27120a5cf7705c213140a58627080a139c0ca85bf0cc6059c43f46638bfe14f463c41679b66145c20883271cde1cac39b843302ce2a0c50986a71511198635d86c9166222ba312c2690c3a11842f9c6271522048c0a982f1059114fe02a841d04d2428c22285110ab508ae1158cfe899f28d41bb8a488907137c2ef42a3884224bc40182a287cf1abc28b43a189ea1abc090438999b20d9e4218dcb10210d5e02a826905c601547f582a711650ca631382c908a2198a171c53f1ac90b5e6ef8660857f20442bb8dca856b23b41bb88da846b1ccc37f8235128d0a8e4d48947135a18fc784427794ce251a11fc105021200c211ec6df1aa108d618181a51329062e5408aab06ee2a4a0b6c9790b12257a02ac62500aa132433182a30316403202ac16d00aa11c411a8cd90026302c15a90a70a9a12cc23682e3045225ec5d28356846b0154312823504ee08f411f8c7a82db226c02a82b51a1e05b423d42b590c608f602a8625046a09dc2d7823f0e6905b602a82b500aa11a40b690a70dc2153426782f3047e31ec00989bb174a0e220b6c41d0c4a403c02a818d08d20b440d982d7047a004c0b682bf036622dc6a5814913110afe50e8a59137e0694194423d8b5e1d5a07cc61304ce41c202ac55f01f201542ae87dd047a282c5318aad057e19bc3be8471074108f62ae80f909e6189400985bd047a3f741b3854a81f303e42af42bf96ca1b8c0a38149057e2d7a07cc0550aba03e400989ac81f313cc31285bd047a3f84241854a80ab157c3b789470ede17cc2ae825301f20f9c02a87dd89e63fa43ee827d17e50f9e7bb84690efa0b844018c33120903e6129876f0be603e4129825b16362cb44e383e681f32cb47bb846905c203e4482c9c71c52182c4bd45f38aba13cc31285bd047a3f747f085f30a951dbe2ae8625002613ec2de823d0a96157c7ee8fe10be7120c1b3c367047e1dbc179436786ce16f452b84fb0c4a17cc22c8b890a46078c300448386ce16f424148d38962129458a46418c82372a1c4c60907110f9e20383e7170905b60b68a4e8dc7069437148b7834a24120b6c16d153d1f6618b871c87073d641c1812080ab01544bd860b0fb10e264988643123624c44a38389132922b62ba83e30bbd22ae72b8e9104291f6600989c7186626d43ec81a5136e3c220b6cb51140205b45b148638026251c48d89a3126205b44c447eb92da16244d6477d9eee39e40c58a4c8ac7307c3f585628dd710945c444318c4e1baa171caa505c610c2364c421115a22dc401886311a622ac672877c8d3f0e44364869e8c03180422f83490a2d0b5e4e182d70469197e1f48c68846b16bc32f823485c729541718a0293ab03543eb49cd88a20a8a4ddcaa50fca26ea4e3c6430c7e297a4e2cb8b09cd270e34b8e410cc126ee5a98a5516f6280a4dbca4f05c628024daceff12620b8c48d445b8852116c7608662831b054c0c5818d0cc5215e41888568cbf3da432f499b96e6011c74f8081075a0284528479d8462184458442318c0e4204318877f095e08c43c646bd8102033c16345e98c0e1e7484086bd0e6217a4308824e932342d400f4975940e267a055cc63015600c2457c509115e372a120c4e9048124be4978636849f2cc421a8b35150e28ec1278b3c841b12bc106496b895e24924b2c6370c0e24be4978963895e12944b8492f8f1e19043be48399256161c49746418c82190c493414b8b5e189441c814a929b19244a6494f8b16258a1e9c209028e0f4a4a6d0810b16245c0f8888a858f) (ReplayFast.packedGroup 6 0x202a116c589126d076e7ac81210d32076a01cc0391285086e27a857d0b623f720a5c60702961e3431885e51901052e395814a841718b441d848083e302cc74341e98bfe22f20edc34b06860a420d6c44709cd037e3158e4101be086c34b86e903ae2ffc22e9072835716244d7416d835606b4116414b8dea1d9a070c62f023e0384134814b0c5613cc0b682cb1cca145c63a8ef1023a08fc85a81370f3504760f981db178a286408e8fd882db18bc0a5854d19e603840a5854d0c6e1e34395820b02da0c9c279826918ea10440f48e1512c507a62e884330cf105b619380e102961534317811f09e618ac105826918ea104431b878d0e5638544b1816d08660d243e581f30a5a35dc83982e11c2625f20b6c6370f1a1cac73689631b9610cc0b6414b8c5e047c070814b049a145c1938e6501fa082c13481f103d23b343c686b90e56068c70a8db308e20b8459884110eee10ec127859d12ed07c6070814b03d2074c0d1906105c20bac7ee41e981c2052c317811f049a145c732832701fa082c6d98411086e25f20a5c62f03e2052c67981210a2e13dc105811f08f6217c1ff828f0d7a0064426414b81c2082c0f881210c5e145c0f4814b1d9a1e34395860f09ee047c530847b0e3a3e7411882930aee1c9c649832d041a08d407e8cad12c108d628b85491522014c253420d810a350c45641f181c2082c10682650c1e07c4766878d0e560a8c1a0862f023e09a411a42a38c5e047c53083271cb21f64151842509390a8e118829399260fdc4b085851309052e317811f0296269c2b4426581c2082c10681f10c5e047c134862d1de207a411ac47b06920ffc35e85110762385434f41e98c5e047c530874b03d1083610684f50c5e1574193820b01c209a4766878d0e56099411a8e7b1c2a36cc208829312c610ca149c0e11b66082c317847b088e139c73185df0b1e1ddc49c82e5124909962ae84f504c9083627a80e1041609a4317811f05263854736820d1b950a4e31780e10c9213d4193820b023e18dc3c6872b1b661044219897c84cb323c467822b1c2a37da126c4f909ee0b2c7328213020a08fc0a98990846b0e942eb8fe08417082c678820b1f52043408381210c1a18bc28b84a70aee41ec1c4855c841703841348511214507c6317855c83d326ac6e540e18c5e021c0098121064e183408f80e103d23b34486878b1c1a1e34395801309ea0fdc0f887770b1e135c48741f187ee004c47b843308223fb447d41e98c5e021c306801302420c9c070811f002613d40f48ecd0f1638343c6872b0dca0fdc0f887770b1e15e426b82091cbe249a0f8c3f7002623dc17482e7086628542088fec83d33b343c686e500261fec3bb858f0af2082472f892481c318bc08f891d0c5e03e4043801302420c9c280860109ea158430986310f1a1e4c3c5872b0ebe1b6c08f860d12fa12bc219843b082217c42fa80e101fe1814314855d0b9607a414c81ed134907a63b6829f03da335c294852704660d742d386a881f33d640094087810e03e20eac8931752162c491890b1cbe19ec1048c7b12cd0596499864303a903e608f80f9046a3b34465878d07e21b9425981650e5e05a4105896a82cb047c4658ecd0f1611b40b483df04c205940f8888281f308d42b488cb0c1e18f4766877707e21e343cb83cb0dca1bfc0f4894d122e162c4a581291246242c125825101f23cd43bd41e99126004c49589131d9a1e2c36d878d0dca1ddc1f883cb0b96183c2b0867b04ce397c14c81e90db108d611a8b1d08d21d2a11ac9330c8625d40ead081037b184c48e416382c624b2043c087023e06f400988cb0eee0fc42c784b31fba048474888ab02ce3964057842503a9021e08f81bd010e04a4499891d0026158430982670c621e343c586e50db6232c07c82d905b60a6437e86a31d620842043c0130ec6048427a808705a239647978d170d8e38447318151101106f62368013070604843f081bc8457383c5cf41d582a212620e3ce931b3907160be8744837b0b44143418d84b6345a0b3cfdd1fc2085405989a082972c243a58775038e1dfa08fc0550296059c08f81d3214e14bc2238db2823f052c02a81a305c2059c2dc811f03a60b2c23682ef04d210c431384ef0ad64184854854500560754732842502a23f3c43c8471031a06f420182aa837b01540a582cb02ce11b40e985b903460b84277856b05de09a421890a9023e189c2a28e650056054483081d51f9e1094238818d01fa10445d48b3119b206f432b897a837b2cc466c85e8831b10945988411016e047c0948e910eb6100c193900903fa3b147bd8447031a25ec11a8432831b06340de8c3f127906f60de824b1aaa36846d2835b1a4d06360c681c510e224f20e2c205187224f20c6c1bd040a092c2668c2f18520d6c5ed41678abe0154134855d0296074c38c906b023e11c4165846d18ea059c2088425091e33645988c8b0526051407e865710aa2094429884b1066181c1f6416789e6074c0f9826909fa11b43138e65042608fc29a85171d8e31447c3415383aa129c05281f6829701540a5815302ce343c134852f214611ea0b3c05510ee01540a58153038a08ac38c906b049a059c0a58055038a0934115818c849b01540a9814b04d214bc851422b8c4e09a427987d50dce1abc100c1e30a2d07160e281530296)) (q (ReplayFast.packedGroup 6 0x1e8c2328455086236e2249c7011a59123e2288d2c891b0584671448b980636f437783711c5a36da240cd71180611940988f3719c50f4e0d288de85d30e1c17483d30b1e2f542bd84b30412195476c8e5e87a7185c17486530f5e1b9472f83d30ef511761d780e087070e0c43e43898712230a22dc5150699116645a89031a1a2322222c6070a9a0f1c3938ece848b14d4122905688772ce458a832d15b50e5e249839686a710f41a944378b3e0dea218cf6306c637bc2908db68533185c14c87b10ca910ae1728920880b0bd46da440384fe03821f6c2cd07d90fde12d8dae87db0b3c79443e78b0a2eba1e3c6311d9a0f1a1efcb0114ee0b9451743c78c222bd20e7c56700d5049e246812681ef18140e780f709850ee62a9811e87432bcc580859d15f10e3e02e807307823aaa1c4c1290c46067c54c4383833e067454e42b786220ada1aac61b08a20d543ed4367859a3faa0b3c89318f62ea20a7c14f02cd0d765ab81ed13f50d6e30790808523128c14843578c162f42080c3ff0202177a019c39f1c6a00ca1aac18f13990d2e1dc83950f4d0d0e3638fe6867f12ac7b942b79cd60adc5de433390362e62197c6910622177a194c6c70bb24074735401980321e1a183ce5114090bf604e8fa285ef027c7b642f18daa1ecc73542ef833e06745374159903e05641b7841485d732a45cb836d194d0b8e5ed8d6306de357a170cca9172e0dbc65542df9a062ec41b68d00849b09346cf42739b720f1c6df40fb81f6319a11ac2730c5a09a420e90a3021a3a1411a42db84e601340f0823508c109ce134828703c2078c11a855483d317e40f4415982b2354c0ac8c83198509c66ef8d651cd508d62ff84f70c5a104c11a8030837318b40dc422d845a2512135cc1d06aa07da0a7c6970ae2053c69741138392044a111c4fb0e322332107c947132a26c44bd89311312019e17284b500ce052439f41df804629e20eac4ab095e25ca0bfc609066205fa0e5cd77058906f622582bc837309c477041a190360e3a0bfc7590bda17bc5f4850c82e3369c6d4836f06d505960878fea82bb3a2c162401fa16a14bc00f40af815e02c42e4406782921d3202ac62f00aa05fc0ae81bd00cd0576317805502fe06e43048e6d02ba059430986310f1a1e5c37286ff02e2161c171876682e329942d588c682cb05fc31780551cda05740dc80130ac218245068819138227f42c3825302921294325875d0ef20c1c1809003210214243768233034205c41df85eb03be0b7a0aec1b90c5e01544e9861305c1019e3178055037218c43c686e50eaa0574009826b09f6019c104817f0446072c69484af02c905fe0ea801304d613ec0dc8505041e05fc41c87d30ad1083e0ea8ecd0f2e1bfc3c681b9041e09cc16d8ecb0f590756009826b09f6057421281d485c7122c76542e1955e2a542c386be85b718bc02a81b905ca0b6a139c6091392273c4d9858717b1083e0dc820e84d706e4282862f0aad06e617085cb002605741718c7b041207440dc826b0412004c27d85190c5e015413981bd0c621e34372891d1c0e24ca139c0130ac23b343c587950f2e38343a786ff04e6344c0bf82e70f322c7c1138303079605cc2d280c70ee61fb43f7869a84d718bc02a89491d9a1e343ca86e50e9e09cc72f891e837331ec66384fb0b5a3d941ff8e7b042a006c015826b0e2a06e2171c5050c5e156a170c01302ba0e1c282862f198e156a16dce6d137a27044dc85870c1e1afa151c4fb02fd09ce4888907121e090625a885c8447191432488968203163c08041cb883e0e1c0e5849d064e00ac1208506841f15a42c3891883ab135c7ef858f1a7105fe766878d0dca0bdc6f58e5e82d30694359415d8a0a13b40ae808703ba088c009862f023e07540b489ed20621d2c2528bc9162e2c9c5f7827282d3021c0ee8ecd0ad21e343aa850f050a0c9c0bf8ff702d10756317811f140e3b343c686e503a9057604381dd0b1612c42844087810e083c070815d05b5083e0ae80e10afe083c043c2e302ba038404382a305b7083c2348b1885470574070857f041f18bc08f8569133d021e107815d01c20a8c043866908d21f94317811f01c20b6c4cf42a3854618bc08f820f02ba03844c6899f034a0b6e35a892a854718bc08f815d01c2021c23882a311fa267c4c0863511210a8e1348e1509f6082a127c67b142d083e070893f02bb18bc08f815d12de093c10780870cd205742b4893712461ad40ce82a2849f18bc08f815d01c225d42c3858305b5083e1078b050c5e047c1708569049d0b86317811f01c225d476687970dfe083c0ae8917124623144a7420f82ba0b8410782e381c22ea2170c15d05c2083e317811f02fe2c4451b8643041e11c446e417f82fe15a2170c56102ba18bc08f80e112ea161c16dc9171d9a1e5c37f878b1c1a038431789230ff21fdc17286b50a3a3b6c3bb81a1032e092c1e5869b0ee6169416cc5190ab50b5e0ce86b482bb12c42c5815d065e316c46040878c5e021a15fc2091a610576303815d0bce179483142a990a23fda151c4b1111505fe257817e852717fc44f42918c7e173a147c33f0c65099611986f084af032471940a980ee02a204dc6150135093e4cb896f04ae25f2126cbf706da36820a5c4ad065a052a0d5c1ab12dd08fe24d842a846b048c2a24231817e) (ReplayFast.packedGroup 6 0x36ea048cc0301a200cc6de407981a236f40668c031ae200ce22681111b71000603c8c99012236e400080f70142027404f8099180603c46b884e107f600cc68b80f51b6e02b428a8dbb0046134423e870881eb35c40688dbd077612cc07b80b716fe0c2c07a87a302523c6a07ac0350d021a1c381872506720fd419f83f2815b0c5c27080510a2a2f7c25f802306a60d4405684511b160a3a019c0990142000404f80911b7201e40788d7107f632640688dbd07260e641cf80331b7503c660180d1022236f203cc091000203dc05b80cf019a300c24d80f11b6e012c03c8d1700d600dc67184430cc901e60688dbd000202446dc80cd093603c46db83bb01ee02dc33f86870e4a03d41fa83f9072601e2088c451062634b203cc7070d9e012c0668d71019e36bc07b80b70222370403c8dbb024e1bca03cc2270e0e01741ba90211f6e01e428c819b14ea077c093c5151a2d044607b80a1096208646dd40f58e0e000404880cd093603c46db8d71019e36bc60180d11b7a36e41dd805d01ee172c2e68dc101ea36d47a3851914b63bf421e8fff1b7503d617f882110b503c66018db901ee02dc01d806b0cfe03446de87070f5102462268001814200040058db900cb114c224831e802f0c74388400b813a027c05080d11b7a36fc26a8d7107d63264069800b1b76005c1c9839f006736dc18b87d11a2d005e04e809f014203446de84d51ae20fac64c8c0301a60ef407b80b70f021a343478ea70e4a345c1fa85cb0f520d8c6db8519002d002e0688dbd09aa35c404e809f01420fac64c8c0301ee2e8c3468ea7043100066df80011b72002c64c80331ae2001c1188dba800f300c00380d11b7a0ef407b80b700ca0fcc390868b0f0101960698daf180601b402e80d11b7a0ef407b80b70142027404c8393073e01948598db71b5a0c5c4d082210716158404886d31d621b5c3418693103a1e8c68b81791a5a04a40288d5701e2049a048c317037e1f446c740338066300a032c393073e07e418b8db6806705cc0688dbd077a03dc05b80a100661c8c3a183f307260e641cf8dbb1b6e122c4d04033832a03dc0688dbd013a026475386830f4604a423281310902338c074862d08961ea46008db70612013c221854702c9001e02e80d11b7a0ef407b80b71b8202446d780d31ae2001c6dd830f07320fcc03287230e4204443898436800f37040488daf01a635c402e80f701a236f400380330f4a1c8c38f81110e82168c07a4033812236bc0698d7102e603446de83bd01ee02dc05085990b3600cc6db81110e461d0c1f984bd072611f44d0411181ee3a9c81b4007980635c40b9806d01a236f41de80f7016e001c755867f0e3e3a9c3d183f302620e4c6718431009e110c7fe409180da01740688dbd077a03dc05b82270baa1c7c3a88011027205f46da84931aad002e0008db900ba36fc07b80d11b7a033c0668daf1ae2002c6dd80730122370411385cd04ad02466dd830f019a35c40678daf180601740688dbd1b7e0ef407b80b70b1e02446db909507260fcc0328721044a1c4c6da8edf1f92355a048c03b06960e54391872100ca0814382871304420ce411e87ba801703346b88173019e36bc02e80d11b7a0ef407b80b701220fcc1fc85d50726172c6e0821d1b5a08843de800b1d4e044210ec1f906e614c440d400b819e36bc02e80b70142002c18586931b6e3ac402584b0822303dc0688dbd077a0d7a048c0cd1ae201740688dbd077a03dc391871f1d4e08742e98006800336fc00081111b76024464c821d819e36bc11382211b8236b410e8d16812336fc00081111b7603446de83bd01221a3434786830e4a12ec6d780d304ca300a048cdbf0002300c0888dbb05e636bc069809085e70c7411382211b8236b40fc83930f0102460888dbb012203446de83bd01ee02dc132867f0d0e1d0439283f3072612d2132c0f705e504460688dbd077a03dc13287230e421a0c38981111b5e033c0698c9918060bce26b87a2822303446de8225044e36d46e082f3022211f4243889d1aad099607b80d11b7a02dc1f98399072a32646db80cf1b5e089c209400181a236f46df83bd01ee099464c80cf019a300c6d780010baa12ec6e08dbb011e0d2c6db4001980635c40688dbd01ee02dc00084d788aa119225dc0f701a236f405b83f3072612ea000c0570e461c7c3418007000201aa25dce3101ee03446de80b707f217542e58dc10a6642cc37585c684cb03446de8dbf077a03dc05b806d08aa34b402c817d04c912d6718848b88fa12ea209c08f1b810bce0478db68463300c01a80d11b7a03dc11842658ea233a438f847d07e60e4c1cc8e311b7503de25a80d1014203dc299848a81ef12d4050809909ae13bc6db8e2d062a28fc28c852d0a6e11542248d2d01ee36bc06780d3193235c40b08ce3009e20c207bc0591b7e37040688dbd016e027404f80990b9a03dc64c804b019a104c6b882f31b6a3ee4415826481ef03446de8dc10b9a089c1248dbf00b20efc05b80a100da207413287471b6a16942b088352122413407b8d1689df03442668dbc89af113425a44cd86e2300a25ac0d10ddd12c618b81f907160d446d685610a2a06fc6c744ad811e36e2068c0d51ae2034464c816119c6129604e815b1fce355a251c15b1aad127602788268937114423244319806)))) (q (q (q (ReplayFast.packedGroup 6 0xec6de86ef0776031401f8db70886020c1c983f30e461a0c0194083807e36dc062802b09a600b40008fb31e0a326418b87a31b761a1c1cc8e88807700ac27284df1ae200ec6db804f1af6110c64c80b11e0a39646478029047e0554251403b805613946b884df180603041398db9005a0db401d806b0cfe1c1c7b1403f8056134c016803e80ff115437740799b82089c6d740579af63262023c0011d3500fe83f86870e4a1e9c000839300fd00ce3d18e9b193100ae0168001005636dc60180331ae204fc01f8dbd20fe19fc38386a10f5236e422a8d2d0dfa02546ab403f807e00cc6b8813f005636dc0008c03008e36e402b867f0e0e3d8c0db827280af00b402b4047879e10342ee806504fa345a01fc02b1b6e133484980471b7900ce019802b1b6e00fc04184cd212601e46de85511f0a11cc3264083805a22e42398033805636dc01f802d08f638ec09b8d71180634b4060803b0106172c054806b015a19fc34386a10e4a1f1437e8033051203f402a8a770fbe2b92054c083007e38ec6b8847b026e34b460180c1005636dc0168001099a424c6de83cf089a175c2ee8f5100ca36fc6e08daf0796089c79a8d57021202a2056c03b018200b4000806b0cfe1a0434387070d421c0c3928789001e0ce41c980331b7a3d446b68db904e63d8a019c0330f4a36fa041c02b1b6e00fc23d8c03007638ec6b880c1026e34b40ea80fd005a01e4035867f0d021a8438187c50f12003c072855f0a0a42f419d8393086a101c3988dbd0f2a382c0a14079805636dc00084cd212638ac6de402b805636e46018083015a04fc09b8d711a5a0c4c6de82f700f102b63f08083810600fc60180ad1b7a02dc0588e3b1ae102c61d580b1193102de0278473021d02c6027815b0cca355c1a18d16815b00ac6dc802d06de02b46b88033062636fc69684d5026e2342056c02d005636e43e78e4b009e00fc01680010fae355c37e81351a5902467d98c98810703a469680eb1aae00fc72c8019005636e40418e3b1ae2300c1898dbd0756056c64c40838c3e1444691402b809e00fc7808315069e0e4c0418d57004a00ac07680e91a5a024404ec4f310d5024618a802d200a0da46ec8f430ffa36ec05983b71b7e1bf424386a30e260df410b9090804b00940278f01062a0d3c000845d1d3642bc2a7854d04ee0fda012c04f062a3c040138025198a3d64592854f03a6004c4084083807e013c78080eb00ee129c18a845f1a5500fe01f8dbd01220e4c041409188da00fc6de84431b6e1334217802d11a2300c01d907f0cfe1a04350870318aa0cdc19e8db9001e1414011844d11b211546df84b9022a34b2041c4431b6e000403fc39f0106326201fc02d000200fc221807f1ea2101c2048d6d1b7e3f4c849846d0b7220b203fc03f00020f34204403f872610bc221810b036600fa02bc7a31d8a326201fcdb7180635c401f9093008f0f3c13d8064807f030401d802d00d619fc34086a10e06315419b8db9001e11543c48d2c805b011c6b88129005a3c746de402d808e35c40948001035e011c6b881831a5a00b4601812d1d8a338a016c02d1b6e015c6968091014602c4601812d19c6013c221803f062a1a247278369089213cc291403f805a36dc02b8c031a5a04b46718443008e35c404881811aae038c0c28db5030e36fc01f80a300fe05ac0588c99017e01b41f08b7f1b721bbc04e8dbb062e1a24288900d209a15843b88dad0ae637047dc8b750466193c57a8ebb15ba2b3c28f851b051a11fc242876a813b0e642ca4091808e35c40948001035d015e0238d7102520004792403f800204a40168db71806011c6b88d170a2a2054671812d1e4a34b2016c4cd005a04a40238f8b1ae100b66018c99007e1c146018c99005a00fe1cf868d0f0100b66d78c03073e00fc0368ea71a2e0244671804d005a02746dc845500ae34b405680f31b82040c190827d1a5502b60be80a1889a36fa04ecce302523154217810e805b338c02b802d01d203ac6968d5702ea03cc6e081030f5236e2048c12d1a5a1ea422a8db880ff0efc1de8dc1094236fa023cc03032a119422a804680f3000414282591a2d011e0988ce30252065423280790946326402380e9021e110c234909305dd01e60ca813119c611940c480e902a1001e22186ae800302740008007012201fc64c8c03019e36bc03c8dbf000e35c40688dbd01ee02dc05680a11b5902b602b817309aa0ef403882210f86095c36182a08143000404f80cc812304a4134848080ff01fc6718007094a35c203fc007001705846b84007800e1a3404e809f01420fac64c8c03006a02440688dbd016e3e645d1807f1b6e36ec1c989a0800f02b4671809d013e02841f58c99180601e46df80f71d4e1a0c3d1812d1a5a11546dc800b0432001a056c00104fa034c68b409180f20004301849905fa0002003c0071b7501e60688dbd00f236dc0488c0320fe19fc38387a9089a36e2048c45102523c6c232407981a236f403c83bf077612b46e04079800203446de8079089a11446dc8d2d015a300c3e78e4b012103360eb8214815b04a40008c03025a338c076849c81231bf44378d5680f336d404c80a1013e02446b883fb1b5e089403c8c991806015c036800101ee02dc22684511b7234b40bd82ed0d3604b43878d1719c608640e680ed0986) (ReplayFast.packedGroup 6 0xfc27a803b00563acc067851706920202015c03b10be00ec1a084f507fe3d64015403f80762efc1ff84f51cf63d64169803f098e0362025c86505c2056c171403f807613d401f851707fe2efc73d83a90afa06b42279042807f00ec1ff84f51eb2145469a8385005700ac01f404781c2256a021c4c109cd00fe27381ad0fd100ee01d854d09ea044c7ac846103c2102c0ec85150456002617a84711e52000401e829f00121db424480690bae003a01ec29d184900ee237840b01c200f417a8a0f0ec611c401d403d89ea145c1348e152146086c748814e80770b440e3403785ca1ddc00986b507e2065425980e10a9a2efc01b89690b3a259a01bc585033a15ac44a4035926226c4172894680670ec45da802d819e1ce2015c26d075e1802012c4fb0735005e0f680008023047c5b7400f9f6230c2005c2e71845001647f80ff16910006601800d004a35c40028dbb00e6005c671802d0002002c6db802b1b7e0f0c00783711b7a11541e784e51a5a103406e817d00f2177434a80c31b5d003e0158dbf001636dc00b8ce3180600340128d71005a00040088e4b0d0a41fc6c98dbd01860f3c2728f6b1b5d002e00b8ce3180600340028dbb005a00040478dc1001636f422684551b7e34b406e817d1892087c11382591b5d002e006800b08aa34b2005c001001a427c64c83cf000a36ec0478dc1078a300c0128d71001636fc27180328017300c05c801719c6002c007400d9b7200146dd801719c600b40068dbd18061bbc01b80c5006900360128d7109ca00946b8800d0306000409d81b0805700946b88187000213840da400d9a5a36e40028dbb002e338c0168c03006e003401e8218801b00ac00b8ce3180600dc0068d2d01ba00146dd8db9061e0f0402e80251ae201cc01686ef09ca02f46e080331b7e05f42858f530d461aac0dd87130e1e0dec1b285612122167c34a80c3188236ba019c0251ae200b4000803f1c720eac03c8c9901723cd401d402b802e338c6018d2d000a36ec6dc83c1005a36dc8498042801b005c6718d2d01ba00146dd8db9078200946b8802d00020e4c0158dbd006636dc849800d007e36fa021c0431ec600f6386870f1c961a1c045883e806734b40158dbd072636e4019803d193100fe2718d6c807b300c05c801719c603740028dbb078200946b88073005a000427284071ada36fc0be80790d2900ce01e802b872600146dd80251ae20e641ca8c990e2e36da012c02b193200946db804b00020202012c03f006636f426a80051b7600b4012403f80ae011c6dc9093007d011e03580051b7600cc1e1817300e611540088d2d1c9601640238096807f01ac00b8ce300ae36dc021803302e600146dd802d008e0e3c341803e80d7023400b8ce300ae36dc02180051b7600b40358d2d180611546dc9093006901ae00b8ce31eb6300c72586850d4a1b04046821f002e338c02b8db7008600cc0b9802d000201ac84983cf00f2103426981a9049601b203cc5dd0bae01e2036cf7f1b5d015e00b8ce302c2015a01ecd7b1b7900ce6df844d007a1bbc01e8dbf089a424c6df83d109be0004204801719c60eac019403d807a36fa023c0c1180500fe0358c02804b0094601403d889a36e40028dbb002e338c2288219008e34b2002c03f1ae200140158c98800b00f41d38004808f39347ad403f807e326400283cd074e150a002cdbd000a36dc01680470cfe41fc6014047800a36dc38386a10f5236e422680111b7d00fe03e806d002e338c0168001180602e40af8d57007e0f5418e844d08aa15b46df8d2d043e03740be86950796040c6e0403f980600146db801719c600b46dc9093039e19fc38386a11ec6024c139883f091d003628586ab0e1e3d8a002c005001a326201ec001010900ee3eb8d56806b106c0354011802e338c01684551e1634b2002c0010009003600b8ce3005a003401d844d08aa36fc696817d107e392c34287a3180500360068dbd079a0e9401a85431ae10036601801719c600ac6b8800d001f057c6ab400d862e36e401f80bf005a005c671803d00d61a1c39283bb0cfe1c1c1af800f008e34b40c484511b7e112c02e806d00f6000409d8dfd00fe0f6405a800d043e00446da407f9b720eec016801719c600f405f806b0cfe01740368dc100fe36d4119801080ff00b400b8ce3007a02fc03586870e4a1a0c7c882bd1b5e14442ea87cd004612e446c4047805a1f3c72583bb00f6005c671800106261bf4846850b1ae2355c6da8dbf027a0e5c1ee8239072637047878dae807f0f84377403b889a36fc01d83d5200a000401f8e3108fa011c6de80db08121534234834c808f005c671802d00020ef422a8d2d038a0fbc0058090807f0f541d283a91b7a326405f83bd001601fc696400b80da005c671802d000203740be8695043e15b4005403b889a005c6718d5700760ea40af8c98807740347184035802e338c0b083e3193100ce0b08c988057005c2464025a0fe3bbc1a540178066011c00b8db7009e110c18a80251e023c14076809d215d005e0158c03008e326401a803b1b7a139426f8d711b7e005c6dd83c3061a0e740ad8d57007e1c6c34780ba807f03ac6dd837908fa055200bc02b007636f401983cf005a11bc238811f002e09a40048404807700cc601803f077a0282019c0010056300c269802d1b72)) (q (ReplayFast.packedGroup 6 0x186c2ac80230106020417d806509120c1c046c0170f0500b649e801504b6023408f802d059a09a42a78079050e021668b811f0c3609c4742843f057501e608f82cd0a9e09a430d81e10a2609c40e5402d8366047c04782f106aa023400a863b1a2e077403c8085005a34cc0978d78811f047c2a7808d823e223c0118069002a023412d802c811b0054042408b802a1562042c253132500fe12d8015823e18ec00a4017802e221c0d2888e802f06743e04015823e186c2a980150aa211ac0424015802a0f8408f803f0912005c08f85530aa214f4226880d08aa0da4224846f08d611cc6d98bbd0c9a226c0ea81b30b5e33645aa88a9110a238445d88e3052a228200bc01507c2047c2a98551007e186c00b8b290a7a1134224846f08e636cc5de8f13022e0ca42d78d1703ba06cc21781d508461f94368817e802f10bc08f85530aa2186c00b808581020ca404282f11a2d021608f85530cb1020613482af106e0d9a00bc11f002a0f84244803e802b047c2398015023e175c5de85dd0aa6154430d808105e2005c68b80830cb10206134844708a2151200bc11f002a175c5de8e6b03263adc2a8844d0bba00fc17884510102005c2d48c4b20a201a45f38c15179630a4240800f02de089c06383c91c8a20147564017823e175c5de8e6b03263adc26f8551089a17742a9803f0106021400b833111760f4c3c14017802e23e2042c5db0002080c6134081823e00542eb8bbd09be12cc2a9803f0102229c452808303aa228426484d906623384451408388d6047a040c11f0bae2ef4228855105e239ac0c98eb709be11342a9803f0102312c198846b13e201a40074081939627fc0d38782802b047c01f8015010211342444081802a047c01f8867010209a403284888103047c2a88bbd0bb20bc46eb8001040630b200ac11f0aa6186c00a844304f60aba03fc1b317cd01f63048f3280f322942a9854f11ea23c430c81ed117e094c10386cb0db63eac49440738bf60b6a036c31906a501ae279815280b3180c08e40578c2e1eaa021cb3f169d00fe2a9802280771b9415f40398bc2308a01bc203000100b631d8c1480570b343108269055e20dc143402796de0b94556400d88de047a004c2531de500162a9811f001200140068ee30a9a00b401d802b00863e7402b851308c2196a004c005001a3b8c2a6802d007600ac0218f9d0bba2e4c3dc80570a261184004400d884a0016016802b000a00343da83b916ba00e46e589ab006e058a006c3b90c7e00b400280e10a2a00341ac84690a9a00ec015820d007e1114013847100ee3314001403f8c921e72013c02b000a01ac07040058aa6009c234802d1a1615344d1802b188a01b4002803f16b62be45a4832d0c1617042a9802b005a30aa01fc585007e2ce438589f2807f1614685803f08760cb41bb885913c900fe2c2803f06ba27ec04d8059031500fe2c2859d09e20ddc1f3873b007e1da40af83a2800b01b42a980270a9a11a4016802b000900fe1bb843920560f9a002cd0b00e62be45a48aab065a11c447f800500d200fa039c9a300e6062c5498a8b07ce11c43b288c90e5a1fca039cd0b13463114134807316722b341bb82910c5a11c40d088e700d22de2039c5850b3a185430583571d6a1d8417284cf07cd01b62a98469005a2c5455f8b0f150211c446d80ff00d206743588cac80b316740e18255163d009e2a9802d004e047c5974027804e11a401685531a160ee45a6832d156211c4481826301fe00fe0ce8524804f154c08f8b00801b003401d8027007e1774273403f807e15342ef83fd00b209e4032403f801a00ec2eb84e6804f11c4006803b09ce00ec2a980270c5a0b446c08c2900da34ec097854d005a00ac5eb85dd1be2375401f820301c2196c0004027801a11a40368c350a9a00b401d84670bfe10a401383e300e62d3c20a407390e60804087406d80da09ec036800d007635dc28984e70bba0a046148da1040a3752036c4570a9a0034016803b005627141068157082900fe15a88fe806701d4001883c804f003401d84e6801b00b4013854d08de003403689a311a600ac016846f185611a426284b3136225ec30a860b0ca1009e01584c51c32153401f8482801b00340528027005611bc262854d03ee00cc070827904fe42d472480f8806721d4440859d10f50036016803300f201f4006854d065e08dc11a826a801b00cc016806d0aa601f403c854d134600ac1c6803b0b96134c226858f001a14846f98d811be217f40c58073019215d465483991656211c2cf81970ce501f6019855300f211a4263811f0a9a00b403e847105a209a4316845115360b2203ec23704d501e62ee803280db0384015806b8026144c23040338b1e120a016c3b900762efc2a683ff005601ac0168081006600741eb8043072101ae01d83ff177e00ac0218380807300e42b4894880bb01744d1403b8aa611c401d40599f0a38bc02c405d87422c0453b8d97145d0166190851680af2e643dc84f70a2d00ee7c5803a807f029405385c8807700ec27285de8077153408f802b058e02bc0d7402b80760ffc01f85df0056015c19583b1070e14542a683451eb205b42a9858f20ce065407089a300b2251c4c489311e2e25ea02cc9030c2a116202bc02b007613d428b8f2310bd00fe015803b09ea0ffc73d8e628057) (ReplayFast.packedGroup 6 0xb0c16087190036387c1228049009a3e9c490801f0046177c3d08808803f356c6e682d51ba1006e001801a803b000c2a9802304b611bc239888903660bbc6bc401b860a3faa00bc00312a610640ee80170a12256a00bc003029a19dc2e1862b0ab5001e4a8895d126a1f244904003802e0a0400b827f000617e4315802e8007001c00f802907c6006c272801d0056082c0218002805f005c16680070a2e156a015c01f002e0b341658029010e001c00e8269001a33cc2eb840101be0ccc01585ff0a960a9c020402b800e007c00b82cd00520f8c02980870036139426f801d04d2125c4308549006614e2014c01b003e005c16680071001007e00b82cd0596006c003801d04d2003467980050ab618ac200801f076a0eb401485df1c023e2c33682c908a2139a014ca5b084a2eaa00fc08b010e007c12485df0a6a07fc2dd401f9132158c7c586c70aea05647d2812a8037005c16682cb000e11ec20e87c6802f005c142801b000e0074244801705be3d2c1758f1d02c21e0a00dc007003a122400b801f00360b7c7a582eb02be058401489d50f0500a66af8d5d06da2f6a00fc007003a122400b84e5003605147d3803e80370a1400b40198ab600142ae4017800e007424480170032006c046801f07fe157a00fc01b0032005c00382691fd6021c44c881100d2309c32f810d020e10fc042401b802e001c00e846f0119006600b8007003a12247f581210a2e13cc27b81e90f4220ec3c1899b0032154c23784068033038404a8cf2802f001c7f5813708e6005c67985170a9a07a200bc007003a09a424482131d3e3fac09b8669049a00342ad855f0bba1e6c5e285db216a07cc29780930766081404383e9184d001e00c8007002e001c00d805103ca196423b806d04de156a00dc019000e145400bc1371cc9001e00b80070032006c2798088803713cc315826918ea006c28a8286803711043574017800e18ac00c801d04d2003401480171fd6013c07482af0882181400f8044802f007400c8007059a157c134862b005614ac27d801700f61bcc3dc80310bbe3e9c00d4017800e0b342af82690c563bc400b834d0b660ffc23d4017803a00640038029055a0b342af802f0bba026c2348016805f09a400e8019000e00a4015852b09f613fc27485ff059a157c193800d0bbe048c2348a6118823864022834702ce021c4ce8b1b0cd500ae13480070c56007400c82ad1de20b342af86050a96175c015843d0b6500ae166855f003a006415680070c56152c2d685b704d23bc470a839080530144315826900fe17dc5ff81e480373e2c0ac40078036156400d855d0a2a1444310800706cd006e00c801b0052154c0028ef48037006c014c55b08d600aa00dc01904d214542a98511000a0a1c158804b0c090066134802900360b3401780190ab615740708511000a22648518be0806313fc18d8325055d0066315801d04d200340188e011bfe3864363825b20e6035c2a685d908021c6429786051de210f400c834d05560544149904c806300bc00d82cd0052003401882a71b1a3ba40358899128e067413a406b801a363477490b501c2021c2af8059002f005c13a4059977e0f747644031805e09a4315801b059a00a400690730e3214d429782230c0a00c42ef87b90082021c1ff804b887a11ea020c899006a26a40348c3d186e15946094031805e09a4315852f0c0a1044006822314c207cc00d82cd0052157c0708899102230cc1bf819112f500be13f801b805209a4006801b0c562f1416181f3216a00c4030802f00fd00c67788287009e0c94373803109e60062017c37f04b9006e1348fef005209a400d855b0aba2114002884f050d006e0f482690c420b146ef8e8b00360a1c22186e6805318b421682cb04d20b14121800d216a00746c681f1168e348417c81450216013c15781051de201ac1d780310c0a0164020802908f2154c206804a8053038400e800d0aba0014231820e803b02a4190801d04d200a401785548153003405481f104d20192054c62d04d2115422482c901520da40598116815309a422a8d2b0a8241ca053c22f09e60792052d06d1345028600682f4813b094c49d400f801e40147f0409b81aa3d3a016cb830059025e043865e812b00140414091896e16840a040718956066425c84da80df024443f800d0fde1b943f8806f00e20b7440940938c56348c191803081231fc4407809108de1ffa048c00d102601bc0388fc30d6e3ae416e87ee811f1884239846b012209a46d98d41010206f40478119058a43940b2409188e61884235802b08de17fc0f484551f4e02447f58305011b06cc046409183660a147a480491011023e1348081037a0572045c17106d60dc44174085808a156a041c8d711a902066bb8fee80ff145441b40798abe156c2d68756802b24045178cb715b500360068014807f3d2c404402d970238a200ac11f08e60052011ccc112b1005603c8f2900fe01e408f80810a9e008c01680150c36221432181b3007e0e0c3f285870c1212ac34e403f810600045f38203007e35e203fc11f0102153c011802d00d2067c03f4083856e047a040c08b00f2047c1788015010209e40c64081802a096c03c811f05e2345c08f861b0a261814254844721761f6a03cc015023e0b3404080790a9e096c0428fea8103047c1668269002a))) (q (q (ReplayFast.packedGroup 6 0x7c01180310066006412d802f007e03840f081e301f200340058515003600b42ed84e505ea1e0c17f801c805b004c00f80f901c2078c0f080230036145401f802c8067004c00c8031007e03840f081e301f2007c317800b080e1d8c28a855d0912006e2998856803300bc01f801f00260034282800b0b9615340028763189e000400d80310031006e31e801a806300bc00980e103c2078c00f80f9001a22c401986310f1a1e2c3ca872b0e6e38343a78043000a011401889730082090400b4043802603e4317801f008e0382017c01301c203e400f800d0c5e00bc49c86310f1a1cac39b8043008a011e0f188b103c2029c2ae4045802603e400f80e103c622c40f0862f0a9a00144228063002e32b407e900701560dd47dd847b028e046c2148ed501f5010e006802f0016004c49c803f003e01142a680050e7a1d8c4a489070002010c53f4045801608b40a5893680873b343ca874f0f161b6c3c9875f0f1a1cac19684330be217d44a0893d03da335c6108360808303841458fec807f100c0094033814e313a00cc013001a002c01981ab0a9a001400c87950e9e25244b783e5132d00ce006800b0062052c4b74031801a25f2009c055002500be307861313a5004e009891280470c44011402d8912002a015c58f0b2e0292014c3310015005e00b898908e611ac001800b005200344c5802b111a24ec005846b00d2000c016880713de06741988670805b0674005846b00d200344c582e706061bec356813301fe25c2015c9f7151e23a459982e7033a03fc0348bc3060500a649d800d1316000c01482e71dc900a6006898b002e00a44c48987102e153c4c14029802e154c4c440178006015400b801313ed005e01485cb002d00a64c38003121e0274006898b0c1e18c43cb86ff1a2624ea00bc003130e0014487800d131624ec173884912fd004e2768017051201540098613001a2a9c0148aa118f60824318878d0dca397c50b4029802e0a2402a800d049e2a9a00bc28900aa005c006899e802f00a417382890026184c318877707e21e2c3cb86db0dfe0c0411383cb05ce158484b8173018e005476585a4802b1dcc3a38015002e016c14b40298c5e0b62011c1d120d900766f2800b08b6378c1b68c248017002c237801c8017000c49a800d12ba008c484861705ce00ac017895904a63b2c5e3800b0df22b8c2c786e520da082472f8928804724240168889034e0b9c01583030dee383401886f90046256464e8b1f0b1e255c7d7803300520e1c55b403385ce0c0c37c801d18b601f42074023803a316c2a9846b0ade008a016c90905ce00c4015801d08ee0b3c0ea855112b2094c12d802c806300ac00e802f0a9e0aca017c551003900ae4aa801d092a24d40018909001a25740f6861500062424173819d082e099c4904029895623ca00fc00300250076014893512b60034001801d12b200142a683c70f2e1bfc00f401d803a3b3421586668053000c114402383aa1d9a00dc6310f2a1d3c00985610046244448a8071012207ac00d402385ce07b40b4898e803f24244ae88e512a1006e25581a5211e0f9426e8b210b1a032c3f380148033000c68a401780de207200ac06f0d35001e4d782531291000e00380031269001e00382cd002e157c0018953002a0b2c444800d00322bec57c8a2b0f920b9457186b507e206542598469177e2b242488aba8033000c4908007059a000c4ad8003000e0b2c444801f0032371c00d8249002e254c2c18c5b1d9a0d6c3c6802308d20bba011c00312a6001c166855f03aa04040a6401f80060076006895c8037000c00382cb11120cd400cc007059a000c37d878f1d9a256a00bc019002a001c1668003001a15344ac801701c229dc58083df15f2094c2c0859302ed005e00c84f30006005a00cc0150006001c1658889059a00342ad801905de01740708003000e0b342ad8513002f1fd42304015800e09fc0018007059a0054023855e802b0054134862d0a5a100200ac00705960b342ad801903b611ea003c017000e000c13487f5002a006c02681c9014e3a2a00dc007002a090c15c80030fea005c316801b04d200340f88b471a423a84806801d08da11c408480651fe603bc0f9855b01c229dc5808adb159a2b940338a2e803b22240328467099617fc357847b19e6145c6258bbf012d005600187f5002e18b4003801b04d23fbc0d18125024622240a887190046007412d8dff1ef6017c06b85d91c2a15e40fe8879010e005200ec0070e32000c00e8a111cd2007c1028d951b3a0b546aa4023809a187470f401d8006006c006895b12ba0b5c49040178006003400b90b50346007200bc269050e01cc12e8016803b003403b80750132028c85a88231c3206bc63e401784d2001c38c8287039218b400d80610c3a156c2e28e7300f214bc00b8e1516e5001e00d800304d2003431681d303720b0444490b5003a0a1c30e87491c0236342af80791dd2005c4ad8059000d0076134862d058200341428e011a2d006e3108269001a006c70082c100be020200dc00d005236340f88003003a1fd44a9862104d20a2449a895d1242006c0ee85c500463b6c37c86fb0eaa1b346a8820703ce0b140c78f791fb2087c1238dcd1bb608440e086d30d8a07bc3cf851906d23752011c003004600742a8808e80530074310800304d2) (ReplayFast.packedGroup 5 0x1be400680170082007431c847100e5005e01a8a32800b01140078007000a00fa00ac003008d001631e80050042182c3b386f9003a2314020400f801a00c2003c007001a019402c8051000a00c400e804109ea00fc03a804300ae00b46d98014800f016c00e8027001a00ac00385830066011401880410052005c663806f09d600c430a8003006a003c00a401786ea127c00b405b803a009c01580070b0600cc0228501084e0dd400b800700520524394400f84ce191c0f6867505321b742598791001d00ae01380030055010e022801d00ce0102015c00d00aa001400e803f008200c400a80750c2e099c2a68063082d009e01580428037009c00d402b8b960034018805b007e16040198003002a305c01582090cfa0072017c00d08d6000c02a82f508da00ba031c1ed00dd017e2cb806e80170db4005404f86de002a026c3710015005e1c38016805b109400b4021805a008423a800d0006015417a802f801601cc7948069184900b6257804480430084016802e804301c4027804d03aa0d140318033083e3fd401086490a9a01ac12f806f06ea2fb4172805e805b01c40ea804d009e00841a280630066164c010800300ee017c3db802c80e3001c010804d03aa013c035800300be00b415282e904c201c4019875302160aa2010c00d09560082016c4ab005900be255802e80ef010403ac1a5007d001e003899c8057001c0154073800e2262013c007004d01c600380828023001c0084035800e00d2037c007134501b60038a6680d7001c4754065800e1faa030c00711dd017e0038bf480bb001c11d405b800e09da02cc007174d01560038a0e80a7001c6c84051800e30aa027c007181501360038b1a8097001c50e4049800e2ab2023c00713a10116003897a8087001c4d64041800e265201fc007128d00ce00389a88063001c4d8402f800e2d92016c0071401008e0038ab08043001c5b3401f800e2d3200ec0071261006e0038a628033001c5204015800e246a009c0071695003e1ed8016800f000c00980e103c2007c07c862f001600643b18515000e153400281d9002a175c2ee8fdd00360b440d980010bb61e0c1c48203001d006e07382f7042900560f181e10042002c1418488800f007c317855d000e241c00689490546247a003c00b0026007c00c862f0aba001c07c80e103c607843b1801b04b6038431782530045001e07c80e103c607843b1801b0a32096c317800d0ac2346c318878b0f2e383436d86ff003a008c003824b04a224641738799163e425c1e585a502e60052011c5150bb6158c16880e708ea101a00ec00d155e273c1518a1a80330064317855d0026)) (q (ReplayFast.packedGroup 4 0xfb40018009014200346128007005e002c6f180110002379c027800f1bc900060028007001200bc00680a10016378c00880010aa23e4c009854f005e1962009c00d1ba207fc6ce4011800a07d42a7908480170024050800d184a001c005804d1bca379c7bf853b006e3742004c0a1001a309400381fb000200446f1804d0011004600680a100223794017800703f6003a008c00703f60004050800d184a013c004c0091bcd003e54281c680133dfc01e400781420014059809f001a0024612800f000208dc003865b0aa214ec2068de5009e379a007c00d03ce00f40e3825b000a003461280b30aa615442ee85c51bce0da40278de4801b000c00688ca801311bc0024007984a36741028dd0800b00bc00380050042002400980490c1601b400680110c7a006c7144009802a0084003800f1272003400f82530032005c0048edb0b1e178c21086f900763f72007c021000e0074305800d0046012c0018055001e011a00ec00d000e01740124015801a00cc0138023003a182c00385930042012c8378014804f001c00e80330c7e00963058021006a3c2200ec0050066007c030801792720084003801900a6094c01c8008801f185c007805f0535003e30b86430f0a0a6c75c858f0b26397c0128032800b00fc0038021001e18f400284210ece) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27858 : (runProg 6 (evenMask 217) (s27858,get4 s27858 0) p27858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h52 h64 h68 h84 h90 h94 h100 h107 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s27858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4230 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z973 20),Z5492,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2071,(R Z6807 u68 68),Z2071,Z2071⟩,⟨(R u121 Z2962 121),Z7809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4732,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5606 u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2302,Z6925,Z2302,Z2302⟩,Z3352⟩,⟨⟨(R u14 Z458 14),Z4901,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5707 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z7129 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩,⟨⟨(R u71 Z733 71),(R (R Z5286 u22 22) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1898,(R Z6493 u28 28),Z1898,Z1898⟩,⟨(R u62 Z2774 62),(R Z7446 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4423 u96 96) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1132 7),(R (R Z5522 u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6836 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z322 71),Z4803,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R Z5638 u96 96),Z1368,Z1368⟩,⟨(R u62 Z2354 62),(R Z6982 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3422⟩,⟨⟨Z531,(R (R (R (R Z5223 u22 22) u86 86) u93 93) u100 100),Z531,Z531⟩,⟨(R u65 Z1701 65),Z5740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7195,Z2632,Z2632⟩,Z3690⟩,⟨⟨(R u14 Z772 14),(R (R Z5304 u22 22) u86 86),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1945,(R Z6728 u68 68),Z1945,Z1945⟩,⟨Z2842,(R Z7524 u28 28),Z2842,Z2842⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4516,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R Z5549 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z6858 u68 68),Z2171,Z2171⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z339 7),(R Z4832 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1389,(R Z5664 u100 100),Z1389,Z1389⟩,⟨(R u107 Z2428 107),Z7061,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3471⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5242 u22 22) u86 86) u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1744,Z5777,Z1744,Z1744⟩,⟨Z2655,Z7265,Z2655,Z2655⟩,Z3750⟩,⟨⟨(R u1 Z823 1),(R Z5430 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),(R Z6748 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2866,(R Z7596 u28 28),Z2866,Z2866⟩,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5583 u93 93),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u107 Z2233 107),(R Z6891 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z396 1),Z4862,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1553,(R Z5688 u100 100),Z1553,Z1553⟩,⟨(R u108 Z2487 108),Z7096,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3579⟩,⟨⟨(R u14 Z663 14),(R (R Z5260 u22 22) u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1788,Z5836,Z1788,Z1788⟩,⟨Z2719,(R Z7356 u28 28),Z2719,Z2719⟩,Z3801⟩,⟨⟨(R u90 Z899 90),(R Z5450 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2030,(R Z6779 u68 68),Z2030,Z2030⟩,⟨(R u57 Z2933 57),Z7713,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4240 u22 22) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5503,Z1023,Z1023⟩,⟨(R Z2078 u100 100),(R Z6811 u68 68),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4772 u22 22) u86 86) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,(R Z5613 u96 96),Z1341,Z1341⟩,⟨Z2316,(R Z6936 u28 28),Z2316,Z2316⟩,Z3372⟩,⟨⟨(R u90 Z480 90),(R (R (R Z5210 u22 22) u86 86) u100 100),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1659,Z5712,Z1659,Z1659⟩,⟨(R Z2582 u52 52),(R Z7136 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3644⟩,⟨⟨(R u71 Z742 71),(R (R Z5290 u22 22) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1919,(R Z6714 u68 68),Z1919,Z1919⟩,⟨(R u62 Z2786 62),Z7461,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4464 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6841 u28 28) u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z327 71),Z4812,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1373,(R Z5646 u96 96),Z1373,Z1373⟩,⟨(R u62 Z2362 62),(R Z6994 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3428⟩,⟨⟨Z546,(R (R (R Z5228 u22 22) u86 86) u93 93),Z546,Z546⟩,⟨Z1715,Z5747,Z1715,Z1715⟩,⟨(R Z2637 u52 52),Z7210,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3707⟩,⟨⟨Z783,(R (R Z5308 u22 22) u86 86),Z783,Z783⟩,⟨Z1957,(R Z6733 u68 68),Z1957,Z1957⟩,⟨Z2850,Z7541,Z2850,Z2850⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5564 u93 93),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6866 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z343 7),(R Z4836 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1393,(R Z5668 u100 100),Z1393,Z1393⟩,⟨(R u107 Z2439 107),(R Z7072 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3505⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5246 u22 22) u86 86) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1757,Z5784,Z1757,Z1757⟩,⟨Z2659,Z7294,Z2659,Z2659⟩,Z3757⟩,⟨⟨(R u65 Z840 65),(R Z5435 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z6753 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2877,Z7613,Z2877,Z2877⟩,Z3963⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4668,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5587 u96 96) u100 100),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6895,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3319⟩,⟨⟨(R u65 Z415 65),Z4877,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1566,(R Z5693 u100 100),Z1566,Z1566⟩,⟨Z2507,Z7101,Z2507,Z2507⟩,Z3594⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5264 u22 22) u86 86),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1814 u100 100),Z5857,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2741,Z7400,Z2741,Z2741⟩,Z3808⟩,⟨⟨(R u20 Z919 20),Z5454,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2044,(R Z6784 u68 68),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z7741 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4195 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4248 u22 22) u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R (R Z6819 u28 28) u68 68),Z2083,Z2083⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4778 u22 22) u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z5628 u96 96),Z1358,Z1358⟩,⟨Z2332,Z6941,Z2332,Z2332⟩,Z3382⟩,⟨⟨Z499,(R (R Z5215 u22 22) u86 86),Z499,Z499⟩,⟨(R u1 Z1674 1),Z5716,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2589 116),Z7152,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3656⟩,⟨⟨(R u71 Z749 71),(R (R Z5294 u22 22) u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1923,(R Z6718 u68 68),Z1923,Z1923⟩,⟨Z2826,Z7494,Z2826,Z2826⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4475 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1148 7),(R (R Z5531 u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R (R Z6847 u28 28) u68 68),Z2145,Z2145⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4822 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1377,(R Z5652 u96 96),Z1377,Z1377⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7045,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3439⟩,⟨⟨Z557,(R (R (R Z5233 u22 22) u86 86) u93 93),Z557,Z557⟩,⟨Z1726,Z5761,Z1726,Z1726⟩,⟨(R u116 Z2644 116),Z7222,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3713⟩,⟨⟨(R Z806 u78 78),(R (R Z5312 u22 22) u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6738 u28 28) u68 68),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2854,Z7581,Z2854,Z2854⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1199 20),(R Z5571 u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6875 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z4842 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5680 u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2451,Z7077,Z2451,Z2451⟩,Z3519⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5251 u22 22) u86 86) u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1761 u100 100),Z5821,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2697 116),Z7300,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3763⟩,⟨⟨(R u65 Z849 65),(R Z5441 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2012 71),(R Z6759 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7688 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4700,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5592 u96 96) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6904,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3327⟩,⟨⟨(R u65 Z424 65),Z4884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R Z5697 u100 100),Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z7107,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u7 Z713 7),(R (R Z5269 u22 22) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,(R Z5957 u68 68),Z1831,Z1831⟩,⟨Z2758,(R Z7413 u28 28),Z2758,Z2758⟩,Z3822⟩,⟨⟨Z956,Z5468,Z956,Z956⟩,⟨Z2049,(R Z6788 u68 68),Z2049,Z2049⟩,⟨(R u57 Z2945 57),(R Z7748 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4203 u22 22) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4365,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5516 u93 93) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2100 57),(R Z6831 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4782 u22 22) u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5633 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6961 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3388⟩,⟨⟨(R Z519 u43 43),(R (R Z5219 u22 22) u86 86),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1694 65),Z5732,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7158,Z2613,Z2613⟩,Z3668⟩,⟨⟨(R u14 Z762 14),(R (R Z5299 u22 22) u86 86),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1928,(R Z6723 u68 68),Z1928,Z1928⟩,⟨Z2832,Z7515,Z2832,Z2832⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4494 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),(R Z5544 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,(R Z6851 u68 68),Z2161,Z2161⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u7 Z335 7),(R (R Z4826 u96 96) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,(R Z5657 u100 100),Z1384,Z1384⟩,⟨Z2411,Z7055,Z2411,Z2411⟩,Z3452⟩,⟨⟨Z578,(R (R (R Z5237 u22 22) u86 86) u96 96),Z578,Z578⟩,⟨Z1735,Z5766,Z1735,Z1735⟩,⟨(R u116 Z2648 116),(R Z7249 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3737⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5423 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u7 Z1981 7),(R Z6742 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2859,(R Z7590 u28 28),Z2859,Z2859⟩,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4624,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5579 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2226 107),Z6887,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3255⟩,⟨⟨(R Z386 u68 68),(R Z4848 u100 100),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1469 u30 30),(R Z5684 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7088,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3525⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5255 u22 22) u86 86) u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7325,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3780⟩,⟨⟨(R u65 Z856 65),(R Z5446 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R Z6766 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2911 116),(R Z7694 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4712,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5597 u96 96) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u108 Z2287 108),Z6919,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),Z4889,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5703 u100 100),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u121 Z2542 121),Z7121,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨(R u7 Z720 7),(R (R Z5274 u22 22) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z6005 u68 68),Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7434 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3829⟩,⟨⟨(R Z967 u84 84),Z5485,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2055,(R Z6798 u68 68),Z2055,Z2055⟩,⟨(R u121 Z2955 121),(R Z7760 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4211 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4232 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z976 20),Z5497,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2072,(R (R Z6808 u28 28) u68 68),Z2072,Z2072⟩,⟨(R u121 Z2963 121),Z7822,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4769 u22 22) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1328 90),(R Z5609 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2306,Z6927,Z2306,Z2306⟩,Z3353⟩,⟨⟨(R Z464 u26 26),Z4903,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5709,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7130 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩,⟨⟨(R u71 Z736 71),(R (R Z5287 u22 22) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1902,(R Z6495 u28 28),Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z7448 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4424 u96 96) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R (R Z5524 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6838 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z324 71),Z4805,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R Z5639 u96 96),Z1369,Z1369⟩,⟨(R u62 Z2356 62),Z6983,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3424⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1703 65),Z5741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,Z7202,Z2633,Z2633⟩,Z3691⟩,⟨⟨(R u14 Z773 14),(R (R Z5305 u22 22) u86 86),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1949,(R Z6730 u68 68),Z1949,Z1949⟩,⟨Z2843,(R Z7526 u28 28),Z2843,Z2843⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),(R Z5550 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2177 108),(R Z6860 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z340 7),(R Z4833 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1390,(R Z5665 u100 100),Z1390,Z1390⟩,⟨Z2430,Z7063,Z2430,Z2430⟩,Z3472⟩,⟨⟨(R u108 Z591 108),(R (R (R Z5243 u22 22) u86 86) u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1746,Z5780,Z1746,Z1746⟩,⟨Z2656,Z7267,Z2656,Z2656⟩,Z3753⟩,⟨⟨(R u1 Z825 1),(R (R Z5431 u96 96) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1992 7),(R Z6749 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,Z7605,Z2868,Z2868⟩,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5584 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2234 107),Z6892,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4863,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1554,(R Z5689 u100 100),Z1554,Z1554⟩,⟨Z2489,(R Z7097 u28 28),Z2489,Z2489⟩,Z3589⟩,⟨⟨(R u14 Z665 14),(R (R Z5261 u22 22) u86 86),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1790 u43 43),Z5845,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2723,(R Z7357 u28 28),Z2723,Z2723⟩,Z3803⟩,⟨⟨(R u90 Z910 90),(R Z5451 u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2035,(R Z6780 u68 68),Z2035,Z2035⟩,⟨(R u57 Z2937 57),(R Z7733 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4242 u22 22) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1038,Z5506,Z1038,Z1038⟩,⟨(R Z2079 u100 100),(R Z6812 u68 68),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z304 7),(R (R Z4773 u22 22) u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1352,(R Z5615 u96 96),Z1352,Z1352⟩,⟨Z2318,Z6937,Z2318,Z2318⟩,Z3373⟩,⟨⟨(R u90 Z482 90),(R (R Z5211 u22 22) u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u1 Z1663 1),Z5713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u52 52),Z7145,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3645⟩,⟨⟨(R u71 Z745 71),(R (R Z5291 u22 22) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1920,(R Z6715 u68 68),Z1920,Z1920⟩,⟨(R u62 Z2789 62),Z7463,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4467 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z5528 u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z4813 u93 93) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1374,(R Z5648 u96 96),Z1374,Z1374⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6996 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3430⟩,⟨⟨Z547,(R (R (R Z5229 u22 22) u86 86) u93 93),Z547,Z547⟩,⟨Z1718,Z5748,Z1718,Z1718⟩,⟨(R u116 Z2640 116),Z7216,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3708⟩,⟨⟨Z791,(R (R Z5309 u22 22) u86 86),Z791,Z791⟩,⟨Z1963,(R Z6734 u68 68),Z1963,Z1963⟩,⟨Z2851,Z7547,Z2851,Z2851⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1187 20),(R Z5565 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6868 u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z4837 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1423 90),(R Z5669 u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u107 Z2440 107),Z7073,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3508⟩,⟨⟨Z615,(R (R (R Z5247 u22 22) u86 86) u100 100),Z615,Z615⟩,⟨Z1758,Z5786,Z1758,Z1758⟩,⟨Z2665,(R Z7297 u28 28),Z2665,Z2665⟩,Z3758⟩,⟨⟨(R u65 Z843 65),(R Z5437 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R (R Z6754 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z7622,Z2878,Z2878⟩,(R (R Z3982 u22 22) u86 86)⟩⟩,⟨⟨⟨Z163,Z4670,Z163,Z163⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5588 u96 96) u100 100),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6896,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3321⟩,⟨⟨(R u65 Z418 65),Z4879,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1574,(R Z5694 u100 100),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z7102,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨Z705,(R (R Z5265 u22 22) u86 86),Z705,Z705⟩,⟨Z1819,Z5863,Z1819,Z1819⟩,⟨Z2743,(R Z7401 u28 28),Z2743,Z2743⟩,Z3817⟩,⟨⟨(R u20 Z924 20),Z5457,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2046,(R Z6785 u68 68),Z2046,Z2046⟩,⟨(R u57 Z2941 57),(R Z7743 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4196 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4251 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,(R (R Z5511 u93 93) u96 96),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R Z6820 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4779 u22 22) u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,(R Z5630 u96 96),Z1359,Z1359⟩,⟨Z2336,Z6946,Z2336,Z2336⟩,Z3384⟩,⟨⟨Z514,(R (R Z5216 u22 22) u86 86),Z514,Z514⟩,⟨(R u1 Z1675 1),Z5728,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2590 116),Z7153,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3663⟩,⟨⟨(R u71 Z751 71),(R (R Z5295 u22 22) u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,(R Z6719 u68 68),Z1924,Z1924⟩,⟨Z2827,Z7496,Z2827,Z2827⟩,Z3862⟩⟩,⟨⟨⟨Z35,(R Z4476 u100 100),Z35,Z35⟩,⟨(R u7 Z1149 7),(R Z5539 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u44 44),(R Z6848 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4823 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1378,(R Z5653 u100 100),Z1378,Z1378⟩,⟨Z2401,Z7046,Z2401,Z2401⟩,Z3443⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z5234 u22 22) u86 86) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1729,Z5762,Z1729,Z1729⟩,⟨(R u116 Z2645 116),(R Z7238 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3715⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5418 u93 93) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6739 u68 68),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2855,Z7583,Z2855,Z2855⟩,Z3884⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4580,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z1200 20),(R Z5573 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6884,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4843 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1458,(R Z5681 u100 100),Z1458,Z1458⟩,⟨Z2454,Z7082,Z2454,Z2454⟩,Z3521⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5252 u22 22) u86 86) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1762 u100 100),Z5826,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2703 116),Z7302,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3775⟩,⟨⟨(R u65 Z851 65),(R Z5442 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2013 71),(R Z6761 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7689 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4702,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5593 u96 96) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6906,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3328⟩,⟨⟨(R u65 Z427 65),Z4885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5700 u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u121 Z2535 121),(R Z7108 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3611⟩,⟨⟨(R u7 Z714 7),(R (R Z5270 u22 22) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5959 u68 68),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2761,Z7415,Z2761,Z2761⟩,Z3823⟩,⟨⟨Z958,Z5471,Z958,Z958⟩,⟨Z2052,(R Z6790 u68 68),Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z7749 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4206 u22 22) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4410 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5518 u93 93) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2105 u43 43),(R Z6832 u68 68),(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z319 71),(R Z4799 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R Z5634 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6963,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R u107 Z523 107),(R (R Z5220 u22 22) u86 86),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u65 Z1695 65),Z5736,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,Z7189,Z2625,Z2625⟩,Z3670⟩,⟨⟨Z768,(R (R Z5300 u22 22) u86 86),Z768,Z768⟩,⟨Z1930,(R Z6724 u68 68),Z1930,Z1930⟩,⟨Z2834,Z7517,Z2834,Z2834⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4500 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),(R Z5546 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u44 44),(R Z6853 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u7 Z336 7),(R Z4828 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1385,(R Z5659 u100 100),Z1385,Z1385⟩,⟨(R Z2423 u43 43),(R Z7058 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3454⟩,⟨⟨(R u108 Z579 108),(R (R (R Z5239 u22 22) u86 86) u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1736,Z5767,Z1736,Z1736⟩,⟨(R u116 Z2649 116),(R Z7250 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3738⟩,⟨⟨Z811,(R Z5426 u93 93),Z811,Z811⟩,⟨(R u7 Z1984 7),(R Z6743 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2860,(R Z7591 u28 28),Z2860,Z2860⟩,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4630,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5580 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2228 107),Z6888,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3256⟩,⟨⟨Z387,Z4857,Z387,Z387⟩,⟨(R Z1470 u30 30),(R Z5685 u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7090,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3572⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5256 u22 22) u86 86) u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1768,Z5833,Z1768,Z1768⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7343 u28 28),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3782⟩,⟨⟨Z859,(R Z5447 u100 100),Z859,Z859⟩,⟨(R u71 Z2021 71),(R (R Z6769 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2914,(R Z7696 u28 28),Z2914,Z2914⟩,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4716,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5598 u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6922 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3339⟩,⟨⟨Z436,Z4892,Z436,Z436⟩,⟨(R Z1604 u96 96),(R Z5704 u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2544 121),Z7122,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3616⟩,⟨⟨(R u7 Z722 7),(R (R Z5275 u22 22) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z6029,Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),Z7436,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3830⟩,⟨⟨(R Z968 u84 84),Z5486,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2058,(R Z6799 u68 68),Z2058,Z2058⟩,⟨(R u121 Z2956 121),(R Z7762 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4212 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4235 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),Z5500,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2076,(R Z6809 u68 68),Z2076,Z2076⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (R Z4770 u22 22) u86 86) u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5610 u96 96),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2308,Z6932,Z2308,Z2308⟩,Z3355⟩,⟨⟨(R u90 Z469 90),(R (R (R Z5208 u22 22) u86 86) u93 93),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5710,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2560,(R Z7131 u28 28),Z2560,Z2560⟩,Z3635⟩,⟨⟨(R u71 Z739 71),(R (R Z5288 u22 22) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1903,Z6513,Z1903,Z1903⟩,⟨(R u62 Z2780 62),(R Z7450 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4432 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6839 u28 28) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z325 71),Z4806,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1370,(R Z5641 u96 96),Z1370,Z1370⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6984,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3425⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1704 65),Z5744,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2634 u52 52),Z7204,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3696⟩,⟨⟨(R u14 Z774 14),(R (R Z5306 u22 22) u86 86),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1951,(R Z6731 u68 68),Z1951,Z1951⟩,⟨Z2848,(R Z7528 u28 28),Z2848,Z2848⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1174 71),(R Z5559 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6862 u68 68),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z341 7),(R Z4834 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,(R Z5666 u100 100),Z1391,Z1391⟩,⟨(R u107 Z2433 107),Z7068,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3501⟩,⟨⟨(R Z593 u68 68),(R (R (R Z5244 u22 22) u86 86) u96 96),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1755,Z5781,Z1755,Z1755⟩,⟨Z2657,Z7273,Z2657,Z2657⟩,Z3754⟩,⟨⟨(R u1 Z827 1),(R Z5432 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1993 7),(R Z6750 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,Z7607,Z2874,Z2874⟩,Z3947⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4662,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1235,(R Z5585 u93 93),Z1235,Z1235⟩,⟨(R u107 Z2235 107),Z6893,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u1 Z402 1),Z4864,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1557,(R Z5691 u100 100),Z1557,Z1557⟩,⟨(R u108 Z2498 108),Z7099,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3591⟩,⟨⟨(R u14 Z667 14),(R (R Z5262 u22 22) u86 86),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1791 u43 43),Z5850,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z7359 u28 28),Z2735,Z2735⟩,Z3805⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5452 u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2041,(R Z6782 u68 68),Z2041,Z2041⟩,⟨(R u57 Z2938 57),(R Z7734 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4244 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,Z5507,Z1041,Z1041⟩,⟨(R Z2081 u100 100),(R Z6813 u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3018⟩,⟨⟨(R u7 Z305 7),(R (R Z4776 u22 22) u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1353,(R Z5616 u96 96),Z1353,Z1353⟩,⟨Z2319,Z6938,Z2319,Z2319⟩,Z3375⟩,⟨⟨(R u90 Z486 90),(R (R Z5212 u22 22) u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1666 1),Z5714,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2585,Z7147,Z2585,Z2585⟩,Z3647⟩,⟨⟨(R u71 Z746 71),(R (R Z5292 u22 22) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1921,(R Z6716 u68 68),Z1921,Z1921⟩,⟨(R Z2795 u22 22),Z7465,(R Z2795 u22 22),(R Z2795 u22 22)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4470 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4814 u93 93) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,(R Z5650 u96 96),Z1375,Z1375⟩,⟨(R u62 Z2365 62),(R Z6998 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3434⟩,⟨⟨Z548,(R (R (R Z5231 u22 22) u86 86) u93 93),Z548,Z548⟩,⟨Z1723,Z5750,Z1723,Z1723⟩,⟨(R u116 Z2642 116),(R Z7217 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3710⟩,⟨⟨Z802,(R (R Z5310 u22 22) u86 86),Z802,Z802⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6735 u68 68),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2852,(R Z7568 u28 28),Z2852,Z2852⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1189 20),(R Z5567 u93 93),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6869 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3211⟩,⟨⟨(R u71 Z362 71),(R Z4839 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1424 90),(R Z5670 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2444 107),Z7074,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3510⟩,⟨⟨Z618,(R (R (R Z5248 u22 22) u86 86) u100 100),Z618,Z618⟩,⟨(R Z1759 u100 100),Z5788,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2693 116),Z7298,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3759⟩,⟨⟨(R u65 Z845 65),(R Z5438 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),(R Z6756 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,(R Z7633 u28 28),Z2888,Z2888⟩,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4688,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5590 u96 96) u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6898,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3323⟩,⟨⟨(R u65 Z421 65),Z4881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1579,(R Z5695 u100 100),Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z7104,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩,⟨⟨(R u7 Z707 7),(R (R Z5266 u22 22) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,⟨Z2744,Z7406,Z2744,Z2744⟩,Z3818⟩,⟨⟨(R u20 Z926 20),Z5463,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2047,(R Z6786 u68 68),Z2047,Z2047⟩,⟨(R u57 Z2942 57),(R Z7745 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4197 u22 22) u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4322 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5513 u93 93) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2091 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4780 u22 22) u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1361,(R Z5631 u96 96),Z1361,Z1361⟩,⟨Z2339,Z6948,Z2339,Z2339⟩,Z3385⟩,⟨⟨(R Z515 u43 43),(R (R Z5217 u22 22) u86 86),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1689 65),Z5730,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2602 116),Z7155,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3665⟩,⟨⟨Z758,(R (R Z5296 u22 22) u86 86),Z758,Z758⟩,⟨Z1925,(R Z6720 u68 68),Z1925,Z1925⟩,⟨Z2828,(R Z7502 u28 28),Z2828,Z2828⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4486 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),(R Z5540 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u44 44),(R Z6849 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z333 71),(R Z4824 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1379,(R Z5655 u100 100),Z1379,Z1379⟩,⟨Z2404,Z7050,Z2404,Z2404⟩,Z3446⟩,⟨⟨Z573,(R (R (R (R Z5235 u22 22) u86 86) u96 96) u100 100),Z573,Z573⟩,⟨Z1731,Z5763,Z1731,Z1731⟩,⟨(R u116 Z2646 116),Z7240,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3733⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5419 u93 93) u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6740 u68 68),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2856,(R Z7588 u28 28),Z2856,Z2856⟩,Z3885⟩⟩,⟨⟨⟨Z88,Z4584,Z88,Z88⟩,⟨(R u20 Z1201 20),(R Z5575 u93 93),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6885,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4844 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,(R Z5682 u100 100),Z1461,Z1461⟩,⟨Z2463,Z7084,Z2463,Z2463⟩,Z3522⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5253 u22 22) u86 86) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1763,Z5829,Z1763,Z1763⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7310 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3776⟩,⟨⟨(R u65 Z853 65),(R Z5443 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2016 71),(R Z6763 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7690 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4704,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 Z1316 90),(R (R Z5594 u96 96) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2281 108),Z6909,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3333⟩,⟨⟨(R u65 Z428 65),Z4886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5701 u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u121 Z2538 121),(R Z7118 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3613⟩,⟨⟨(R u7 Z716 7),(R (R Z5271 u22 22) u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,(R (R Z5989 u28 28) u68 68),Z1871,Z1871⟩,⟨Z2764,Z7416,Z2764,Z2764⟩,Z3824⟩,⟨⟨(R Z964 u84 84),Z5472,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2053,(R Z6792 u68 68),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7751 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4208 u22 22) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4412 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u93 93),(R (R Z5519 u93 93) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6833 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z320 71),(R Z4800 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R Z5635 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6965,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3412⟩,⟨⟨Z525,(R (R Z5221 u22 22) u86 86),Z525,Z525⟩,⟨(R u65 Z1698 65),Z5737,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z7191,Z2629,Z2629⟩,Z3677⟩,⟨⟨(R u14 Z770 14),(R (R Z5301 u22 22) u86 86),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1931,(R Z6725 u68 68),Z1931,Z1931⟩,⟨Z2836,(R Z7522 u28 28),Z2836,Z2836⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4508 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z5547 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),(R Z6855 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z337 7),(R Z4830 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,(R Z5660 u100 100),Z1386,Z1386⟩,⟨Z2425,Z7059,Z2425,Z2425⟩,Z3456⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5240 u22 22) u86 86) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1738,Z5769,Z1738,Z1738⟩,⟨Z2651,(R Z7252 u28 28),Z2651,Z2651⟩,Z3739⟩,⟨⟨(R u1 Z814 1),(R Z5428 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),(R Z6745 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,(R Z7592 u28 28),Z2862,Z2862⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4638,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5581 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u107 Z2230 107),Z6889,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3257⟩,⟨⟨(R u1 Z389 1),Z4858,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),(R Z5686 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7092,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3574⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5257 u22 22) u86 86) u100 100),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1771,Z5834,Z1771,Z1771⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7354 u28 28),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3787⟩,⟨⟨Z864,(R Z5448 u100 100),Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z6771 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2923 116),Z7705,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4034⟩⟩,⟨⟨⟨Z247,Z4722,Z247,Z247⟩,⟨(R u90 Z1322 90),(R Z5600 u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,Z6923,Z2295,Z2295⟩,Z3341⟩,⟨⟨Z440,Z4896,Z440,Z440⟩,⟨(R Z1605 u93 93),(R Z5705 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2547 121),Z7123,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3617⟩,⟨⟨(R u7 Z723 7),(R (R Z5276 u22 22) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,Z6031,Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7444 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3833⟩,⟨⟨Z969,Z5487,Z969,Z969⟩,⟨Z2064,(R Z6801 u68 68),Z2064,Z2064⟩,⟨(R u121 Z2957 121),Z7769,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4214 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4238 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5502,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z2077 u100 100),(R Z6810 u68 68),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4771 u22 22) u86 86) u96 96),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5612 u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2310,Z6933,Z2310,Z2310⟩,Z3359⟩,⟨⟨(R u90 Z476 90),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5711,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u52 52),(R Z7132 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3642⟩,⟨⟨(R u71 Z740 71),(R (R Z5289 u22 22) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1905,(R Z6713 u68 68),Z1905,Z1905⟩,⟨(R u62 Z2783 62),(R Z7452 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4442 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6840 u28 28) u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z326 71),Z4807,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R Z5642 u96 96),Z1372,Z1372⟩,⟨(R u62 Z2360 62),(R Z6993 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3427⟩,⟨⟨Z540,(R (R (R Z5227 u22 22) u86 86) u93 93),Z540,Z540⟩,⟨Z1712,Z5746,Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z7205 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3706⟩,⟨⟨Z777,(R (R Z5307 u22 22) u86 86),Z777,Z777⟩,⟨Z1954,(R Z6732 u68 68),Z1954,Z1954⟩,⟨Z2849,Z7539,Z2849,Z2849⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4545,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R Z5560 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6863 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R u62 Z3188 62)⟩,⟨⟨(R u7 Z342 7),(R Z4835 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1392,(R Z5667 u100 100),Z1392,Z1392⟩,⟨(R u107 Z2434 107),Z7069,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3503⟩,⟨⟨Z599,(R (R (R Z5245 u22 22) u86 86) u96 96),Z599,Z599⟩,⟨Z1756,Z5783,Z1756,Z1756⟩,⟨Z2658,Z7293,Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u1 Z828 1),(R Z5433 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1995 7),(R Z6751 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,Z7609,Z2876,Z2876⟩,Z3955⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4666,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u57 Z1248 57),(R Z5586 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2241 107),Z6894,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u1 Z405 1),Z4866,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1560,(R Z5692 u100 100),Z1560,Z1560⟩,⟨(R (R Z2504 u110 110) u128 128),Z7100,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3593⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5263 u22 22) u86 86),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R u107 Z1805 107),Z5852,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2740,Z7398,Z2740,Z2740⟩,Z3806⟩,⟨⟨Z917,(R Z5453 u100 100),Z917,Z917⟩,⟨Z2042,(R (R Z6783 u28 28) u68 68),Z2042,Z2042⟩,⟨(R u57 Z2939 57),(R Z7736 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4193 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4247 u22 22) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1044 u22 22),Z5508,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2082 u100 100),(R Z6815 u68 68),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z306 7),(R (R Z4777 u22 22) u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,(R Z5626 u96 96),Z1355,Z1355⟩,⟨Z2320,Z6939,Z2320,Z2320⟩,Z3380⟩,⟨⟨(R Z488 u78 78),(R (R Z5214 u22 22) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u52 52),Z7149,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3651⟩,⟨⟨(R u71 Z748 71),(R (R Z5293 u22 22) u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1922,(R Z6717 u68 68),Z1922,Z1922⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4473 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R (R Z6845 u28 28) u68 68),Z2136,Z2136⟩,Z3071⟩,⟨⟨(R u71 Z330 71),(R Z4821 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5651 u96 96),Z1376,Z1376⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7043 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3437⟩,⟨⟨Z551,(R (R (R Z5232 u22 22) u86 86) u93 93),Z551,Z551⟩,⟨Z1724,Z5752,Z1724,Z1724⟩,⟨(R u116 Z2643 116),Z7219,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3712⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5311 u22 22) u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1973 u118 118),(R Z6737 u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2853,(R Z7578 u28 28),Z2853,Z2853⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1191,(R Z5570 u93 93),Z1191,Z1191⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6873 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3231⟩,⟨⟨(R u71 Z363 71),(R Z4841 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1436 90),(R Z5671 u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u107 Z2446 107),Z7075,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3517⟩,⟨⟨Z625,(R (R (R Z5250 u22 22) u86 86) u100 100),Z625,Z625⟩,⟨(R Z1760 u100 100),Z5820,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2694 116),Z7299,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3762⟩,⟨⟨(R u65 Z847 65),(R Z5440 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2010 71),(R Z6757 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7647 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4698,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5591 u96 96) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6900,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3326⟩,⟨⟨(R u65 Z422 65),Z4883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,(R Z5696 u100 100),Z1597,Z1597⟩,⟨(R u57 Z2515 57),Z7106,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3606⟩,⟨⟨(R u7 Z710 7),(R (R Z5267 u22 22) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z5872,Z1825,Z1825⟩,⟨Z2757,Z7412,Z2757,Z2757⟩,Z3821⟩,⟨⟨Z943,Z5465,Z943,Z943⟩,⟨Z2048,(R Z6787 u68 68),Z2048,Z2048⟩,⟨(R u57 Z2943 57),(R Z7747 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4199 u22 22) u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4342,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R (R Z5515 u93 93) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2093 57),(R Z6830 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4781 u22 22) u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1362 u28 28),(R Z5632 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6960,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3386⟩,⟨⟨(R Z518 u43 43),(R (R Z5218 u22 22) u86 86),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1692 65),Z5731,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7157,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3666⟩,⟨⟨(R u14 Z761 14),(R (R Z5297 u22 22) u86 86),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1926,(R (R Z6721 u28 28) u68 68),Z1926,Z1926⟩,⟨Z2830,(R Z7512 u28 28),Z2830,Z2830⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4490 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),(R Z5541 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u44 44),(R Z6850 u68 68),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨Z334,(R Z4825 u93 93),Z334,Z334⟩,⟨Z1381,(R Z5656 u100 100),Z1381,Z1381⟩,⟨Z2409,Z7054,Z2409,Z2409⟩,Z3451⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5236 u22 22) u86 86) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1734,Z5765,Z1734,Z1734⟩,⟨(R u116 Z2647 116),Z7243,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3735⟩,⟨⟨(R Z809 u96 96),(R Z5421 u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1977,(R Z6741 u68 68),Z1977,Z1977⟩,⟨Z2857,(R Z7589 u28 28),Z2857,Z2857⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4622,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1202,(R Z5578 u93 93),Z1202,Z1202⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6886,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3254⟩,⟨⟨(R u71 Z370 71),(R Z4847 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,(R Z5683 u100 100),Z1464,Z1464⟩,⟨Z2469,(R Z7085 u28 28),Z2469,Z2469⟩,Z3524⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5254 u22 22) u86 86) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1764 u100 100),Z5830,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7322 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3778⟩,⟨⟨(R u65 Z854 65),(R Z5444 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R Z6764 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2910 116),(R Z7692 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4710,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u90 Z1317 90),(R (R Z5596 u96 96) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2284 108),Z6918,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3335⟩,⟨⟨(R u65 Z430 65),Z4887,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5702 u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u121 Z2541 121),Z7120,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩,⟨⟨(R u7 Z719 7),(R (R Z5273 u22 22) u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,(R (R Z5991 u28 28) u68 68),Z1879,Z1879⟩,⟨(R (R Z2766 u118 118) u125 125),Z7418,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3825⟩,⟨⟨(R Z966 u84 84),Z5482,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2054,(R (R Z6796 u28 28) u68 68),Z2054,Z2054⟩,⟨(R u57 Z2948 57),(R Z7753 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4209 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4422 u96 96) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R Z5521 u93 93) u100 100),Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z6834 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z321 71),(R Z4801 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),(R Z5636 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2351 62),Z6970,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3413⟩,⟨⟨(R u107 Z529 107),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u65 Z1700 65),Z5739,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,(R Z7192 u28 28),Z2630,Z2630⟩,Z3689⟩,⟨⟨(R u14 Z771 14),(R (R Z5302 u22 22) u86 86),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1937,(R Z6726 u68 68),Z1937,Z1937⟩,⟨Z2838,(R Z7523 u28 28),Z2838,Z2838⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4514,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),(R Z5548 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),(R Z6857 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z338 7),(R Z4831 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1388,(R Z5661 u100 100),Z1388,Z1388⟩,⟨(R Z2426 u43 43),Z7060,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3458⟩,⟨⟨(R u108 Z585 108),(R (R (R Z5241 u22 22) u86 86) u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨Z2652,(R Z7256 u28 28),Z2652,Z2652⟩,Z3741⟩,⟨⟨(R u1 Z817 1),(R Z5429 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),(R Z6747 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2865,(R Z7594 u28 28),Z2865,Z2865⟩,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4650,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5582 u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u107 Z2232 107),Z6890,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4861,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R Z5687 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 Z2485 108),Z7095,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3575⟩,⟨⟨(R u14 Z657 14),(R (R Z5258 u22 22) u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1787 u43 43),Z5835,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7355 u28 28),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3789⟩,⟨⟨(R u20 Z868 20),(R Z5449 u100 100),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u71 Z2023 71),(R Z6772 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7707,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4038⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4726,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5603 u96 96),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2299,Z6924,Z2299,Z2299⟩,Z3351⟩,⟨⟨(R u14 Z453 14),Z4899,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1614,(R Z5706 u100 100),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z7127,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3619⟩,⟨⟨(R u7 Z725 7),(R (R Z5285 u22 22) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,(R Z6411 u28 28),Z1897,Z1897⟩,⟨(R Z2771 u125 125),(R Z7445 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3835⟩,⟨⟨(R u20 Z971 20),Z5488,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2070,(R Z6803 u68 68),Z2070,Z2070⟩,⟨(R u121 Z2961 121),Z7800,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4227 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27858 ok27858)
