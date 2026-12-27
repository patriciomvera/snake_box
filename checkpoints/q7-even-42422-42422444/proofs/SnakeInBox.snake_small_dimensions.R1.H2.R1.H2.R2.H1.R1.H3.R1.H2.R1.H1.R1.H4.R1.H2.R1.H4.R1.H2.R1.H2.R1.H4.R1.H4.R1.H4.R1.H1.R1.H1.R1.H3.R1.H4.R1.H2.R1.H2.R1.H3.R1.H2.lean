import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s24448 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 8043645207327418089526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530236715013) (lf 882786895388639240) (lf 55530236715013) (lf 55530236715013)) (lf 1876169)) (node (node (lf 11611021453) (lf 123151745449991) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 1116998268757901376) (lf 7449485359) (lf 7449485359)) (node (lf 129756332376260) (lf 7674512144379207122956) (lf 129756332376260) (lf 129756332376260)) (lf 974899)) (node (node (lf 5704687637) (lf 1080966172666970140) (lf 5704687637) (lf 5704687637)) (node (lf 169328347742228) (lf 8634058128869695373398) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577667287) (lf 7674701299961603538964) (lf 16577667287) (lf 16577667287)) (lf 17248952545)) (node (node (lf 10805829787) (lf 8043618180232095678508) (lf 10805829787) (lf 10805829787)) (node (lf 12685058221) (lf 1103478676466827296) (lf 12685058221) (lf 12685058221)) (node (lf 6510223393) (lf 936849888703545382) (lf 6510223393) (lf 6510223393)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 8265105215404137693238) (lf 1515685) (lf 1515685)) (node (lf 113812943986883) (lf 936831191234035720) (lf 113812943986883) (lf 113812943986883)) (lf 1071986469458690218)) (node (node (lf 1695883) (lf 1026943869403299936) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8855446067257749012544) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 972878683977744396) (lf 13893198023) (lf 13893198023)) (lf 2040053)) (node (node (lf 100615985488019) (lf 1080973869248479260) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578662) (lf 9150666047623862812768) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 7674566193072293806102) (lf 66526426882121) (lf 66526426882121)) (lf 3227913)) (node (node (lf 4362346513) (lf 8486466138791496826924) (lf 4362346513) (lf 4362346513)) (node (lf 12953575599) (lf 1103490771497566246) (lf 12953575599) (lf 12953575599)) (node (lf 6913024035) (lf 1071964475802632260) (lf 6913024035) (lf 6913024035)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 123154362794012) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 8855473083357955145782) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 891802890870751240) (lf 44535120437257) (lf 44535120437257)) (lf 62129856897103)) (node (node (lf 3288604689) (lf 1035922479140667420) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 8265123239698251857992) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 6125039689778361270292) (lf 15101206729) (lf 15101206729)) (lf 16577781975)) (node (node (lf 1261056276323024916) (lf 1117010363385823260) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 9076653869361651826838) (lf 134704670638088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 7674728322658879438870) (lf 123159866687688) (lf 123159866687688)) (lf 3277079)) (node (node (lf 3422904355) (lf 8264979113515059462196) (lf 3422904355) (lf 3422904355)) (node (lf 106115691323553) (lf 134704134553680) (lf 106115691323553) (lf 106115691323553)) (lf 195719848296484) (lf 3244363))) (node (node (node (lf 1368199) (lf 100061195714571) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 8412697184591615311930) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175328513094792527882) (lf 936857579513495560) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8855513644349823500462)) (node (node (lf 5570224147) (lf 837769590141796380) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 1080983764853276756) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 7453232284685629177876) (lf 14698569923) (lf 14698569923)) (lf 140753864851644)) (node (node (lf 18143888236565) (lf 1080990361923141660) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414162721943142426) (lf 1103489670777962516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 696349) (lf 7969885240535582031904) (lf 696349) (lf 696349)) (lf 3309863)) (node (node (lf 10773132750418740527108) (lf 9150548929844295155764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 666609712007053320) (lf 5033746499) (lf 5033746499)) (lf 16040911015) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3457393) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 8855301946572114755638) (lf 11745419427) (lf 11745419427)) (node (lf 15369576645) (lf 972858889278226440) (lf 15369576645) (lf 15369576645)) (lf 1117024664420122824)) (node (node (lf 385041) (lf 126452897726548) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 8486466149786613104704) (lf 4228243495) (lf 4228243495)) (node (lf 129756332327052) (lf 6051207673089068548108) (lf 129756332327052) (lf 129756332327052)) (lf 1666396739890462770)) (node (node (lf 10000416900) (lf 1008911876090232860) (lf 10000416900) (lf 10000416900)) (node (lf 103916265447589) (lf 9150593984532266614870) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 8781532965983954173972) (lf 14430134423) (lf 14430134423)) (lf 3187075)) (node (node (lf 10671579287) (lf 8633977040986658373676) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244527) (lf 1103512761327796256) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272225) (lf 855785095679164458) (lf 15101272225) (lf 15101272225)) (lf 3522869))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 9150548930943806783542) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486430125394151096454) (lf 738678302235164680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175177963)) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 35737416605713) (lf 9150611986836148224064) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 6124994653782087483412) (lf 16040714439) (lf 16040714439)) (lf 8121147495)) (node (node (lf 963870386419851398) (lf 123151745450012) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091751) (lf 134700240912392) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 7674584207470803320854) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 105563922088080) (lf 8486484153190006341676) (lf 105563922088080) (lf 105563922088080)) (node (lf 12819325087) (lf 134702523826218) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 972888582535184458) (lf 15369789635) (lf 15369789635)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 128652189450268) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 8633977048683239768122) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614661) (lf 101166210138120) (lf 114912455614661) (lf 114912455614661)) (lf 13503521126143666798638)) (node (node (lf 11879456909) (lf 837768490630152220) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 8855491107652069310536) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206673) (lf 7305631310497920057364) (lf 15101206673) (lf 15101206673)) (lf 206716307161176)) (node (node (lf 1269787) (lf 1053962166686400540) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1103473177566429196) (lf 12953526455) (lf 12953526455)) (node (lf 136354476007624) (lf 7969930271034297679894) (lf 136354476007624) (lf 136354476007624)) (lf 3195163)) (node (node (lf 11476983971) (lf 9150449850652492824628) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 1103500668712976446) (lf 106115288670369) (lf 106115288670369)) (lf 9003074083391570215076) (lf 3211601))) (node (node (node (lf 106507) (lf 1080966174479351866) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 900825484228100160) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772278987) (lf 5534689831825006821388) (lf 15772278987) (lf 15772278987)) (lf 202317723713584)) (node (node (lf 14161191059) (lf 981884780365135900) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1053965465221333076) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 828755799856988180) (lf 5704818709) (lf 5704818709)) (lf 2105535)) (node (node (lf 1946378261) (lf 8043591158634331406380) (lf 1946378261) (lf 1946378261)) (node (lf 105015911211163) (lf 1103512760522489876) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843415) (lf 7969786163542802956324) (lf 1843415) (lf 1843415)) (lf 3244331)) (node (node (lf 12148056227) (lf 8486511179185817124916) (lf 12148056227) (lf 12148056227)) (node (lf 13624713411) (lf 765688905285599240) (lf 13624713411) (lf 13624713411)) (lf 131407143526567) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 963870381587464246) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 738672804676943880) (lf 1630279) (lf 1630279)) (lf 1630363545429098538)) (node (node (lf 81605370723245044590002182) (lf 131950724382804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8265123235300205346880) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 7674521151578461880332) (lf 7449747535) (lf 7449747535)) (lf 2007219)) (node (node (lf 12080816260) (lf 1080969471201902620) (lf 12080816260) (lf 12080816260)) (node (lf 9002857885867424759956) (lf 8412724223781565628506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 7969930269934786052116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3318163)) (node (node (lf 1302679) (lf 1026915279752036396) (lf 1302679) (lf 1302679)) (node (lf 34638576148511) (lf 1103489671851704356) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214162190496) (lf 7969876242132420296752) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 98965106622492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 8634058111277509328950) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646665) (lf 882793492458504200) (lf 1646665) (lf 1646665)) (lf 16175177957)) (node (node (lf 1187857) (lf 810742494416699420) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 1008916274136907848) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396644407632502259728) (lf 7453160227091591118868) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986798647)) (node (node (lf 5972877333) (lf 131948912214044) (lf 5972877333) (lf 5972877333)) (node (lf 105015642841239) (lf 134701583253512) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 7969741119849947774998) (lf 8120901717) (lf 8120901717)) (lf 3162383)) (node (node (lf 1008911880453079184) (lf 9150593961442522431532) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 1103490772168654896) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 7969885260326791331908) (lf 15772442819) (lf 15772442819)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1026922976333430842) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 107764488110088) (lf 14027399367) (lf 14027399367)) (lf 16175194343)) (node (node (lf 14027202705) (lf 963869282075574300) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 1035945568885194836) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8781370836397368541204) (lf 1728595) (lf 1728595)) (lf 16711884985)) (node (node (lf 85232590831888008332066826) (lf 1035951066443415580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184565) (lf 1103496267310956556) (lf 136902151184565) (lf 136902151184565)) (node (lf 14698569883) (lf 6494001596149522546714) (lf 14698569883) (lf 14698569883)) (lf 3178789)) (node (node (lf 1351717) (lf 981883680853753908) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 1103500669115629636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 65427854647335) (lf 3473749))) (node (node (node (lf 1155211) (lf 981890277923356679) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 8855337980866691924032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634058124478159274122) (lf 6124985642184786214924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17248952559)) (node (node (lf 12013756563) (lf 1053942375476805660) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1053967664244621396) (lf 12550824099) (lf 12550824099)) (node (lf 47834326425623) (lf 7231916391796985692180) (lf 47834326425623) (lf 47834326425623)) (lf 140753999085758)) (node (node (lf 1946329101) (lf 7896026213243641315372) (lf 1946329101) (lf 1946329101)) (node (lf 855787295844155546) (lf 1103490770423824406) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794255) (lf 8781541981979301953572) (lf 1794255) (lf 1794255)) (lf 3457325)) (node (node (lf 12148056197) (lf 9150666023434607001652) (lf 12148056197) (lf 12148056197)) (node (lf 14161600707) (lf 693635708220506120) (lf 14161600707) (lf 14161600707)) (lf 9076870067985174806694) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 12416589991) (lf 1035927976699134006) (lf 12416589991) (lf 12416589991)) (node (lf 98530627489893313900199942) (lf 101165136265224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411962027)) (node (node (lf 1433745) (lf 1117010364392734806) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 9150566950839874437184) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 7969732107153134878732) (lf 14027448523) (lf 14027448523)) (lf 1859795)) (node (node (lf 5838725143) (lf 981894675969933340) (lf 5838725143) (lf 5838725143)) (node (lf 1499191) (lf 8486529214475047567450) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 6493974572352735019030) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 4362346527) (lf 1116987273641623596) (lf 4362346527) (lf 4362346527)) (node (lf 106115691405495) (lf 1103512761596231716) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806339) (lf 972881985465417790) (lf 6778806339) (lf 6778806339)) (lf 3244351))) (node (node (node (lf 2483101701) (lf 9328820252) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 9150593966940080570422) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852103) (lf 972865486348091400) (lf 48933703852103) (lf 48933703852103)) (lf 15906676909)) (node (node (lf 5435957261) (lf 963864884028997660) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 1117002666804412488) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716473473078722576) (lf 6125012668180596998164) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16712130743)) (node (node (lf 2214764553) (lf 1026938369496236060) (lf 2214764553) (lf 2214764553)) (node (lf 7010591510958326464662) (lf 134703328296968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 7969786155846221561878) (lf 8120901705) (lf 8120901705)) (lf 3293455)) (node (node (lf 2885984291) (lf 8264961099116549947444) (lf 2885984291) (lf 2885984291)) (node (lf 175926222913568) (lf 134702926594110) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848542276) (lf 7969930297422576746566) (lf 195719848542276) (lf 195719848542276)) (lf 3424585))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 188423) (lf 188423)) (node (lf 1351106279510409228) (lf 1116994970223018042) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14564335817) (lf 130854232637448) (lf 14564335817) (lf 14564335817)) (lf 131407411994799)) (node (node (lf 1812111379) (lf 1035926877187244060) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 1008926169741606996) (lf 3691421747) (lf 3691421747)) (node (lf 5839151171) (lf 6272640663966070390804) (lf 5839151171) (lf 5839151171)) (lf 2105533)) (node (node (lf 837756402512576650) (lf 1035953265466703900) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 1103473178103300116) (lf 1531963) (lf 1531963)) (node (lf 745557) (lf 7969732118148251156512) (lf 745557) (lf 745557)) (lf 3162407)) (node (node (lf 29140078338053) (lf 1053941275965423668) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 1103496271471706186) (lf 1597507) (lf 1597507)) (lf 13208400238163494748198) (lf 3391835))) (node (node (node (lf 1155085) (lf 117657073008724) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1026926274868314176) (lf 1433647) (lf 1433647)) (node (lf 13624713357) (lf 7010429357724455305228) (lf 13624713357) (lf 13624713357)) (lf 17248952529)) (node (node (lf 3556941843) (lf 963872580610506780) (lf 3556941843) (lf 3556941843)) (node (lf 29140480991253) (lf 1117019159478976596) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511405016791359471638) (lf 882806691967041556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2105537)) (node (node (lf 4228128799) (lf 8486322023603420708908) (lf 4228128799) (lf 4228128799)) (node (lf 12685107381) (lf 1103512760656707606) (lf 12685107381) (lf 12685107381)) (node (lf 1008926177661403294) (lf 855785095410728998) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3244337)) (node (node (lf 8412526040113556504708) (lf 8855274924974350483510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 765693303332175880) (lf 1613893) (lf 1613893)) (lf 2040039) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 8412580088802280210486) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953868501719538221060) (lf 891794094777597960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2040049)) (node (node (lf 11610988677) (lf 123154362794068) (lf 11610988677) (lf 11610988677)) (node (lf 3154468903) (lf 8043744292016778559552) (lf 3154468903) (lf 3154468903)) (node (lf 114362766885004) (lf 7969660049559096819724) (lf 114362766885004) (lf 114362766885004)) (lf 811091)) (node (node (lf 46732801187861) (lf 105558753935388) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447603) (lf 8855419057754612645974) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564384919) (lf 7969849205141493235732) (lf 14564384919) (lf 14564384919)) (lf 17248952513)) (node (node (lf 10805829783) (lf 8633913990591875072044) (lf 10805829783) (lf 10805829783)) (node (lf 864795044787683500) (lf 134702523744288) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1585320401054597152) (lf 972878685722574886) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 1515697) (lf 8412679167994082541622) (lf 1515697) (lf 1515697)) (node (lf 127008023060679) (lf 972859988789870600) (lf 127008023060679) (lf 127008023060679)) (lf 1071986469458493610)) (node (node (lf 1302663) (lf 1035951068658057312) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 9150593972437638709312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695947) (lf 7969885229540465754124) (lf 1695947) (lf 1695947)) (lf 2007269)) (node (node (lf 819742003734659206) (lf 1117002666804314140) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 9150666049822886068324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973401673) (lf 7969714098252183502870) (lf 5973401673) (lf 5973401673)) (lf 3293449)) (node (node (lf 6510092321) (lf 9150548925446248644652) (lf 6510092321) (lf 6510092321)) (node (lf 12953575583) (lf 1103496269055787046) (lf 12953575583) (lf 12953575583)) (node (lf 7181459523) (lf 936857586492899398) (lf 7181459523) (lf 7181459523)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 123154631229468) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 9150666024534118629430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 936838887815544840) (lf 48933166948361) (lf 48933166948361)) (lf 61030076833871)) (node (node (lf 5436088337) (lf 1053936877918584860) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 9150566955237920948296) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 6272613642368306118676) (lf 16174948553) (lf 16174948553)) (lf 16577781943)) (node (node (lf 1261056275651919880) (lf 1008926169741606940) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 9076653868811560468630) (lf 134706147213320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354476007638) (lf 7969876227838769135638) (lf 136354476007638) (lf 136354476007638)) (lf 3293463)) (node (node (lf 11476967587) (lf 7896071253637961613364) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171377) (lf 134704671424600) (lf 106115557171377) (lf 106115557171377)) (lf 15369789637) (lf 3293515))) (node (node (node (lf 1630343) (lf 1008906381149601846) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 8855419042361449857082) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328519692063694858) (lf 972886377069330440) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 1974385)) (node (node (lf 10134659219) (lf 900819985864507420) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1117012562409111636) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 7674593213570546450452) (lf 14698569875) (lf 14698569875)) (lf 17249001711)) (node (node (lf 18143888236557) (lf 1117019159478976540) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 1103490770289606676) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101288663) (lf 7969930276531855818784) (lf 15101288663) (lf 15101288663)) (lf 3326247)) (node (node (lf 10773348927599370608674) (lf 8265123228703135580212) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5570617411) (lf 675616911396012040) (lf 5570617411) (lf 5570617411)) (lf 16577781959) (lf 3375461)))) (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 12282290339) (lf 900819986669961270) (lf 12282290339) (lf 12282290339)) (node (lf 13490495621) (lf 1071938082556772360) (lf 13490495621) (lf 13490495621)) (lf 1925227)) (node (node (lf 385055) (lf 126450682986507) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 8634040102376557953088) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 6272568601973985820684) (lf 1695823) (lf 1695823)) (lf 2023669)) (node (node (lf 12080816274) (lf 1026926274868150300) (lf 12080816274) (lf 12080816274)) (node (lf 103916265447573) (lf 8486529212276024311894) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211661586583) (lf 7674737328758622568468) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 12819095707) (lf 963864884029325356) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244511) (lf 1103473179177041956) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101206689) (lf 972878685991010346) (lf 15101206689) (lf 15101206689)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8265123229802647207990) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466154191170060422) (lf 747685501624123400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726117)) (node (node (lf 1695903) (lf 1080992562758418538) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 8634112159970596012096) (lf 62126769446957) (lf 62126769446957)) (node (lf 1958095) (lf 6272568606372032331796) (lf 1958095) (lf 1958095)) (lf 8121147479)) (node (node (lf 7896026205551422750854) (lf 125351037141020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 134700912082952) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 7969732112650693017622) (lf 6510288981) (lf 6510288981)) (lf 3244301)) (node (node (lf 123156108132496) (lf 8855419034664868462636) (lf 123156108132496) (lf 123156108132496)) (node (lf 12819292335) (lf 1103500667370799146) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 972891881070067792) (lf 15369789603) (lf 15369789603)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 131950724382748) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 963872580610719802) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 972868784883023880) (lf 119310502125765) (lf 119310502125765)) (lf 13503521126143398363182)) (node (node (lf 14026940557) (lf 864790088797028380) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 981902372551442516) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 7453205263087864905748) (lf 16174948497) (lf 16174948497)) (lf 25233924214)) (node (node (lf 50031738724379) (lf 1080983764853276700) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 1103478675124649996) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 8781623039076013375510) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 12013887651) (lf 900818887158333492) (lf 12013887651) (lf 12013887651)) (node (lf 141300197695665) (lf 1103512763341062206) (lf 141300197695665) (lf 141300197695665)) (lf 1892455) (lf 3244369))) (node (node (node (lf 221195) (lf 1116994971498381370) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 7896107289032050409536) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504387) (lf 5682263784414951669772) (lf 14698504387) (lf 14698504387)) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 1008906378532012060) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 1080987063388209236) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 7231889370199221420052) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2023663)) (node (node (lf 1946378253) (lf 8486313016404165951532) (lf 1946378253) (lf 1946378253)) (node (lf 102816351084699) (lf 1103478675795738646) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843407) (lf 972878685588357156) (lf 1843407) (lf 1843407)) (lf 3260715)) (node (node (lf 15369281699) (lf 8855446060660679245876) (lf 15369281699) (lf 15369281699)) (node (lf 14161584323) (lf 792710503452475400) (lf 14161584323) (lf 14161584323)) (lf 127008828350631) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 981884780365381686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630151028807) (lf 747680004065902600) (lf 56630151028807) (lf 56630151028807)) (lf 1630361895557480490)) (node (node (lf 1187979) (lf 136348502523988) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 8412697187890150195264) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 7969669056758351577100) (lf 5302214727) (lf 5302214727)) (lf 2023651)) (node (node (lf 3691175955) (lf 1116998268757737500) (lf 3691175955) (lf 3691175955)) (node (lf 9002839869819446395028) (lf 8486511200076538052698) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 828747003898052630) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 1564831) (lf 1035922479140995116) (lf 1564831) (lf 1564831)) (node (lf 96111964126363120197550110) (lf 1103490771363348516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 7969885249331675054128) (lf 1859683) (lf 1859683)) (lf 3359035))) (node (node (node (lf 1089541) (lf 5637373959) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 8855419040162426601526) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453701) (lf 891800691847462920) (lf 44535120453701) (lf 44535120453701)) (lf 1974509)) (node (node (lf 1140957193) (lf 819749693805658140) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 1035937872303784008) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716465226540187664) (lf 7674521155976508391444) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7986667575)) (node (node (lf 2214780937) (lf 136347495596060) (lf 2214780937) (lf 2214780937)) (node (lf 105015642742935) (lf 134701985955848) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 6494019608349008805910) (lf 66526963769417) (lf 66526963769417)) (lf 3211535)) (node (node (lf 123158188531856) (lf 9150666019036560490540) (lf 123158188531856) (lf 123158188531856)) (node (lf 35738356162593) (lf 1103496269726875696) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 8781541999571487998020) (lf 15772442787) (lf 15772442787)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 1053936879865249836) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1035930175722389562) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 108863999754248) (lf 14564270279) (lf 14564270279)) (lf 16175194319)) (node (node (lf 936845490254913676) (lf 981883680853491740) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 132504104607889) (lf 1053959967663112276) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167571) (lf 828752501322055700) (lf 5839167571) (lf 5839167571)) (lf 9445854497302812229816)) (node (node (lf 85232590957989897410068490) (lf 1053965465221333020) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 1103500665357533196) (lf 16711622837) (lf 16711622837)) (node (lf 14698504347) (lf 828753601236353050) (lf 14698504347) (lf 14698504347)) (lf 3195173)) (node (node (lf 29140078338083) (lf 1008905279020630068) (lf 29140078338083) (lf 29140078338083)) (node (lf 9445602264933595480224) (lf 1103492972668338246) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13208400242012121219142) (lf 3490133))) (node (node (node (lf 1269899) (lf 109960223162440) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 963875879145603136) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415749) (lf 6272559594774731063308) (lf 14027415749) (lf 14027415749)) (lf 16175194321)) (node (node (lf 14161240211) (lf 1080963973643681820) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1080989262411497556) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 7969786154746709934100) (lf 65426780905495) (lf 65426780905495)) (lf 2105593)) (node (node (lf 1302559) (lf 8043600165833586163756) (lf 1302559) (lf 1302559)) (node (lf 846779546229620890) (lf 1103492969447112726) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1794207) (lf 7969930278730879074340) (lf 1794207) (lf 1794207)) (lf 3522861)) (node (node (lf 15369412773) (lf 837769591886659638) (lf 15369412773) (lf 15369412773)) (node (lf 15235342531) (lf 720657306387382280) (lf 15235342531) (lf 15235342531)) (lf 1892581) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 1053942375477051446) (lf 1450151) (lf 1450151)) (node (lf 98531217785703672605851654) (lf 882787994900283400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411765419)) (node (node (lf 1695889) (lf 1026940568519524359) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8412724209487914467392) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 828753600296828940) (lf 14027448519) (lf 14027448519)) (lf 1859763)) (node (node (lf 5838921751) (lf 1008916274136809500) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 9150612001129799385178) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 828750302432985110) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 4362346525) (lf 8043744281021662281772) (lf 4362346525) (lf 4362346525)) (node (lf 12953575611) (lf 1103478676869480486) (lf 12953575611) (lf 12953575611)) (node (lf 6778806307) (lf 891820490707484740) (lf 6778806307) (lf 6778806307)) (lf 3277119))) (node (node (node (lf 4630585349) (lf 119855827861532) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715875) (lf 8486529194683838267446) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535120453641) (lf 747687700647411720) (lf 44535120453641) (lf 44535120453641)) (lf 1941677)) (node (node (lf 2214731785) (lf 981879282806915100) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 8265105225299742343240) (lf 12953460911) (lf 12953460911)) (node (lf 14027448521) (lf 6493947549655459119124) (lf 14027448521) (lf 14027448521)) (lf 2023655)) (node (node (lf 5972959253) (lf 1035945568885194780) (lf 5972959253) (lf 5972959253)) (node (lf 9076653869361651925158) (lf 134703462531080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 882806692101259286) (lf 136904298930391) (lf 136904298930391)) (lf 3326223)) (node (node (lf 2886000675) (lf 8486322028001467220020) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421881) (lf 134703329247300) (lf 106115691421881) (lf 106115691421881)) (lf 195719848542244) (lf 3457353))) (node (node (node (lf 319495) (lf 98965106884660) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 8265105217603160948794) (lf 103915728511147) (lf 103915728511147)) (node (lf 972891882211819716) (lf 891820483057057800) (lf 972891882211819716) (lf 972891882211819716)) (lf 16040943823)) (node (node (lf 5570207763) (lf 1053941275965161500) (lf 5570207763) (lf 5570207763)) (node (lf 3959857203) (lf 1026940568519524436) (lf 3959857203) (lf 3959857203)) (node (lf 5839151123) (lf 6494001592850987663380) (lf 5839151123) (lf 5839151123)) (lf 2007277)) (node (node (lf 981871590588432522) (lf 1053967664244621340) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576050203) (lf 1103475377126588436) (lf 34638576050203) (lf 34638576050203)) (node (lf 745501) (lf 828753601639006240) (lf 745501) (lf 745501)) (lf 3211559)) (node (node (lf 55528894341157) (lf 1080962874132299828) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1103500669518282826) (lf 4765294659) (lf 4765294659)) (lf 15504007367) (lf 3318163))) (node (node (node (lf 80999653353768227677749252) (lf 119855827861588) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 1035933474257272896) (lf 3288719403) (lf 3288719403)) (node (lf 15906513093) (lf 7231790286609372577804) (lf 15906513093) (lf 15906513093)) (lf 16174948529)) (node (node (lf 29139004465171) (lf 981886979388424220) (lf 29139004465171) (lf 29139004465171)) (node (lf 169328347856932) (lf 1080992560946430036) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104419557713690646) (lf 936849887495585812) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 17249018097)) (node (node (lf 2080595991) (lf 8633895976193365557292) (lf 2080595991) (lf 2080595991)) (node (lf 12685107373) (lf 1103478676064174106) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 882806693175001126) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 1368103) (lf 7379562420672666271798) (lf 1368103) (lf 1368103)) (node (lf 46734143692867) (lf 792714901499052040) (lf 46734143692867) (lf 46734143692867)) (lf 1892553) (lf 3457387))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 8486367065097252634678) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495683) (lf 909808493555515400) (lf 13490495683) (lf 13490495683)) (lf 1974473)) (node (node (lf 774698310208405636) (lf 123151745449995) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243499) (lf 8265105220901695832128) (lf 4228243499) (lf 4228243499)) (node (lf 129756332376204) (lf 8781316788803793485836) (lf 129756332376204) (lf 129756332376204)) (lf 811059)) (node (node (lf 83418980840616371454885892) (lf 963875879145439260) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996995733) (lf 8486511197877514797142) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 7305793440084505690132) (lf 119311441649815) (lf 119311441649815)) (lf 17248821441)) (node (node (lf 12819112095) (lf 900814489111822380) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 1103490771094913056) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 1071957877524906022) (lf 15101272273) (lf 15101272273)) (lf 3473717))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 101166882275492) (lf 8486466144289054965814) (lf 101166882275492) (lf 101166882275492)) (node (lf 127008023044291) (lf 1071939182068416520) (lf 127008023044291) (lf 127008023044291)) (lf 1062978719843958954)) (node (node (lf 1433735) (lf 1117015861950873696) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 8486529200181396406336) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 7969930265536739541004) (lf 16040714443) (lf 16040714443)) (lf 2007221)) (node (node (lf 963857191810515078) (lf 117653516222492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437512780695877238806) (lf 134699569741832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901719) (lf 6272631657866327261206) (lf 8120901719) (lf 8120901719)) (lf 3326217)) (node (node (lf 123708011454623) (lf 8265123224305089069100) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325111) (lf 1103500667102363686) (lf 12819325111) (lf 12819325111)) (node (lf 15504023779) (lf 972886383511928902) (lf 15504023779) (lf 15504023779)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 126450682527755) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 7379562422871689527354) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852041) (lf 972867685371379720) (lf 48933703852041) (lf 48933703852041)) (lf 61030076833839)) (node (node (lf 5436219409) (lf 1080958476085461020) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 8855446071655795523656) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 6493974571253223391252) (lf 14027399313) (lf 14027399313)) (lf 16577650871)) (node (node (lf 1261056276323024904) (lf 1026940568519524380) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115288719541) (lf 1103463281961631756) (lf 106115288719541) (lf 106115288719541)) (node (lf 136354006221000) (lf 7969885235038023893014) (lf 136354006221000) (lf 136354006221000)) (lf 3490073)) (node (node (lf 12013838499) (lf 8043645206227906461748) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171361) (lf 134706147819630) (lf 106115557171361) (lf 106115557171361)) (lf 15906676933) (lf 3342667))) (node (node (node (lf 4899020805) (lf 1035927976698888199) (lf 4899020805) (lf 4899020805)) (node (lf 103915728511117) (lf 9150566947541339553850) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385788735498) (lf 972891874627551240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856716849)) (node (node (lf 10403094675) (lf 100061195714588) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 1026943867054456916) (lf 12550840499) (lf 12550840499)) (node (lf 981902380672499858) (lf 7969741118750436147220) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105591)) (node (node (lf 2214830107) (lf 1117021358502264860) (lf 2214830107) (lf 2214830107)) (node (lf 103916399583387) (lf 1103496267847827476) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101288655) (lf 828753601907441700) (lf 15101288655) (lf 15101288655)) (lf 3162411)) (node (node (lf 10773348923200854310916) (lf 8412697181293080428596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644359235) (lf 720652908340805640) (lf 6644359235) (lf 6644359235)) (lf 15503777959) (lf 3391845)))) (node (node (node (node (lf 286739) (lf 3539313) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 8486403093894271664182) (lf 12282355879) (lf 12282355879)) (node (lf 15369543813) (lf 693636807732150280) (lf 15369543813) (lf 15369543813)) (lf 61030076604459)) (node (node (lf 647199) (lf 131950455947348) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8855401031261475225664) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 6493929530858903093260) (lf 5436465227) (lf 5436465227)) (lf 2007267)) (node (node (lf 98966046916740) (lf 1035933474257109020) (lf 98966046916740) (lf 98966046916740)) (node (lf 103915996881045) (lf 9150621006130030886998) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 7969885233938512265236) (lf 14430036119) (lf 14430036119)) (lf 3260675)) (node (node (lf 1302683) (lf 981879282807242796) (lf 1302683) (lf 1302683)) (node (lf 35738356211759) (lf 1103478676735262756) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622460577) (lf 8781541985277836836906) (lf 123709622460577) (lf 123709622460577)) (lf 3408183))) (node (node (node (lf 1597587) (lf 109960223064075) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8412697182392592056374) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486466157489772093574) (lf 792721498568917000) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1941739)) (node (node (lf 1695919) (lf 1117021359777448042) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 963880277192114248) (lf 62126769446929) (lf 62126769446929)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 8121147447)) (node (node (lf 2214780949) (lf 126450682986524) (lf 2214780949) (lf 2214780949)) (node (lf 101717107859607) (lf 134701180551176) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 828753600967917590) (lf 66526426865737) (lf 66526426865737)) (lf 3260685)) (node (node (lf 123158188531870) (lf 9150566939844758159404) (lf 123158188531870) (lf 123158188531870)) (node (lf 12819292319) (lf 134702523875376) (lf 12819292319) (lf 12819292319)) (node (lf 15772475619) (lf 1071975470918910040) (lf 15772475619) (lf 15772475619)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 136348770959388) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 981886979388637242) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 792726996127137800) (lf 13490512069) (lf 13490512069)) (lf 16175194347)) (node (node (lf 11879587985) (lf 900818886352863260) (lf 11879587985) (lf 11879587985)) (node (lf 12953460881) (lf 1008923970718318676) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353681) (lf 7674566191972782178324) (lf 132506252353681) (lf 132506252353681)) (lf 206716307161176)) (node (node (lf 50031738740763) (lf 1117012562409111580) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 134702523580428) (lf 16711622839) (lf 16711622839)) (node (lf 6107521051) (lf 6125039693076896153626) (lf 6107521051) (lf 6107521051)) (lf 3277083)) (node (node (lf 15235113123) (lf 9150485879449511854132) (lf 15235113123) (lf 15235113123)) (node (lf 7121298999747529801888) (lf 1103490773510832196) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 56631493189671) (lf 3342673))) (node (node (node (lf 352267) (lf 900825487650652224) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 8486403099391829803072) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246211) (lf 5903624713299868942348) (lf 15772246211) (lf 15772246211)) (lf 202317723467824)) (node (node (lf 12013723795) (lf 1026920777309929500) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 1117015860944044116) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 7969759133148945661972) (lf 1761367) (lf 1761367)) (lf 2023615)) (node (node (lf 18143888187405) (lf 7379517379178834346028) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 134702523662358) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843359) (lf 7674737337554715590692) (lf 1843359) (lf 1843359)) (lf 3309867)) (node (node (lf 12148121765) (lf 8855473082258443518004) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 972854491231649800) (lf 15235326147) (lf 15235326147)) (lf 135805726941383) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 1008906378532257846) (lf 12416508069) (lf 12416508069)) (node (lf 56630687899719) (lf 765694402843820040) (lf 56630687899719) (lf 56630687899719)) (lf 131407546245291)) (node (node (lf 1187975) (lf 136348770959444) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8634058116775067467840) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 828747003226963980) (lf 7449731147) (lf 7449731147)) (lf 2023635)) (node (node (lf 5838659603) (lf 109956800512028) (lf 5838659603) (lf 5838659603)) (node (lf 9002857884217955877012) (lf 8634085152666482901082) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 6051252714582900473878) (lf 53332287348821) (lf 53332287348821)) (lf 3449251)) (node (node (lf 1318945) (lf 1053936877918912556) (lf 1318945) (lf 1318945)) (node (lf 11732417495893667069982) (lf 1103496268921569316) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 7969930285327948841008) (lf 6913040483) (lf 6913040483)) (lf 3391803))) (node (node (node (lf 872488965) (lf 9060384796) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 9150566945342316298294) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964805) (lf 909815090625380360) (lf 48933166964805) (lf 48933166964805)) (lf 16175177901)) (node (node (lf 2214731789) (lf 837764092583575580) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1053952271081701448) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078771728) (lf 7969669061156398088212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2040055)) (node (node (lf 5972959255) (lf 981902372551442460) (lf 5972959255) (lf 5972959255)) (node (lf 135802505322647) (lf 16443179016) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 828755799991205910) (lf 6510288969) (lf 6510288969)) (lf 3244303)) (node (node (lf 1335331) (lf 819754093865517108) (lf 1335331) (lf 1335331)) (node (lf 175926223028272) (lf 1103500667773452336) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 7969930296323065118788) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293511))) (node (node (node (lf 1105927) (lf 1053936880133685292) (lf 1105927) (lf 1105927)) (node (lf 1351106279510458404) (lf 1053944574500307002) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027399365) (lf 114361557975048) (lf 14027399365) (lf 14027399365)) (lf 16175194287)) (node (node (lf 1204243) (lf 1008905279020367900) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 1080981565829988436) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107603027) (lf 7231862348601457147924) (lf 6107603027) (lf 6107603027)) (lf 2105589)) (node (node (lf 120407194820755) (lf 1080987063388209180) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711688377) (lf 1103464382010146836) (lf 16711688377) (lf 16711688377)) (node (lf 120410617757850) (lf 828755800259641370) (lf 120410617757850) (lf 120410617757850)) (lf 3227941)) (node (node (lf 55528357404707) (lf 1026919677798547508) (lf 55528357404707) (lf 55528357404707)) (node (lf 9445602264933327044768) (lf 1103496271203270726) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13208400242012121219110) (lf 3539285))) (node (node (node (lf 1400971) (lf 963880280480464968) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 981890277923520576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415693) (lf 6493920523659648335884) (lf 14027415693) (lf 14027415693)) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 864793387331960860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 1053968763756265556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788998) (lf 8781442893991406600212) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2105585)) (node (node (lf 2214846491) (lf 8264961094718503436332) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 1103496267982045206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1761487) (lf 828755801064947750) (lf 1761487) (lf 1761487)) (lf 3178801)) (node (node (lf 15369281669) (lf 8264979114614571089974) (lf 15369281669) (lf 15369281669)) (node (lf 14161633475) (lf 738671705165299720) (lf 14161633475) (lf 14161633475)) (lf 16712081639) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 1080963973643927606) (lf 1515687) (lf 1515687)) (node (lf 98531217821732469624815622) (lf 891795194289242120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 129207851638955)) (node (node (lf 1302667) (lf 1026940571136852058) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8486511185782886891584) (lf 12819226791) (lf 12819226791)) (node (lf 1712335) (lf 7969759128750899150860) (lf 1712335) (lf 1712335)) (lf 1728691)) (node (node (lf 47832447049751) (lf 1035937872303685660) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 8855491117547673960538) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 7231844335302459260950) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 6509830173) (lf 8265105209906579554348) (lf 6509830173) (lf 6509830173)) (node (lf 106115691372719) (lf 134702523793446) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 936856486981271620) (lf 7181492323) (lf 7181492323)) (lf 3309887))) (node (node (node (lf 1409392645) (lf 119852807454731) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 8634103147273783115830) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166964745) (lf 765702099425329160) (lf 48933166964745) (lf 48933166964745)) (lf 1957999)) (node (node (lf 3288473609) (lf 1008900880973791260) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 8855401035659521736776) (lf 16174686383) (lf 16174686383)) (node (lf 15101206735) (lf 828747003763834900) (lf 15101206735) (lf 15101206735)) (lf 2023639)) (node (node (lf 5972860937) (lf 1053959967663112220) (lf 5972860937) (lf 5972860937)) (node (lf 9076653869361651925142) (lf 134703730999304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 891813891356016662) (lf 136904298930377) (lf 136904298930377)) (lf 3277077)) (node (node (lf 3422871587) (lf 8855256909476329340980) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389089) (lf 134703463465030) (lf 106115691389089) (lf 106115691389089)) (lf 1603336999258325028) (lf 3162443))) (node (node (node (lf 581639) (lf 981883684142137396) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8412679170193105797178) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 936856480001851400) (lf 1663051) (lf 1663051)) (lf 16040943791)) (node (node (lf 1812127763) (lf 1080962874132037660) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1035947767908483156) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 828753600833699860) (lf 14430134467) (lf 14430134467)) (lf 2007229)) (node (node (lf 981886983952621706) (lf 1080989262411497500) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1414164371814629418) (lf 1103478675661520916) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 794709) (lf 7969741125347505913888) (lf 794709) (lf 794709)) (lf 3227943)) (node (node (lf 55528357404677) (lf 1116991671688134708) (lf 55528357404677) (lf 55528357404677)) (node (lf 5033730115) (lf 1103500669920936016) (lf 5033730115) (lf 5033730115)) (lf 15504007335) (lf 3440993))) (node (node (node (lf 9887580933094851559428) (lf 119852807913483) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 1053947873035190336) (lf 3288719399) (lf 3288719399)) (node (lf 14027366541) (lf 7305577262904345001996) (lf 14027366541) (lf 14027366541)) (lf 9445818464107209818288)) (node (node (lf 3557007381) (lf 1008908577555300380) (lf 3557007381) (lf 3557007381)) (node (lf 169328347856916) (lf 1117021358502264916) (lf 169328347856916) (lf 169328347856916)) (node (lf 14564384979) (lf 972878684514615316) (lf 14564384979) (lf 14564384979)) (lf 17249018081)) (node (node (lf 4228112411) (lf 8855256905078282829868) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 1103472079396962336) (lf 12953559221) (lf 12953559221)) (node (lf 6510288977) (lf 891813892429758502) (lf 6510288977) (lf 6510288977)) (lf 3309873)) (node (node (lf 56628540137507) (lf 864791189650931766) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530236715075) (lf 101165002031112) (lf 55530236715075) (lf 55530236715075)) (lf 1974501) (lf 3539307))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 8633941017687197483062) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543875) (lf 936830091722391560) (lf 15369543875) (lf 15369543875)) (lf 2040009)) (node (node (lf 253969) (lf 123154631229524) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 8412679173491640680512) (lf 7449468971) (lf 7449468971)) (node (lf 129755929673868) (lf 5903633720499123699724) (lf 129755929673868) (lf 129755929673868)) (lf 679987)) (node (node (lf 98966046916740) (lf 981890277923356700) (lf 98966046916740) (lf 98966046916740)) (node (lf 99517816152213) (lf 8855446079352376918102) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 7453367392674450538516) (lf 14430134471) (lf 14430134471)) (lf 3162371)) (node (node (lf 1319071) (lf 8043681230626878980140) (lf 1319071) (lf 1319071)) (node (lf 35738356244535) (lf 1103496268653133856) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821465) (lf 7969786166841337839658) (lf 17248821465) (lf 17248821465)) (lf 3506485))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8855401025763917086774) (lf 1400875) (lf 1400875)) (node (lf 7896134315035445444742) (lf 720660604922314760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1071985919098699946)) (node (node (lf 1695879) (lf 1117018060974129252) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 8855464081656258527296) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695943) (lf 5903633724897170210836) (lf 1695943) (lf 1695943)) (lf 2023543)) (node (node (lf 963870385950048390) (lf 119852807913500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957911) (lf 134700106678280) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332425) (lf 6493992586751244533782) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 123708011454609) (lf 8412697176895033917484) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325103) (lf 1103512761730449446) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 1071965575314260038) (lf 15772459235) (lf 15772459235)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 126453166161948) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 8043645209526441345082) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101460473106039095364) (lf 765703198936973320) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 110620845065368920025317422)) (node (node (lf 10805715085) (lf 819754091852234780) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 9150593976835685220424) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079633) (lf 828750302298767380) (lf 16175079633) (lf 16175079633)) (lf 2039929)) (node (node (lf 1261056276323008520) (lf 1035947767908483100) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 12416639157) (lf 1103464381473275916) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454570696) (lf 7969903249436533407766) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3162395)) (node (node (lf 15235063971) (lf 8265006135112823734324) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 1103490773108179006) (lf 106115557105825) (lf 106115557105825)) (lf 15369543845) (lf 3178833))) (node (node (node (lf 9740205138888510980100) (lf 1080963973643681803) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 8486511182484352008250) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698537163) (lf 1071975465952673800) (lf 14698537163) (lf 14698537163)) (lf 202317723713616)) (node (node (lf 12013707411) (lf 963870381587218460) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 1035951066443415636) (lf 12148170915) (lf 12148170915)) (node (lf 5973385237) (lf 8781397857995132813332) (lf 5973385237) (lf 5973385237)) (lf 17249001663)) (node (node (lf 15944730714125) (lf 810742496564248620) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276699) (lf 1103500665894404116) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843419) (lf 7969759141945038684196) (lf 1843419) (lf 1843419)) (lf 3195179)) (node (node (lf 11611185315) (lf 8486484157588052852788) (lf 11611185315) (lf 11611185315)) (node (lf 13356277955) (lf 738667307118723080) (lf 13356277955) (lf 13356277955)) (lf 131407143526599) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 8855337975369133785142) (lf 15503646887) (lf 15503646887)) (node (lf 1026930679425286276) (lf 720658405899026440) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1630363545429098570)) (node (node (lf 647215) (lf 131948912214027) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 9150548936441364922432) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 828744804203675660) (lf 5436465223) (lf 5436465223)) (lf 2007251)) (node (node (lf 98966046916740) (lf 1053947873035026460) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 9150666042126304673878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577650839) (lf 8781559987581718446100) (lf 16577650839) (lf 16577650839)) (lf 3293443)) (node (node (lf 12819095703) (lf 1008900880974118956) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211743) (lf 134702523777060) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441441) (lf 972878686393663536) (lf 141302345441441) (lf 141302345441441)) (lf 3473719))) (node (node (node (lf 1597603) (lf 117656804573195) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 8486484158687564480566) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486466157489704943750) (lf 101165807435784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726061)) (node (node (lf 7600842271574581133446) (lf 1117024658312331376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 981894675970031688) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 7305586274501646270484) (lf 62128917192777) (lf 62128917192777)) (lf 7986798679)) (node (node (lf 1543675913) (lf 128649974677532) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669463) (lf 134701314785288) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 7674593214670058078230) (lf 5973385289) (lf 5973385289)) (lf 3293453)) (node (node (lf 1008911880453079184) (lf 8486511174787770613804) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7084410014100092207262) (lf 1103489672657010736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007331) (lf 7674737355146901635140) (lf 15504007331) (lf 15504007331)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 94563637493767) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1008908577555513402) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013063) (lf 972874282441244680) (lf 119311039013063) (lf 119311039013063)) (lf 132507192090799)) (node (node (lf 14027071633) (lf 98961684070428) (lf 14027071633) (lf 14027071633)) (node (lf 16174817457) (lf 1026938369496236116) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906933904) (lf 7969714097152671875092) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 25233924184)) (node (node (lf 85231410240267290920763402) (lf 1026943867054456860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 1103490769752735756) (lf 12953526453) (lf 12953526453)) (node (lf 1558295504352788506) (lf 828750302701420570) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293467)) (node (node (lf 8338730055520019054755) (lf 963869282075836468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 1103496271069052996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 61029808136231) (lf 3391829))) (node (node (node (lf 614411) (lf 900825487919087680) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 8633977051981774651456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772377291) (lf 6051198665889813790732) (lf 15772377291) (lf 15772377291)) (lf 16175194349)) (node (node (lf 14161207443) (lf 1035927976698888220) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1035953265466703956) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 828759098391920660) (lf 48934106488855) (lf 48934106488855)) (lf 1958079)) (node (node (lf 2214830101) (lf 819749695819005996) (lf 2214830101) (lf 2214830101)) (node (lf 855787295844221082) (lf 1103489670912180246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794263) (lf 7969885242734605287460) (lf 1794263) (lf 1794263)) (lf 3391789)) (node (node (lf 15369347237) (lf 9150620987438333214772) (lf 15369347237) (lf 15369347237)) (node (lf 13624729795) (lf 675621309442588680) (lf 13624729795) (lf 13624729795)) (lf 135805726941351) (lf 3408231)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 1026920777310175286) (lf 1368229) (lf 1368229)) (node (lf 56630687948871) (lf 792716001010696200) (lf 56630687948871) (lf 56630687948871)) (lf 131407411962059)) (node (node (lf 1302673) (lf 1008923973335646294) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8855419045659984740416) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 828750301761896460) (lf 7449731143) (lf 7449731143)) (lf 2023603)) (node (node (lf 3691241495) (lf 963880277192015900) (lf 3691241495) (lf 3691241495)) (node (lf 9002857885867424645268) (lf 9150593986731289870426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106603593) (lf 6125039690877872898070) (lf 48934106603593) (lf 48934106603593)) (lf 3482023)) (node (node (lf 2214846493) (lf 1080958476085788716) (lf 2214846493) (lf 2214846493)) (node (lf 11732412989545260630046) (lf 1103500666968145956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 8781623053369664536624) (lf 7181475939) (lf 7181475939)) (lf 3473723))) (node (node (node (lf 1409359877) (lf 5637373963) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 8486511180285328752694) (lf 129204227498147) (lf 129204227498147)) (node (lf 40136939708425) (lf 936836688792256520) (lf 40136939708425) (lf 40136939708425)) (lf 1941733)) (node (node (lf 3288473613) (lf 94563637493788) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 1080973869248577608) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 8781325800401094754324) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130775)) (node (node (lf 5972877321) (lf 1008923970718318620) (lf 5972877321) (lf 5972877321)) (node (lf 135801968320663) (lf 134702925594632) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120967257) (lf 7674638250666331865110) (lf 8120967257) (lf 8120967257)) (lf 3260687)) (node (node (lf 2617548835) (lf 8043600170231632674868) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028256) (lf 1103512762401538096) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 8781623064364780814404) (lf 1876069) (lf 1876069)) (lf 3342663))) (node (node (node (lf 73735) (lf 1080958477897957420) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 1080966172667183162) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14564270277) (lf 118759604551688) (lf 14564270277) (lf 14564270277)) (lf 16040943847)) (node (node (lf 1543675923) (lf 1026919677798285340) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1117010363385823316) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 7969732111551181389844) (lf 6107619411) (lf 6107619411)) (lf 2105581)) (node (node (lf 120409073868947) (lf 1117015860944044060) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116998273120780468) (lf 1103472078591655956) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 794715) (lf 972878684917268506) (lf 794715) (lf 794715)) (lf 3309861)) (node (node (lf 55528894275619) (lf 1035926877187506228) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602263833815416992) (lf 1103500669249847366) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13208364209366475784230) (lf 3359063))) (node (node (node (lf 1663115) (lf 1008916276754251848) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1008911876090396736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906463941) (lf 828743704692031500) (lf 15906463941) (lf 15906463941)) (lf 16175177937)) (node (node (lf 1220629) (lf 102260219002908) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1080990361923141716) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 855785094202769428) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2105569)) (node (node (lf 2214846487) (lf 8412535047308448284716) (lf 2214846487) (lf 2214846487)) (node (lf 12953559227) (lf 1103500666028621846) (lf 12953559227) (lf 12953559227)) (node (lf 1761439) (lf 828759099599880230) (lf 1761439) (lf 1761439)) (lf 3211569)) (node (node (lf 125905692565637) (lf 8412553067204515938358) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235375299) (lf 747678904554258440) (lf 15235375299) (lf 15235375299)) (lf 1974503) (lf 3391851)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 1450149) (lf 1116992771199762486) (lf 1450149) (lf 1450149)) (node (lf 98531217821735768159698950) (lf 909809593067159560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1071986469458690250)) (node (node (lf 1433739) (lf 1117012562409111559) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8634085138372831739968) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7969786150348663422988) (lf 16040730831) (lf 16040730831)) (lf 1108019663920054450)) (node (node (lf 84023517546408279781031942) (lf 1053952271081603100) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424633159703) (lf 9150639022727563657306) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 7305631311597431685142) (lf 6510288983) (lf 6510288983)) (lf 3211529)) (node (node (lf 53330676293661) (lf 8412679162496524402732) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575607) (lf 1103489671985922086) (lf 12953575607) (lf 12953575607)) (node (lf 6913024067) (lf 972885284000301124) (lf 6913024067) (lf 6913024067)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 119856096296988) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 8855464076158700388406) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852101) (lf 792723697592205320) (lf 48933703852101) (lf 48933703852101)) (lf 62129856929895)) (node (node (lf 5435957257) (lf 1026915279751708700) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 9150548940839411433544) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948559) (lf 7969687075554907602964) (lf 16174948559) (lf 16174948559)) (lf 2023607)) (node (node (lf 5972959241) (lf 1080981565829988380) (lf 5972959241) (lf 5972959241)) (node (lf 9076626847213796245654) (lf 134704133701640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570696) (lf 972878684648833046) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227927)) (node (node (lf 6644097059) (lf 8043618184630142189620) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744825) (lf 134703731900490) (lf 141300197744825) (lf 141300197744825)) (lf 1603336999258325028) (lf 3195211))) (node (node (node (lf 1237127) (lf 100061195714567) (lf 1237127) (lf 1237127)) (node (lf 103915460059277) (lf 8265123232001670463546) (lf 103915460059277) (lf 103915460059277)) (node (lf 12175256455500754599946) (lf 972885277557686280) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040911023)) (node (node (lf 3422740499) (lf 1116991671687872540) (lf 3422740499) (lf 3422740499)) (node (lf 3557187603) (lf 1053962166686400596) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 7231871355800711905300) (lf 14430134419) (lf 14430134419)) (lf 1941693)) (node (node (lf 8043618172539877081226) (lf 1053968763756265500) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629402) (lf 134702523645972) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794653) (lf 972878685319921696) (lf 794653) (lf 794653)) (lf 3260711)) (node (node (lf 55528894275589) (lf 8043744285419708792884) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570601027) (lf 1103512765085892696) (lf 5570601027) (lf 5570601027)) (lf 16040911047) (lf 3490145))) (node (node (node (lf 9887652990688889487364) (lf 119856096297044) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1080969471202066496) (lf 4228259887) (lf 4228259887)) (node (lf 15906414733) (lf 7453151215494289850380) (lf 15906414733) (lf 15906414733)) (lf 974947)) (node (node (lf 5704491029) (lf 1026922976333217820) (lf 5704491029) (lf 5704491029)) (node (lf 1387137825643986964) (lf 1117024657037197396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384967) (lf 1071957876316946452) (lf 14564384967) (lf 14564384967)) (lf 17249018049)) (node (node (lf 4228112407) (lf 837764094328520748) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 1103473178908606496) (lf 12953559213) (lf 12953559213)) (node (lf 6510288929) (lf 909828290939273254) (lf 6510288929) (lf 6510288929)) (lf 3375413)) (node (node (lf 56628540203047) (lf 7896071254737473241142) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 855765297221763080) (lf 55531042054213) (lf 55531042054213)) (lf 2040037) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p24448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1e02783069bbb033c6ee43138d4a0c4a18ac6a50629084e0308212849301d4124424180ea0902121c0750485091603a82449b9b01d46e6424780ea091a214c0630851048e02f81228253017c094412b80be04aa042c0710109049e02f8126824b017c09245c98d461722188c6a506210c5e3528316861f1a9418746d38d421b4a6e1c0731b85056e039815a82b301cc0ac442b80c610aa216c0630859109e03184269be31a946f84def87de37ba6ddc0611b753b1e37b86e09d8b18dc3704ec380be060c0914e418306017c7204ec180be3b02151c65d05451dc640587709d8306440914dd3818e01c404281a91ba618ec75fc37f04dd374e0638071010a06ac0d4863b04d2374a75ec3811ca318ec13747679ca21d9a6e3c70506fe371a746c63b09013a26063879c9bab37541bf81a89d0b00b408743979d120e5a71ac58d099d1e760c38589035510be031842e8ed716240d6474d8ed61d323ccc7db0f390f56144805b02fa3a341ea8e348ec33a143b0475d851205f41ad8e35072e0f563ae88150f310f361ea86d907991f163cf87c48e8f20943a34ebb893e121273dc0131cf61d8275cc073031a3aca75bc183015d39b61f3840e9b9f39b4117473780ea373a101c05b0405024639b80909d6b00fc4acc0b512b13ace0688eb1893a02ba3acc75900fd3abe15d80ae8fff0af4057473d8ffe1cf2756c5890a213a460368e4c8e63024474887309d571ebc38e480d901a1ea43d383b89bf3015c6fc4ea980ee1212749c3e11d253a9e02881089c97392c0484ea1850638d23dfc8270f7d1ece02b80910e62209438e8067000638e2165c2cb015d1cd604887310e6a209440a871d0f663a8420c447180ee11c2752c061052202ba74fc17d00d63a7a751c66509653a8600280669d3f037418e8e4c9d3b00d403f4e9b8e421da26fcc2b31bf238d274bc48d00ae0f8474b4e9980ae3a5e21d841a8e771cec0484e9581221cc4412871d00cd3a4e30684649d2320943e384b29d1f1cc40484e399c72080a744ce890121204641488110d111cbe39787609d1b0d6c1c94e8b8e421de2725ce4b04093a2639b879b8ffe1e6a721c0130122390c385476d8fb61db2743c05f0322140c09247b78f3e1eda742c7db0e9d1d663ac80908e671ccc0484dd7812212c46eb87309d071e8c1dc4e818e421caa115c06d04551e5641487948ed71ffc3b5472f8fb61cba3d1c81b0f451c4638887cc9cff39f44ec80ff11b539f607e8101125d39ee3ed870e8fb320a43ec481b903a206a39cc73901211f3e41487ce9cf304b417e4e7785b60bf2518ca310ab2286a73ac2db05f539ce11183d29ce3031c4044e6f893e02ba736c0911c861d9a3b2c8250ec939ae0dd85cf040d39a640a875c8e4320543904e4d80b20244726811e9ccf033c2c681b09ccb0fa42444e6380d2094c03f4e299c521b2a715ce2b0d951ca641387289c6338c41584e3d8d1238f43f14e5580da016c0dd8e55045a39863ad8e5f904e1d9a725ce4b0eb9397602d8e549c9301c4065808492b305d40b1809100fa1d6639888250e4d1c4e46088d903b62562388c0910e261cea384c7590ec21c24388871d0f6a392272dc7350121392672480669cb320543d94e578ec21f6c3da4e558376080a03dc07b055e394e3948e51904e1dda727c077093202ba39fc8150e7d393639f8e4b902a1cd23bec7110ef93926002841a901301c44044e478ffe1d3271fce3f0eb1391641287588e93209c3a447af904a1eba721c8270e65390607181228e831d043ff875e9c7f209438e4e3d9056203a71bc0751c6d37b603b8dec9c771c443b047f790521fda71cc76101221c4439c4e37853209120aec07302b938d60dd82009c670abc718c0910eea209439848098092021238bc71710111e46256848082bf01cc0af46518dea1944378471b8e361e4270bc6a90d911e4e70b87929c5f0b6c716c6cd1c570bf4714c8190f0320a43c04e238d4a388a38ac81b0e2a1e8c1da4e27854a0ed2712c6af082a13d2711c2e3062138860e380308f1720ac3c547838f060edc38a87a29c3f0b6417e4e1d82360c8a70dc6ff0d420d543694e19899619f23a2c6b50de11c6638c87449c2f20ac40b47d790561f5a70ac36f06e20bc41214e139c1e1a7a708c81d0f050afe16982bf015d19be33786e09c1f00ac01685b49c1b073414d82429c17046c27b4e0985320902703c2ad03420ee23d5c29704851c1e20180130f5620943834e058c5a11bc2404e0386de0dcc03a81c30532090a700c39b06dd37fe286850701e90c1e18380e7020d37f603b84a107de11c26fdc0e3020d37e63ac88250ee937de37c8df586fe1b826f9c09b015606aa2edc5db0bc61a7a6f8c37905ca0c3a0e3c1c5038e1a7a6f7c0630942109a6f6c4a308e137ae36885489bd312ac0574de781d213926f2c1870af1378e24684b49bc3038c08441b3812a028c0d741ad8366025c0d64ddf8d421ad43694ddd8b16376e24e84ce9bb312c43d78dd7904a1f1a6eac187035206ac6e9c7050dc1374624d806308920f9c2144dcf853609126e6c1c90481372e36585bb1b9320643f2c8290fc9371e31d86e09b8b1aac29286cc9b8703cc0ad4b079b862bac28c8b069b8714742948ad49b831ab43664dbf855619b26dec2e1070e0d726ddc1c9052e084a12ac2ab04a9) (q (ReplayFast.packedGroup 6 0x131c2c848319f8e20c408088349f8f03fc07e885a9beb017c0928025015d1f5640c87e50b711f461bb86e08d071c146fa45bf8d720d3436942ff87fe0bfc27586830d0e16fc7d782fc85ff1f443ea87e70f120bfa7e2c3ff1f87165c2dc4da788de121a6d0c63f0b3a183a62ccda118b210dc6d34fc18b2e16ec79fcf3f0fd53efe0f683169def3bdc0334fbd8fae13da328c6bb0ca13eee1c286f09f730df4187487f8ce6133a33bc677099d1ade29d86b6907f3ee441f8561110e156c2b3887e9f6701dc03a8ed300e200a400b8fb2907f210c41f88389f6718b47d9483f8ab2159c41f4ee78c523b9a7dcc55f0aba20e20b1ccc7197a058c63b4fb790321e0473b4fb58a6204047164fab8c663eaa7d9c487090a13042074fb18b763ebe3f387849f5b0b6407e82fc8c97125432587db0e713eae03b8071098e121270ec6b31c392256426856111293ea63c487d49f430e047d04fa586fe01c403a8fa486c308a41b086111f4f1fd43cb471b86461c6c3654ee780ee01d47734fa5858209ca7d1c5970b753e860f682749f3f140c0954f9d8d5a0c8c366871b8e36208a79bc6a51e6d3e6e26784848d6f1adc3694f4786fe3d1a7ccc64d0cf913d633f868309e9072e0e581cd0d3d3e5e036827b0e713bb61f38eec9f2b12541f085cf083d3e4e05b80c117c93e460db81e09f1f03340c280ae88ef11dc3704f8d819a3e2e0c380ae9f13367c2208daa99f333ec2208cf89f0f12a42164f85838609027c1cdc90d953e067b280af00e60dca7bfc81b0c213df63348f7b8e2e207a7bccf251b813dde641813718d13dd606780c719013dce13e828119cd3dc622284411a853dbe1de856903593db630684609ed702e43328f55807e3d527b4c293075d3d9e01a807c9ecb01d414c80ae9ec737f47b0c62d0c413d7e2398c7e9ebb1c2c38f4f5b80a600c23b3c27b055e1d9c1154f598c6e17227abc27b037209341164f5584a601fc729ce5305613d4e0c480eb02553d4627f8f4f894e10b27a0c4a11e813d360c5836905320eba7a5c39905d60db27a4c5950b753d1e16083d69e8b07b41874edf8dfe1b82088c0e502b1042e088801902151bee35086fb1dbd3d0e31486e09e830fbc21442ff85fe1a142df4f3f8f120bea79ec69b0b91222e1728372908b222c4224f3b86fa07cc18b4f398e021b8279bc37d0dc13cd617183129e670df41884f3188de1552797c5a70c3d3cb638182cf07ad3cae3d687c885971a8c76242b985720b2a794c37b0dc1222e2b0888a9e4f19540574f258f460eda791c2ab04ad153e26b854e9e430b6c1b04f1f8386090a78ec06f00da184a40dc81b0ff13c6e16083ce9e33127426680ae8c27165c3094f1780b61ed472c8e3b1cb600241014f1580de12543de4f1380e2031c0574f118dbe1202787c3e70896109a732ce6508e13a7e0678e9e9e1b106c755ceab00cd3ac60c380cf1d613c2e2d6861e9e1309fc1d987390f320e4a783c0730ad6159c0578f05803e056a6e1c18901d605622a8c5511b853c0e0728f0183020562768c3e70a1a3b42769c62b1da5098e0668263035139ee73d82028bdb00e403345e78bce17b434f4eff8b6a1a7a131c3c7079239c402482631db93bf605481a89df7099437043f187e60fc434f4ef98f6e10626e7c06d050a0d6c6e74ef79c7e080a77ac49b08513bce71f82009de30b8c1874eef894e10ba776c44d08512026064880887870f0c3704eeb8c5a1892774c6291dcf19343114eb780be3ada772c193075d3b8e37a86e09dc30a4c0c98eb29dbf18cc3704de9832637a276ec1090222039c1874edb87b6106276cc125005a109a76bc3eb081d37a61508de89dab129c286842c9da7169c3124e858b8e3a12768c4a7084d3b3e24d84269d9b0bec3c087a107693b2e33c86770dc13a7e2c581ae84d709ac13486e0877f0efc3704e9d87ce10ba74dc1bb1c8a1d94100822f06320d641d74e9980ce38fc7504e938e42019a747c6a50d420d5a138c3b1036109b613886df04d93a161f3844d081d39ae31686e09cab00ac076831103f1392e2e3840e9c73140c09443ed9d36019a1f5c3ed07d61a7a6fcc6f31bbd374e05b803f04a601ea415c04f021920a60248dd2868339a4100433986721a5c1a04827803a3a1203dc06900f51d660348758904b016c71c481d80b6392a40ac27d1bf11c2602e87088ebb016c3ae481380de3a4a407c2891d3d202e02e8e6a9003123c74c47fb80d23a723f8c2831ca9019e02b8066829f01ac0a7420180b6080203fc06900fd08b6036822c82a301ac0a8415380d6054a20ec05d0839106e02e841a88c301bc230441980ba106220fc05d083d081e02d8206840b016c102411f80b2047a22fc06f08bd118e037846280fb01a403e422f80da08ba232c06f08c91f8640e87f08f7320743dc476f90521dba3aac8150ea91ef64128e8e8f5320943de47a78f521e9a3c4c7a90f111dce3d487728fbf1f843ef47d38fc21f4a3fac80b0ff51fce40587f28f77202c3dd47e790161f9a387c82b0e1d1fb641587f48f9b20ac3f6479f8f3e1f323edc7db10011d5e3ed87568e17209c38547ad904e1eb23a9c8270ea51a2640986888e1f203c34440138e1e004a386c70d00251c2e38580129d930d6c0be828507253a8602d8ea09c1b01d470647ab80ea1eaa704c0751c11) (ReplayFast.packedGroup 6 0x16f436488a681c305dc41240df837e06f4387400f80c22fdc02f8bef00aa20bc44c831f07c60a2418e8e5b1c9a396400780df01c2107c2e885cd11510f8e4298c0a863f173c1458e5b1cb2107c00783e507c6393418f831b11531b24444c70f102d21de2c4858b181210e4603485b8d7617c2429c6ef17fd1ee68058c088b07214c2bd886d0b0610c403187b90a92318a429c57b202d1f7e34c86930a211ee6218886d0a92029c04a84310b061ee4267887f10da403c0308c671896173c2fb88888f7322344369015201e31922c1c43110da15243dc8da9111a10c44298437087a22a42ae86cf103220843c087df0b06155c1108ca916c221fc43b8b9706023b2c185885a90ef065402f88770266350c6a58473092e173c6a38fe107c2117c658c7bf0eb532ae0998d3896c3017c5b04ca9814e025402f84cf16c304cc6a448a990a610f44468431014e025445484cf00be35240518095026606ac6b148a990a610f421b888d086221b401180150bee22a45b090031b6a21fc6db4b61887a173c7fa887690a721b4807806310a63fd46b0485380c6017c0998d448fbb1e0418047b9911a10c443680a7012a018c4298d0b099e403c65485fd114e2d843ee87b9088e0ffc4494b6180c6017c5b08cae9953018c02f8caf0d9e20843ef8b618266160a429cda9111a10f421884370cee06cc8098d108cef008c00a86a3081e2d820d9c0a7012a133c33d86790cc621fc33b806110a6337c6848cf1092e32ac6588d0708ea1f4463d8069036632a4129822119a932c60308cdf0b9e0a2c24b80a7012a133c3318677014a00841f087c30c1618346758f29048532ae0308cdf1a12173c14584970cc602940108cab1a0e0f843e1860b0c1a09246754cab80c2337c33d8cf1017a34241458663014a008423a8ecb18f601a465b824119d6093c72e872f0ff5214e33d866308e611f47658cb110a632e463f8d0f00d2125c6554cb9996201bc2498cab996e3fd46554cb78146025402a801f04960dfc0ac81af1952331463a8cf5197600d414589589953017c02a80bd04fa38c415887770e521fec636817718d1214e051809500c2017c02a801f19b632a46708c71017a3dcc249803510a6092c1bf875902b206bc0bd81771a99214e0308ce719c2029401082410c463364127860d10a532c6051809500c2017c02a837b06ee06bc6558cc119b632a46708c71017605dc7b9806f092600d43ac8959049e32e41b28cd89957017c6558cb702663342655c05f1956332c0998cb09957173c1458497014a017c01083e10f86182c3068243195604cc6614da99c9640544468431014e0294051809500c6018401090171786360c6d28dab086e133c33b887f1b3e198c33c8dad08e61b8424b828b0b9e36a41f08e9f0f860ddc305860d0492362a80bc86d201d4056218901390da1522725c43110da017c29a85491a7e04cc6af4d9d886e36726efc023002a392a446c88d088a10c44368ff50a92377a68fc06300be347c0978cc8a02311bc30f500f8a66149c44950098aa63c12446c063111a028c04a8581035630ca446c4af20122232806c3bd03613f9e0db8fe6911b1574446500990da4024219843b0872317c805c4310a913c160518f04a013008c00a8431200717f42074feb844619f27f4c5950b713ede7db86ce912f076c2e0486d912e21b43688feb0862018c01180152006314c7f49000a00710c40118015087610cc8015007a002314a7f5c6071fd51e0e3c18e769e1b00440018f0ca00b134c71250039fd23142682c063200610ec2208d04a007018c601843318013fee02f8ffa8227045c0898e42a00310ec2208d9a9fe31c743d7841890e7008c00a85c5081d21b6439889710da37e41aa80a3012a06c43038063004600542ff8ddf18c610cc2078c5e9bbf018c02f843b1a8a04cc6b0486d8c0e21cc051809500be007c00a8ddf06aa0d4c0d8886d1a4630e4097810d199d21ce30388729d9b0b647664fed9e7e3d226aece8b0561225e7f88fed014e028c04a805f0362181c30184cf10e631946a481331ac521de030805f189634c40998d5c90eb21dc44b853510e921de28f852310ed21ce439852f0a5621da439c8830a6a21ca7f6c3551fd9377e051809500be40048018137027e377c68d5003a002028c04a805f1a7e04cc6ef8d5ea003028c04a90011bbf06c437f8ddea00330bc02f8fff98ae04d460c4ffb998e3fec5fe805f1ffb04b460c4ffb80be331c6174ff9803e00540844cc7998e04cc09c8cac998f331c0978d1a9fef081c3a0811e8cef029c04a86769feb028c04a81aa9fe73b2c26748898aba22227f8c6d11fd921b643b81a310d93fbe099813919653ea67d48e769fdb181c7f64f3d9e7a0c3a7f6c023002a180c2ff840f014e025426780631b4631546ce84371fd721cc2ae88769fd317fc207487f814e025443f4fe784fa2092384c70904053f961bd836e9fc70f6c21a84189fc306dc7efc28b04053a4e2588e930f953f7625484289fb71afc37847c388c2191c3ed87c29fb305ec06e811e9faf031c04244dd89ba3f561fb869e9fa70a0c1034fd182fe047a7e7c1a31f9b3c943674fc98ad23f227e5c94b0ab2156c498494b95c215844a54fc98d562b542b0893e8eff1fb43bf4f4b86ee3d2a46bc8d701fa040449548d791ae03fc4ea4fc78e02))) (q (ReplayFast.packedGroup 6 0x34ac731872f1fc1011602f801500fe20bc0078023087a10ec6a4858b007b04e4691402380be308c21c8c2110c6017c611858b004304ec607401580be01fc41780a3012a0054010803d004606ac6074023886210dc01180a7012a3fcc21d805f014602540d58d20807b003c09c807f00be008400a800f007a3084446816f108100f602f8b291131008600a807f114e20bc0078431014e0254030805f00aa3fd401083f9086e01143dd8c13181e0d04267822310fe198c60b8c25018209f424b85cf007a0f9423a8c0d183e05d4325403d80be01846098223182e09f460783410dbe01545f1848712b240246064021914e00547fa805f00fe20bc00780a500c2015401080d71826303c1a08c1b0226308423e847317c6307c01e816d09260f8444187270e8e1ea422f84610a96182c7828c0d01b205d44ac814f05060d641248c14822701fc02f800f111a044c5f183e5181a058442041139142003a06bcff500be03dc21d8303006e017c21880a7012a01842678bf10cc6035c23e81391a2e321c11182210166346468a825304fa394c73140d780be2fc409c8d1c8047017c0d98b6e802b161403f882f0862035c439807f086220bc06b81b3001e161c3708015070220c200ac07f022610c441780d700be3084453800f0446305c0308c13044230440db8043018a008c00a831f17c6094c2078e630b6e0d96395875503c90d06052805f004201b4034806b182a2f8c606825f06ca0902089c431105e01fc06b805f114e003c07b80370876044c181cfef1a41044e368805f00c234bc0d982210b1e34a40db82231a6e02f413e8b610c661714304847f0b963244101872f1cc5035e02f87bb086e10ec6a0407f914a21b44538c3b0b0a003c453886d00fe04b461d8589105101fe007812d0862229c43681b300fe1b4405180950a92163c439811280ff229c06b882f001e018402a812f185630dc23e822317ca30b401e8f9300fd035e007812d086221b44538deb060620bc43688a7001e162406b411390a61b8206bc43b01ae010c60540d788762f9423c8c3507c201bc23f8061185610c40d986d1044630b413e80c5091e035c02a83410b8e30a40db870b022611de3ad8200868301bc0308c2b044630b413e80c50af60d043318701096a1b843e48221180d0d060308c2b00aa18242e58221186230a2181c86d001e0c0c453407f981606dc13e8e6300fe1cac08b8340860701e421881b3004600542078c3318761b442e185450b0e11dc27e85010d3e0c0c4184c3b886237aa619c4ad086221cc2424c31836e39ea60ec5850a9615e2605c2211851301e03080550f7e1c2c230860b180e302c0dd81b91875302e0308c47036e30f2603c0a50042097c1214c0584561db47cb4c0386323d325fbc4e50d3d2296097800e90db003c097800f02622fda431c86d10c6149c29688a497ef229c00780a3012a04b461c8bf70351300634a869d0685229e00788a7180204bc0988c569803229c417805f183210f469f48a7914e003c07b85891ff5229e00780f71fea3fea43bc75703c91e8e3d186ce905f21dc007882f025e018c02f813d1a8921de43b88a696c31b841e28b6097ff0aac1dc4bf7869e20c25f8c58d1fe92d8605180950351229e00788a701ee347c41748a7801e04e4417488d8af62232451c55302b5228644688a087cb028c04a801f002a0f9404248a182da210244cc431014e02547f9487585160a0c6c6482f80c6003c02f8c1d10ea20ba441c16d1105224e03681bb0e15220e05a807c90eb018c43a8c6310ef02543ce487580c6017c0988c1c90c7220c299889290a70f140d4482f825a30ca414c063186230dc2198c3284c7098c738826110511eee02f8c1b086630823dcc81f0d9d0f2e18c881c87870f2c1e147118e2212d23bbc1b7040119de1148dbc8ba3174462984431b35174621e843518a1173621d8d108b7b10ec6d54583888a368a279cbd508822f32278c1bb1049111e0ed83011f5e1702209c2831cb90f961bd815887c71d4c3bb407f84fa06dc129807e863f025400a808480ff1d6403f84130e5639a410141bf8d5a06f67148e1e8367008c00a86a3081d003e7fc800e81c3220c2b08840801f038400780631806017c65780a3012a04cc0d58cc881c3003c0318c0301c2342c2228d0d00be32bc2c4813319910386031800f1806017c65780e10b0a04dc68640e18b06003c2568431014e025443688a5099e17f42fb88a111460384296888281c321b445286a90d92207c3dd844707fe220a007c00f086e160c21880e1037a19dc053809500c2133c43f81b319fe33742e785f7114506f621d80a3012a018402f8cb319f6338c0998ccd03620ef41a48d01063a218a070c00f087a10ec02f80e11a2216247f78ccc81c3017c2c2858b196a04cc667400f97fa003c070886d0a76302421c8435037e301c0de8c0081c3160c0078bfd01c210e421a8c07180206fc0de8539114906f621880550ac621dc2398ddf17e630145fa847d1e0a01bc2498be11d6a2fc2070c5690f71003e218800f10da21d42a38c08801f01845fb805f17de2ff443b8bf302ee04d46048585180e3414247843301861b44007841509e213cc0de81bf01c201a40378be108f230120dfc06117ee09f41118bfa837b30245fe86d100c22fdc0db81bf01be2fd43f188170b8e) (q (ReplayFast.packedGroup 6 0x14c429b8ab0958f2b1c7318aec95033f545404ff58d8a137c177869e9fe71a7419d451f8a56147a074c0e701d21a7a7f7c09b015606c27f1c2ef06753f7e16d82d913e921ce0dd8872951f2a3c2978fde951f29cc2918a6895032a3c5404fd58a623f52760c5311d813f7e28d8a6a9fab14945394ec18a4a2b2a55fcec10a5e146c55f4fd395fe146c5874a8f8a362a3a7c7cf8f09093f3e298853913093ef6298852513153ec6534852114e53b0656b85231571268e4cc851b13452a2e7608510940f281c08d8a8a9f5f37b42414f9b87ce10aa7c9c5970c1d3e4608d8d3e914b18fc45242ff82020bfa4d9c9b303b627c27c7c4a31cc934561d38d1506d93e0e26484bd015d1a0634085ba8f731ee42dd4c6786921c0c6334f7f8a3a14a44c54f799f7a205a7b9c1e903e200c27a6c63309111ee63f387b89e7f07c418a4c0584f63012454c6ad115137263648dc91f4533c61758cf10e113cee3f587e50f4e20141da8e550cd13cbe4d28559131d3cae10b833e9e1b0b6408082fc9e0f16544084f0583a20c3a771c5570aba263276fc5970c2136de2ae8db69d2715747494ecd985a3ebc7d14eb583b63f02406c80d0cd93a7e25587449d27155c56d44c5894a0fd423844bb89761312741c3a70e8a0a6c2804e7b8092043228fc5350a3e2ab255dc52f0a362aea6a3c6ab1a8d332e6658ae89cc714d455c4e5d8d761bc272ac63d070a1d123c8c45d0f21394e22e83f90901392e155866890071f344014d178736345a70ac81f0fe61752706c1a307713806723870c9bbf0aac38a4dcf9efe1b2a444c6a90b3a222470b4dcd8d5a1aa450c4db78aae2aba563c52b0a5e2b1a6d4c63f0b3a17526cdc2d90d5a0c826b1c4670901352e0388077012602847cd4d478b3a18fc65c4d4385e20db228acd430a2a14dc02a8ad69a87352c6a38d429a972b3457685211561351e28c852d1575350e5638517161135062d581eb0b9134de2ce863f0c2134be1b7837100ea0bc2694c07300ea0dc2691c4ab1bc93486292853915750bc617882f30061347e35686ab13fd345e1b8836f00ea1a5c68b4d1d87360f4260fcc1f090d346626b8a209a2f1be41cd8e1506e2345614d86f09a1f1aac3568a209a171b5c3784d0986da1ec434f46318d4618c47714d078952109a682c2eb074a0dba680c2eb074a0db267fccff0aba157c4974cff95d215844a94cf58556076c76646818d023cfa665c55f19950af615e82248b5f1b0c2d7869e99e304ec1b642118d321a541084ceb99c616ea484c9070aae2422108c2110be1339e34d836c99c737243644ce18ab6274238ac7150d95337e53a855b1205336e571855b1265336656d855b12550dd6175837499ab33542ad85571251335656c855f124d33467c18fc2999b15844854cc58ac233123eec1010fb9332e2ab8948962b15642ae8b149993014c20748a985b222a2614c20f185133162ae85591285330e35c834b067532e620a8521197133062ae88ea997332e43664cbb8f9a205a65cc81f0fe6174a65bc1db0b2a32ce7d88c2c995f16543548dca99530b64358870e9923157c5764c8790321e0417d86851b95319e16783ce988f157c4e94c3b8d860cfa61bc55d12ad30d62ae89088fff157446a42d185a21ffa619c6a90d9530c60ed8c2d85b20bea1fac3f51fa930ae1bb82eb07320dba614c6c30e1130960f7826e98431af434f48a386fe228a3eec7dd0d99307e23884990911306e0ce890a982b0d2419c4c1386fe229a608c3871ef1131626280ae98173a0c36443f787ee11c2603c2b90cf9008e2ce86a900452f96252829b049200bc23844b58d5212d46d04ac58a5214b45624be3867a2dbe0c480eb02b52d8606784ce89bb137423847a38f460ee23eec7dd10311cc6062873092b3131c73248a78d423b7a452c4150ba5228e1608276914310242e441f7881a07dc2e4452783920a5c124410f81ca043a28ac5270a52145455f4899830206ba449c2c304ed223634382fc910702fc74947c3892a1f0a43fc5371f9d21ce0be8dce90db038c72a407b816e01ea431c18d1e0d205605e8814863f1aac18f40a78c5e029a429c03f1cc5210602d8892906300e47c8482f817201f2409c2931f1d202e2498812850f0a1c40540c9831a228a052c0c9014920a60c181249037061c74f47fb869e3cea3eac0b30ff51f261bb8e008b0f1be42c3450185ca14023ddc62b1e5d1ade37e86b68aa306342a847b18c3238323a2c6f30e891eb614b8dcc8f5717dc30284288f53173c1f2474780d601b4790472f89560a6c0574727894e13fc787470985d60cea2e2c39b0de1161e1cf8fda8a030de41b644fd803200b420744b590361b3223fc66d1ef61b3a22fc2e506f20dba201c4a50536186c33043e59e1a1c221a0c1bb1fa50c7e28c84d309f10c0e0db8289040109760c6811083670f9c767414f8bbe3f7209dc1c90f55044e0c180c70351035e31685b108da187a053c23904dd029612e80a3809a021203fc43f008202e424783db00fe3f8c3d88e590f5a1f2c201852b096101fe21f80410172146c28f84031e5612c202ac51b0a3e149457640458d5216543ea86ca8047222436540158b9e3f7a007c06100be10c4007882f114e01fc00a8023087a00dc21b843b1a62350c6a4847d0446324c69c80b3008a21fc6a585cf0442) (ReplayFast.packedGroup 6 0x58a617cd5f185e04dc68d4ca78b2a1762646c137027a04fc6534c89991209441268c8c991332241278d26936341644d850c1a18222dc08088b0a18303f407f8966a1431e7c2594fa191be2c9a2c6c58d0a913c6e02690a09b6f24b408088d89b3703c40ac4d4b9a96249429789169a97148c28d891499f73cdc0854cef9b6e2b02669c0511bf532a61c28d9a910f37043c98dbc908701c403a8fa0907320e42b0855f1f56221a41cc8390aba3eac4214c4d99f6334c6778ce9018a1d9a61fc3771acd30f631d8f2897d7135c6544be98c6e352c204902897cf2fa461e8be7049a2faa61ec24f04a230fa455c7031e6d130e261840e91170dfc78d486980ea01cc1bc888a90af215c455822910d12fa65f48c3d04a6313285fc07700e213042424ef59e823bd424250bd805e00b417a48fda17a23f42ae88f6a17b157c2b08a4ea17700b4270906fa0de1552481ca770abe240a671cce31f8530de61b8932a173157c2ae892a9a5f2a442ad855911ed2a4647d856114992426484855f0ab62a4211ac37b1a5e08d46a14d2f8062055c69750b780ea01dc76950b5870207b413742df85be03ec17e49f18d421a944f8810115fd42ce21d8b92a16317c4304509f817e02f45d94e298d5a38a461642fb8d0a0bea4f0c0c5055d237e4f088df213e14dc85980fd216142ce35290b29c7b38f42dc48df8d421a94298810101fe237a859c56913a542c62b48928a15f076c7f649e18d4a2784298892501fa273a856c21b079d42ae2218445179d2ede145827d176d42a60db90a784fa080a852c2211669278635086a513c1428e8518bcd087a2ce2851c43508862cea4f0c9e10d422b5c08189409e4b1ab479250a18d4639b284fc6a10d4a277407e8932a13b24cc08088de9d531b6c7545035820227824f7c10113dd3a7e36183429b9f167431f8dce8e8b0d441cd8e9f0e8a0ddc37c903486d70dac2a88d08a06b40d466a509b854a347284cc2ab1e75425e27f8deea12b1be41bf839f1e35097612e8554a1270aac33483b51f7718f47dd4d6d83b61a02621cc43087a35b2848c6570b0d36462208d90a06712ac819508f8956128c7854c9d831a327216ec2dd05f942360bd8175181d374e1d9827f1ba5422e7708744a1073f142968ce29a9f18bc11c837106da1a6c07880c90c4932568418d4f192942262488ea2a10f1d6c39488529de30d1c7785085898e1202737c075053639ba841c16d19292c36586851b15f1420614482049fe71a547f947a9892e1ea2059c0b300cd41f625586609fff0a6c1244f7b893610b264bd06d073a3f6a64acc9702c232526a7c1671a9d19b67bd866c86cb00fc129836510a532ae7ff813f026634fa60bcc17027e32aa60bd07d182d41fe3a48150a0fb04d4627507b81d2041a83cc1cb048141de2e3905ca0eb072c7044e8b9d160aba839c3e10926106a838c2e106bd41be0c68158a0db06440944767837209343b34e3380da09ec1268e32a0d7172c0db8202a0d31bf42c8418981d60622833c4a107de10ba832cf170836002e005882580222092822c62b2089418e02c805b06493afe31a8ebea0c3038c0934c87831e04a2340cc870cfe1a02643cc870d95357605e8d5d00cd417e26d870aa0bb014c0fc505b86f20c524d8c9990a5626c282cc5370a62263a4d1cfbd1345229e31688a6a0a70df4829451189be144282bc1d91ce941561a28e22a0a70d147784d1d8b2e1f9c3fa8d1d0b75414654d855d14f13a8e0628ea29d2b015c74a504f84b61b82826c5e51dd9412e03a8297015d412624983e10831411e06c817502a107361228241039a187a822c5a70c41410e3268620a07f02f403341ff83fe1752070d03f01c141060818e1ea07f15742af8834a07b1e547904f7b9ef61b2a81dc2db0e1d3d767ae8066a0371bd47ed432185c20e1c1904d1d9dbe0744113826e92b318cc4ac42638db6098a66ac6f91a3933166628cd483ef18ec0fb4be58c362f92053c37b014d214e05b88529b4f18b46d34f0986f2406a414c0e31051192e037864a9d3705e47844e5785063a6a163c5cf1f2a395c10242b7858e0adc0574f4587023d1232fc6bb0cbe1bc281cc3810dc139be0678e6ea06f1bc414d8d1506e203c40ad489785563cec44b4f27834e40c2792cf250d9523c679388f09c5b0b6c07e8e2c9e4f158450d46538ca63c9a81ac3cf20670a547c6503187460e84057502f834e0f4a68ec3771a3940b667e8c57025e34fa6accd5919ae04b4695502b8c421eb42f8502980e201dc2435027867a08541a150258d2a1a5c07a5023993e1552810c69b0d260cf280fc5ab03d6405e10581ce8bdf17bc34f410d80a204327fec2ef02bd3ec6197869e9b0f3ec428c852d14d5331e6638c2f1ffa2ff23bfc77f0c2135a612683b49acf01cc03a8372993f01dc80b4c9d83260dba64ccc991b0e327c1288d689933326412682531939326664c824f1acd4076147824083130624092482f808220ba80dc2e5062140660c480eb0245405e1f48030807b00f465acccf181204cc65a403d987200f46114c39825a04bc61c4d199a3228aa80ac4bf0cf9404e14c8248a01f0cfc19d818f0249402e2538428a01311ac2404d218a6e3482801c33f1ff703bc34f4ff99b1e35ac1268d8a8c9f189432782409fab0b9c17480309cc70bb4177803095db)))) (q (q (ReplayFast.packedGroup 6 0x1ccc87a8c81015a00b42288428885f03ac6358091065631d41498c79051e31cc1ad829118e206ec19480ad04f203540168e5f0e9208bc0a9860b0c1a108e2a5847118fd0cae1958c7101d631ac048829d18f20a5c639835b0132405421183b1076606a463644239fb21d9c7ca441b8f663a542e5803b21e50cae016832b0922125c6408c7d0a1a438a195cfd917c20ca402d80eb18d601ac13c8e5b012202b40169015065631f42e7841b103a10f418c8e3919050cae286842f084e172c21887b286530244056809901d631ac07780ed04f200b400f8025202a021c0ba817d18da31e46f48813053a32145f08c7518e20ca463e87a921a610c421e90e91902133c64185031cce19e464b4329968a0ca2048c0ef01da00b45a2832b012231f4194c50d0bb610ba048c423190a009400f9015065602bc058809118f20ca463880eb18d609e42e78497100231b40ba8498900302c47ba8619a1b61ea45f0449980d6207483283192195108e04890fa8797129c63e432b86562f8405e85348657024463c83cb18ee0cac86343cb89160ca4638805b01d631ac03582790e72396c71d8e59095632141e584a1093231f464085cf21aa20045f043cb81d631ac035827909160ca4638805b0956321472d8e5918fe129c24e8c7d1902173c74b8be081230f2c25580911c8e0f2c41280eb18d60e141948c7101de03b40158b450846172c2f38c7d0ef61864639477b82fa09e406a802d03760d6c278841302a6124c3ad854b18fe397c238860b045d186636086191d9d108e012801f202a02bc0488e47079620940758c6b02fa0e141948c7101de03b406a802d00561dec4398c7f1d461b046f68c730a96108a439c02d079620940758c6b02fa0ca463880ed01de009400f9015015e1dec0488e47070a035401588730d8231cc1ad854d02a521ce02d8b450c161bac34f861910e53a8e02d860b0c3621ce4398c728ef72d143988c7d091e32043bd849318fd1dee26590ec8e6314343984091879620940758c6b02fa0ca4638805b00d603bc0768279168a02443bd848f091a31f463f850d0bce419a3bdc02d01da03bc1e580eb18d605f40358279065231c402d88250122009400f9015091602bc3bd875f070a00ac5a28c811eea3acc6368c7507660acc3318ea318fa124c63f90ed0b96104c639861b0d8143b63308fe58c2e3b3e375869e9d472d142f390ed1fb9209600f8025202a02c487a80af093e32021e5c01f004a40541e58741816243d4057849d19010f2e64280eb18d605f41948c7100b601ac13c87411bfe396c72c83cb09da143463e85cf104a107a1e5cdff005a3bbc63e906d065231c42e780eb18d601ac13c817d079537fe07680eb092e125463e8c7f1bfe419a3a0c6bb0b9632140758c6b02fa0e141948c7101de03b413c802b168a1a7c2d686c118e613c407680eb005a007c01290150922125c6408c7d097637fc76746c184923f941214329865a0ca22f5cbe10bbb086c751432981de03b40158213168a405409486c10bba1a7a13cc2790bd6321401590f9065217841094329a1f21d0463a827f065117ae2f590f88bdf18b478545e98bd217ba87dc6ef18f143e6638828918f20a2c86245af89563212108c2ed042216ba7d8c2ef01de3ec27a8c5df1ea143de71d8340a02b40545f050f5817e2f82879ceed18f53b6e2198eda86070c7418146758cea133a80ac191030e31a47fbc13318d93f6605e8be086530ca463c4f638a0a151271ac4970922125463e8c8118fe113c84b4dfd88b238d22f5c2810bd51d0610c8c768e6312a42174647891a0f7423045eb843631d229acc75084b088c63b442386b6054a103cc850cca124406285cb04f202b42768423084a31a402c817f000e31c414b85eb18e63e5c3ed86470c1a31fc7b184ff0a69001e0bf8059063a001c72d8e4d1cd200341034007800e00247fb45f5853a435c6384425884a405229ac2271bfa3214276850d0ac631a42e5855318d61c4463a8c8300da09e404c85351902376c2fa8ac68e2309e4148829318e231e40dd831d0e8114d60bd80590cca031439885350e211d0610387411fb11cc633287309bfb321424b849518fa31fc6fe85ad1ec137f62b78dfc9ff703b47fd50f1826643be0918c68a1db32047ba844f18da2f84875c13f19053e5663b821518dd388e7ca8e2321a231fa874c43b087a32042c28c82a1cf05e413f87bc9c7f38fc10250e5891e12342488c7d18fe32142ef9066a1c711447674f5b87d63d6a870c1910249437e7ba8be121b600e486ec0bf00cd436e21d8be0a1b30934158432d865a31da194c32918ed13c603684f0a1af434c5f0441b8b9e125c72c8e69083643560088014a1a70314145843b0f5143462398c7a9def00040048ef6a19f431c63b4ea398ea0a04062843b0f5231c4751821518ed3a8e63a843b091e0314637803900ce1c943cf8ea2a19b087463b50cb831e04a4864c50317c210f464150c782e6431c6368ec301d604a4635817d1ede31e2863c175203231aa862c6ef1909430e00a8c7ca02b14342134e238b9e0f6c24b841e9b6b11340a74cf18dea02bc329901498cb1afc37a83a506f21bc43268cf098bf319462f843b1b693196219843718c92b1e5638aed8a722bb2693c30f1c46013c0844cbb8a6214dc5724c95986632ec6534163992a) (q (ReplayFast.packedGroup 6 0x9f47ec80570b963bdc3de84910bbe32120a7c43d088631f46e88c7a80c3169c2e44033884a31d463b803318da2f84875803300c103ce0378c7e8123177c776814f0cc218241f9862b0b91018600583291d0e31a2019c11f1906033c7ec8673093e02440198c730e3a1d940798c71053e018208fc0cf0ce6127c6fe403397c2127c0058b450a26047c0338f77006600ec01c8ec318f631bc197832708aa171c76b411f888610f463d8c7d0bbe3bb2079c00b202a39142098ea10b960c647618c69063a31e415083bd0cc2182c72b409197c2033c24f901500ea0a6c7378eb717e23dda030d01500c2178482582170cc231cc637860b1ead007e1f38db4802b057c635400b968a00b42118c7d002a31ac07880f30016122c24b8493190a31fc2a98fe508e1002e0488c69003e009480a811f0016321425580af0362108c63e90db001632145f0809118d209e402c8205023e1cc40a984a50e69002e08f801f002a31ac0058c751d7232042118c7d043231c439882790c31002e2118c7d043231c42e7811f0e6208140488c6904f2007c012800b02ee31b47588be121a6320208fc205043231c42118c7d012231a413c811f068232142e7800718f20a4c14c8c7518e617d42098c810ec61edc711411f815a081410c8c71084631f40488c6901aa021c87a8fd9190231d42178295051e047c6428c730e86173c87b4341840a0864638809118d209e406a82a1053631e4639817f063a3a42102c21918e2108c63e809118d2405427684ef1906081487a8fd90e62320463a80ad0b0a10bc14a828f0af2321463985cf068232c42324205884631f40488c6909de320c10c8c71002a31ac00f8025040a05dc0bf8c6d18f216243778be1190a12647588c8121a631d47c683c11fdd12662c4809907422262102c09118d2046c1028c790b5e4312102c42318fa0244634821918e2016413c831d040a16bc64281531cb61c8473485dd082a12645f045dd84f2086440e8c708b5f0864638842318fa09e42e7881d084631f410c8c710b9e18f400a8c6b005a01b4037884518e631fc251855308e2187442d4205843231c400a8c6b084631f401680ad040a01b40378c7318fe0a6c2a98471190a18742e7885b1089081610c8c71012231a402c82791cb639a41028c8505363a846394205884631f413c85cf040908660488c6904320ca2232c01518d6108c63e854b0aa6202c63f421997c2086404880990f3a3dda10cc01518d603cc078809118d209e406a802b168a1cc410c8465190a17a40a9821306323934252c17f21f511962328be10846177463e421988ca108c63e82190bd6321210cc09118d2046423284ad0e62005463580f301e2108c63e805904f2007c012802b202a2d142f481530956084c3de80af0e3a1bbc35f9027067a31bc10c90df01a511960488c69003e00946408eb106510e4e0998be0865743346384153802a31ac016802b00da01bc639815318fd0a1e2e7800a82a7129430d824902ae11c2005cf170016107a00ac15318f200548624153850e31d48668c71012231a418e8152850f0054642809118d2007c0129015052a0cac00a85ae82a7054c7ec8015190a4334638809118d205ec035842318fa016413c802b202a0a1c3998739101e1d2c1c987bf0f3213b42778c7306b2320c25582490c16186c63f83e108ca152c2bc8589072a0ecc6364287884631f40488c69003e009480a848b091e02bc0d8cf750651054e7ec8015190a4334638809118d205ec2118c7d04f2035401680ad05420a6c63c8c73063a0d6c0d8874b02a6124c2a58c7f0cba11c200ad0cd18e20244634817b084631f413c85cf092e00541438c751fb21d0418e867918f10a1e00a80ad084631f48668c710b9e0244634817b01aa4054147829318e631e4388835b063a13b427782870e82320c3ad90f50e92320460e8152802b1cc42118c7d092e433463885cf012231a40bd806b00b209e439c873b1c761edc3a080150022046c20f4741884631f424b809118d205ec13c806b219a31c42e7881c8e63007c01290150e810e4e2118c7d012231a4035817b01aa09e472684ef1906016439c87991d361cc41c9474b884631f40488c6900d605ec06a82791c9a13bc64180590e721e641ad8ec91d361cc61d8876b18d919e6149829918ea31cc7ec84f08bcf31e47b28c72885f0244634801f004a405477080d118f23a9418e8c708847129c0168423084e10bc5f044998932019a2edd03f0933000c100442f81220a42211c09117c2114c7bb432b815e0334194cff717c10a4627f8f7683631d2c73481bb01d70c741004091805a0a44642832b01221cc463e409181220a44642829f18e20ca414d8c7301320a5463a82a118f23a8463b831901d631ac1ad8fd9202a04a41108c6f0ece0ec41d98569036231b2194c0910522321414f8c7100b603ac63582a118f20a6c639835b03760a5463a8fd9065202b4035827901aa00b43ad8e691cbe1d2472d822f02a6124c3058422865702441488c85053e31c414d8c7303760a5463a8fd9054231e405680eb18d603bc0768279168a172c2f38c7d0ef61d84101429181220cac63a828f052231cc638842f0eb612642e58412893310bc3ad8091065631d41488c71051e31cc0dd90c301220cac63a829118e2016c19480eb18d601ac13c842f1bfe) (ReplayFast.packedGroup 6 0x2e1108c76801301b4035800918e631ac601820080030044634800517c2000463a80cd1fed000600280b117c2015c0088c6918f205fc0318e5b1cd21cfc3de871d0002026c0468c7b001631c418e881d0bb603ac02f85cb00ca00341948fd118fa13b474e400b800200446348c7902fe2f8402b80050162018c3de871d011a31ec005901521e231b463b8215002a31ba046c00517c2002c80a80331eea0a82031c06b18d601bc63f800b01910006000832a802b001404d801480bf004463481b10009005686f904d18f9000618c801118d231e40bf80050162026c5f08f77026631b47ba80cd18ea005402f8c7b1e1e31f421d842500020024779903e80bf00ec01984411d2a1c740048e45040100565f08005002231a40998c6d1eee07ec63c817f0162002c80a84ed0d8a203c1a18c6b05d6057c27f8be1000a3dd40088c69016231f421d84250aa603ca008c00500220334636820517c204fc0464011840a053463a801518e209f410284ed00c61c743d78e45012a081c02f820300221072103c20509da018c38e87af012a31d400a8c7104fa0014722800b1902034c24784190022080418c8ec2812b4324102408d8a06320a031c00b202a048c5f08205000a02c404a809300162d1436285090a06320c21e821900ce31bc01d82c7038e3d6c63d4015801640541968122801f14742948a72800b001463e84a7011a0054640800518fa018c8668c710a6a2f8480a800f18d205fc0bd817718f231ac6368f6500e637a46398c850cca045c7bb88150b1209c2102c00b202a04920a7c3e7084d05362868c7c811b0054640808d000a31f40318535219a31c413e8be11fb2002c80a814f18e6053463d803b088200cc74a871d00de00247228c7f0402128418c8f65064e31e20a6c14f18e601d400a8c81011a001463e80630a6a4334638827d17c23f6402b901507ce053472d806f18fe12847b280af18f20a6c10285cb040e3bdc2188dee840b001463e806f18fe1284776414d829e31cc03a80151902001463e80630a6a40540a6820508523d94057842718f20a6c1034205800a0f2a0a7c015190202340028c7d0a6a4334638827d17c23f6402b806d09e23e5c72d85cb0fb61c840198c7b07ce05347a08fdd18fe321430686650c9105365f08535219a31c400a8c810e4200cc63d800518fa10c42258204806700ec22090dc802b00cc0028c7d0936018c8668c71202a0a1c0a7828f1eca31cc00a87c11cd2045c7504015850e001463e849b002a172c21483d904f231fc642901500c6053c1478f6518e618340468460802b09e463f8c85000a31f424d901500c60a1c0a7828f1eca31cc30690cd18e206ec046853504fa002c209875b1cbe1efc117835908c6152c0a68014829f09e463f806f000a31f424d808d00c614d48668c7104fa3f6480a814f09e20f942f3414f8a6a4334638827d1fb209e463f806f17c2015c046873b0f8a321478a8775000a31f424d841b050e40542e584291ef6053c1ec8c830a0a31a409982b318d90f960468535219a31c413e8fd90016405440e8319064f0c74877428f98f205fc0bc8c6918da3b543288ddc850f00142288c7c84f3001463e8279000a31f42e58451050e31e40028c7d1bde023429a8fd9219a31c413e84ed000e0a3a163c00b202a048c1938c76850f001463e849b00c62f8429a90cd18e240547b28c7308a23d042e58473082631ec722803b0e3a40fc2219097190509e62288f40811b2f840078f771c6a32140028c7d0e4e13fc63d808d1902113c0a9c5df1f0d02365f0803b011a001463e8535219a31c4246844121ba31fc38e815320cd003e0028c7d001640542868124800b002c80a8005011a003a002d0cd18e20014640805f0a6a09f45f08fd9001640541f2843d19060a1c18c82791f3e31a213cc279050e0fcc63c8be10a6a4334638827d000a320402f8fd907ca40540bb8c6d18ee43a480641178632002c80a811721dd0a1e13c800519022f8429a8fd9219a31c413e805f006632141f2843718f60a1c1638f5e850f002c80a84ed0232108a13cc00b202a003e007827909da049202fc5cf00bd09e6143849304f231fa143c005190214d48668c7104fa3f64143805e84f300146408be104f210dc8684279800a320429a90cd18e209f45f08fd90f52017a007c0051902003c02fc0331909003e02f85cb17c214d48668c71000a320413e8fd9202a1ea424b8431087a003c2788c8318e6161424e8ddb1eca194202fcc690a6a4334638827d1fb2017c64285cf092e0a1c422811b1039017e0028033190100162088535219a31c413e8be11fb2405486982790876123c64283e50b9600146398075053602bc02f8c69094a1094037882d18fe1814201442580ae396c74a87351cd2000c08d8200800b43346388be10a6a434c64290fb219a31c40dd806d091e2f8421d853504fa3f6402b800b202a001472d87351cd213b4100831d084704946344005891e2f8421d8535219a31c413e800b202a05fc63483f304021d8c722871d207e001409284ed1df10fce0bf8c690632433a159c2811cce0ec4159863f08c10d0613d90d8865310ec86e42a1a1e231b2149c1b7007243740f287570e450a3e2868c6884f331f463884ab21ae321210cc0390162019a102c27d001640543908e690bb63ddc18c812282a7))) (q (q (ReplayFast.packedGroup 6 0x391438e903e9b6b0a9c6d14db184420022607c6bd0a8904c6607813117e535a61c38d691b7936be292819b0655368e354863f1015353e31d82769a6715a46624d258dee397268bc1091e1102ee05d80bd1815340e2ca84d30d5e0ffc71e4cf9895a19b2676c6350191333e2ca8e1490b716b432b885a99870ddc1cd8d290cfd32fe81885f49963085c85841478342302c05e8146995739541da499d9efe267428c898e81eb1a3c34880f4994f1b5436e83d696432c845628aea992f0dec1b64c8b991615e264ac6f70cbd138e34f84e189c613840184c919b5a19946c742078c76081a645c6f70de112de2488665096d32260c38590821b20ac08685c8990b1b2c40c87f71016093430847678d5218fc6198c83195e202c40f87670e2e03143334c838d52373a63ac5a718e932062928fb68507133433e422d83760a0c1164c2788963d02606d08d184e05dc6064c7f87023efa397c0750e5d0d9e0c583671b3531f604b80ab099d28a61cd837706d9287e19986d28a37287c28d85311451287e5088525143d31ee06884ce868b0e7c1a285f498f31214051c0a3090131de847857898eb07bc0464c739266017c2ac8567129916ce11b85b3202d31c61d5865e98df0fc42f84c6d8abe27a2134c25f04d23d6423c8eea98d70f9c2ba842898d3253c2ad8b1098c3195c7854c5f831a057262ec56918b715bc6624c478a6214e448a4bef826a2fba61cc07104d930de2ac894c820f009408347dfa0161f7a32cc6591e150a3e2ac828e986b014c74244f1999e32fc6818cd719da13c46794c2f91a6156446749dda13a03fc07e89dc984b1aa464a4c1d870e41c23ffc5610ffd306662388ce9207240c2b08c34980711342e44a9f8436149c136428585120a146ba482d905a2a7c0cd895297fb36ec109829f20892fee32b8f6097f302ac05680a105e2398c1d7446b88d642ea5fac37b1a9d1d16434874497e31aa4653449f81a2127a5f2c48f1db50fce37a83f297c718cc8424be186924252164c2c91d7d02ce01a80b2968b05848234b138c52410a56cc0711d512b061d39036957f0bbc801464f8c52193a55dc6ab197129d605b8f5490db006443649d9826230e248cc73f157d243e1bb8d16836737bc0d98484809f013c71048db80b205fc39c48998536186c78f414d829a317c21e8439086a31720a6c14d1132110c21f8c60913336bc2228c5a829b05346d84873a00e368a187c6ff061d20b60ce81a3121d20961c38812903b0d242fa432b82360caa40ac39f079d204e1708e1c901f1afc68282eb074a2f8a405cf7d0d951ebe21987ae9003083c60a41198232045472147db8a4a3e423e2c04d1fad1ef646d856113b11ece1d58fda8f5f16542e9477b81023e3a0a6c14d1b711dd631c837f058230920acc69d05d60bb40ac90228ceb33e40a3449f893e19d23b5c2eb01e23c023b2c571015d1d862b88573015d1d2e35f900e8e9303b417a425d88de097427181090e8701440248da68e831c1479b473f8a7214942988aac8a3f147c55d8ab10a462b3239dc051081d01e603c8c8919151cd61a3810a847f08fc0e747339ab634b40998c488e630894369c29d04250c3e1be8351061e1a5c36947118abe22da33fc39b0be9018631580608cf30b8440842fb83b61f943c082fb0b75194603186991e61192602c80570289187628181888c330b341eb45b58a0641b200dc8270b6a383c00d81068beb1be41e883cf0bd740cc37842a189460a82005c495001517a60288827081d01e603c8c891a4a094c69943f187e2109a2f3c01b005604222eec29d1dc9176e04c8efc8b5f014476b45539b6e03fc07e89d68a6b013476b452b97f22fec1268bf489e303041d9835b0ecd128621b84a0894b0ca42478ff089433aac8244499845234da245c6111f4e0d72232c3531e89118e35e86f50de111863169010889f1a2c6e3442f805e0904123829b01ad10962378ee88847064c328441d8c5e08e41bd8274883718cc79c43f38c9a1bc21f2c38703363c921ecc3811faa0c521e5c6a9065a2c4c2fd8ac10a720cb43548b130be62c442fd8ac10cfe1b3c40c87e50b720ffc56c439383363f32196c6ab0ad224d42b08aca86571b3c0a0871910410c9e31d80c8858f0e040f68ef0856718ec136827706f62f9424242a187d211c2148ca75051f15844834287955e09e62b0891884e309c407f810111b909c649880fd13b50866102892701fa2742102c0ff0202234a02ac055040a14c429b8acc842b01dc2518f8a840b01541028b08840f1304244420580aa14ac56b41b185d63ff20afd02d02be32b409e8c1882bf04dc0988bfc829b317c2208c62822f1bfc8568cc281e703446ed40eb995630ba064c6a52071025631f8666811b18e42e4406d8c7a4112035c74d02a1019631782390c49018e2378eea80bf30dc2b08c90802b1b5c2408e49090d0046072815a801b0df482a400b87ba3db2002cac719f900061958c77000209f41118c74800300440028be10002002c63e800d1eea0a44872400d98da00441c98c68801700446348005091e06c2004c2e520b50006195801118d2002c63781b7001a1c74722820118ee000400280b117c2015c099811718da1ef41de8008801b002c6378be1007200040088c69000a026c7bb813318ee31b47ba8033065231ec63e8f6f1e1d) (ReplayFast.packedGroup 6 0x22d637b832d12e63dcc36448718d5a1b2440c87f7102e22d47ac85971b92338c78e840110e2156c48288f509ae19e2438c6ad1506291c43882e10cf2136c2d147f18d5a1b2441187a7102e1e2c40c87950fe23dcc4c148b58d5a1b2440b878b10321e547af8f73116a156c4c04f7390461e9c40f87172125332e17286a51dae16bc0f88008962b172c0bd49759166157c4ba4b018a26164402a4a959602209454a45019dc6140458a82291ee514066658229149a155c527445f88d633121b5c6bb06f21a94280845f06d61bc2755c3a9074e3aaa7b6c11b15a5256e4b7856111651fc63568f5f110e0e1c19087f1076919de4ad867682f73304662890311fa1ab42a5838705c21b2c7928819102e1e543c58dbd183a05ec1904f5f9f7e30741c38c1102ca204c45c470f81f2168e3c5811b1c3a0c940db828904061d6c38585a309b21c3a761c6f7069e1aec2b58ec2922324442b08a7e92b71584476895b117e24e448588ff0a323efa510cf5f11b92856292853115a90d9e29b83668a3b14745108a148a3b14a428e8a1095cf2b9c2ae856112a125564aa8f6c93f31aac3568a2688270b644fc417b88260c8c0bd816501ba41fc3ad4f9f84fa357253cc6ad0d5228ea510c5191441294608588d719f926467cf8a168cef294450b8af1132219dc53c42bf8dde0afa7bfc6a91efd0d9e2988a1482230d9c0c58111062133066608fd0862b0b9c18a4f7f8d561ab45124ae79efe2b9a7f2ca191fb315844774551831a15427eac6a30c6e3b1a7e8ca150abe2392660c5611981055627081550aa93b0e2fa8cbf1d8618627dfc229110d3ed635682d91f693e9e2b088ec9f3f15645164f2f81c643820d8c18903620d0a771cee31e5d30660748108856f0adc0d3837f07a51ffe3ff8c1896431afc1a1820d1e2919561d58655203527ae2af89ea877f07cc778432f83ea07ac0184121865e048441d43bb87760efa299c53316413e5e35185a71fe92a16525851d149d003e0078a850a3229da7cacc5719fa04e46af47df8b521f7a25fc4cb097e02ba7c6ce0f01d13e2e2928531159d33366668a789f0f14c42928ad09f0729ec2b0890c9f032b442b0893a9eff157c4964f7d8aba2b4254eca9d0aba29ea633c3770732319a00dc01b20f507360e686229eef235c0ed90c09eeb0eac0574535890214d42424f738ab2157452f4f6f832602ba7b6caeb0abe24c24aac55d0ac225527b2c4ab0b0d3d7e2b089da954329fc2ae8aa09eb7069c1a482cd07993d66485855b15253d562b0855912893d2e0c4834298530e641a48c288a17142c34f4f39957e403a572d0b9129e15845724f37834e1862793c0e5021132466488daa9e3f0b941a78f449e3324842b08ab691c7238c2b08a0a9b9f14c46e74f0b82ca3c92737c34f18fd1fc615587f09c3339bc7854c7787360ddc35f8c770b0d0b4e1698e1898ef0dac7a54423884631da726c56b1c992a2e1148ede85e70bcc5454f1786aa330a78ad07d0de13c4e0cd8bfe9e1f20ec19c4f0189ae13da77ec2b5058602ba77cc6d90de13bde0c181289de7026c05581a89ddb0b6c75a4d239a461bc264ac3ab19293b86155880a9d5f3adc2c84c6f8d321a7463742bf8df215b415f902f0ca50c562f38314857f15ac15f4d09859a3aba2a8c55102b60bcc684472f8dea3d0a070c0e10e5d32fe0708cbe89c303842704cc381c2330a027c0e1009d17ae07085ea97f303845fc415981c205623b0c0e10ec117d607085f48cff038433f42d181c20b421ecc0e107b1085607082149c9f03847274edb81c23d6a678c0e119e108d607082349d5f03847574ed581c2422a3a2c0e10e89350e0708d42856f038415b4ec981c240c2761c0e11e4d194e07086529d7f03848194c9f81c2327a75cc0e11fa93ade0708f829cc7038473144bb81c212ea178c0e105e13ace0708f8c9d6303847b24eab81c23e02754c0e11e253a960708eb09bd303846f44ea381c23aca15fc0e1057d02be07080ae806303840184e9d8fee1fba74dc21f0cf93a5e1bc8e918d4a106a733c63b1d8d1d960cf8bfe884b0b941bc8c9c8573038431986f50c9a3b9c2128e671d0a15cc11982b91c321d92742c6330c9a11bc2128461039a1a4c14c83f29cdf37bc2f84e6781c202b404d80ab0ec91e0e0cd80fd0f05397e114848a9bef18ec6fb4e5d95721584491481d8d7e2072558ce5d1237246c558855f1229246e2ae8561123539762b382789caf1a9417183f09cab1e143f38f489c9b03847d584c70c661bd42b682b90cfa19343bd865296271a5c34d82e707e638245894e3984923ffc14c86f099db1bd46764e35898e18cc2c88f8f018e3f5c63c801d1bd9388e2d6902a982718ec6094aaf869a37e240ec0e1073e207213cc279155e156c48a4e218e2e426c33442798ab209e2603c0e10dea15ac78c8c06868b0df407086bf068938562d686570c4d339e11c8ce700c90da670a83691e613856316846f0dde188a6ffc8051c95138e07081e91ee616c427147d18c5a1f42036c22700d933ee36f8cfa872f05e4405866d051a12440618396914b18dc244487b81c6049241dcffb024920d62ce88a48657149419540e181c2159c41a85590ac220ea41ac8350ab621ea3a0c6370e8137f631687409ba318b479b4dcf820238ba6e3c0fd1c5536e631f8e4a9b6f)) (q (ReplayFast.packedGroup 6 0x10c43028dc110321e0435681c1028a21142cc89d6828b046c6e088170f1620944108719103e1c5c3f986ad0b3a07fc20b8db9190618fc6d180950baa0ab402d81fd180a08ac0cc876906560514390803721b907064ed82711c3d068668f86c910321f940d081c113fa27ec7e28a030be627ec4ff8d1f0d92207c3f98a050b4617f450441c18d8e347c3648819034215143f281c102f60d5c2f98ab10c8629cc7e28a8683831b1c68f86c9103206842a2881f0e2e1fcc3f281c114d629cc5448fc50b3a2a1c20882f703e617f454680950c7e078c2e9843b18890c6e2ce8023082a176418d831e8383347c36488170342070436385450fae207c3f9811b0c8608841c886090b6e13ec2698561063e243417b8d1f0d92207c38b87f31032167420a867914e229140f1800920c234aa27dca7b14fe168c53443918bfa046c36488170fae20643f28391063e13ec5368fc5154913ee20a8ab08723046c53d84fb14d10706363854506ae190a0d0c5fb034227fc4fe84d30862347c364881f0e2e1fcc502859d082e008c3028a09190618fc6d1809504f607042ea80c504021d8c3cf855d096106862fd84311a3e1b2440f87170fe620643fb8605034215ec1c88a89151a167431f8da11b4602542e9848d209203146ec43918c0a347c3008f8312223334364881f0fe6167431f85d500b61c5c04a8da3018a320c20b88170f1637243b38e330722204a208cfb513850f8e0f68ebc83c716740ff8c830c7e368c04a81b9190a031415783e303c506863028a9d0b3a180436385431a3e1b2440f87170fe620643f28aa10c7e02542e984ad0822068422d46438fb604a483081831f2906861fc8fc320a1050e08d832b028606640d08e94882f167432184170ba507fe2ce864503fd0aa64d08a8912762c2c0cd8fa317fe0aa2432ca3d141d0e5e43288450d92208c3d388170fae207c38b88190f0236fc5ff82ab095e0ed41cb8a370ace0b6c5178e791e012a560f78a3c8b3320643c08817185a166470f4a8384de298e6dd822489f7105427d464b92f23c4c520464991e6239c2d188ee8553066c1c983b90c920e3c1c682a9049a184c3258ede948f1c5c3f9863f0b46392c45c4a3f83360e4c18e8144921724e4485882511fd28f62ce863f1b46175415281fb044928ce51f8a3b147a168c511494f929e066c60d8a9a8f5f18fc3d780948fbf16943ef42d38c660b4a518c5671c990a0e3808282896f031425b49f998d63e6a1a5c4c71e9904661bd8ce680b3016408c41178696045a254c0571eb905661778158812312a4048483585c6349a252c0a91581128621d84a4851300ec25040c18182439a003c289000d20ce36c8cfa8f733e1c58647a985161ea2387cd291a85168e35788348b33010c3c582d920c61c3a0c0c3fd0b3216e207cc5fb02f6042c36383570b96151467e85f311ae39fc558859702161b1c1ab8cfd0d9e1ee440c88170fca1fdc7e28f1d135603e40b7817102d2357c6508d570bb63bcc0c08ea881f30be4021892511ca20cc07c86ab0b4526ae0858cfd119e26d44e781690fb640646ab494f9216068c4a749918dee3dca4c1c0511db90ba6830812705d23cca4b9c1ed12e63b7245ac5310a7229a2449cae91436068c19546958a621494525436b8d2a31ba0bdc5f706d607b40bd82c704691ba631d8081112508d61c0863b0d4a3b1c004886912aa331466083270d5a22d4084802d0dd208d245ac63b0106014413b8489054a33e20bdc36b02f60d3c16088b492e7012454f822482f70dac2e5863b058e0e043528ec702f5241631d81ed070231fc7a282e71dba020c13b8275056a092245ac1ed1d7a149c0f6822486d717cc2fb836a90db074418945338d4a16bc79f8ed68a031b1c299436b86d61b0c171820f068e0cfc436836b05c61b0c1a3820f06760cfc0c783850a021a9445a81251e72038c2c98f3503a2255450a8fc919d62a9c1c9895c91eb011c2d1436b8a020dac1be883f1d8625521b5c50111ea2554482837910d215ac17286bb0dee345464e80af099228544fc86c910461e9c363836b070a24441db85fb032a254e2a28590920b28544a985590ace24124a9ca7f143a2bec4cb8fbf14ad241658e8a971466298c7df89aa91eb140445ac56912a921b61be905310da349a39fc5210a5a159c33fc9250ab62b2a280c6bb0a0231742fd867f0ad6395c1718347041e0cec1d683ab15621a94363874b004a00642a28ed71d6e053233fcc5d0a020d1c10785fb05c61aec19d83ad067e2ac4352874b107614e407185931e6a07443dc8ae48a03317439f86bb107e0df43638ec30bf6151c55885390a020d3c1be86f90cfe2ac42358571197e109c16683d7019e053420787f183e2014418b4501869e1aec1be867f0bea38dc76185011b151cfe2fd8c5d0e7e1fc42b582e50d760de437b8d1510d2327435283f115621b1c75b8545199605323f8c8b50d561ab43f88d0e916b348455886c9103e1c5c5728903116a157c2ae84af1b7e22da45ac6c910461e9c45a85612106254a45ac98f1e2624a2438c8710ac2156447448719426156c47247f18abe239a39fcc5d0d7617ec5588b150e7e159c3f88a31132221c468f908313f921c637b88b50ab2284447a896e8fe31aec37b85cb0d5a1b2440b878b10e234bc3f88a950ab229f247acf731b89) (ReplayFast.packedGroup 6 0x10544af41459312292456480090556418469c410582f6281c555831f082a180453740ff83e629f44128a5506f2002407b8fd51125037e05d80f903e605ec7bf80590d92205c3c580ff022a016405d817b1efe1b2440b878b01f207cc31c80ff0d8e18042a284d304961b2440b87d705ee046c18f86430446087485a82a9184634ac69c8d31017a00e413e80df10621d443a98e450e3e080c20a806681ff29f4569882501fd03e605d817b1efe016436488170f1620643f2810501f204562b0893c81f3016405d817b1efe1b2440c87e5102e1e2c08284d301f104165788a7d15a62bd47a4882503a203fe52a8009125e03dc6d740f98fae382a05dc05911e2016436788190f021ef473e8e1e80b3068408280bb00b205ec7bf86c9103e1c5c07c81150bfa03fc0ff8f7f0d92207c38b822b10461e9c3f981450c9619220a2c4d30d92205c3eb8e24822b03e402c817b1efe1b2440f87f310321fdc05d81050c7217f40fe8a0d141e368c69b82a5044e42d207cc05902f63dfc36488170fae207c3f988190fca02ec082814501f2238c08a8fc51446401451d41159efe1b2440b87d7103e1fcc40c87e510be21845088a17143225bc6e4859703022aec20a81dd03aa19142ec82010eb61c2c26d811509f105167bf8ab11466420c07f40f987021f9435282c5156203e47e28fa681f318d450b8d1d0c7a3b2c0f1405981761b1c08281a106ae1b3c40f871701f217cc2fe8f7f01fe051411581ff028e26f402c87dc828f1b3c40f87f30b4626ec1cb897880b3134c36788210e32205c3eb881f0fe620643e789bd10ce29044be81010b3a105c55d841503a607640a384eb0c8a0c7c1fd805883ff28344b68db9141d05162f985fd03de1b3c40f87f31efe05140fec0ff0ac219220a2c865141903fe5058a111432351c50e40f98d8e041405d80ff01f2182207fc6c70a8a0d5c2fb8f7f01fe282c5088a19082a05067a78da4817704140d08dc1103e02ec0a081ff02f607f40a2855d0ac21564158893f148e24ea158cdc1102e1f5c40f87f30562251c2b389508563134c356831a83fb07fc158817b028202ec36381050a8a0b741c081f30c72088c10e826f03fa089c08d8561127e320c49d42dd83e637c448241458ac2248448e8145122d0ac60ff817b02821b1c082860883ff05040d08dc1103e1c5c3f986ad0d8e04142a2835703fe17cc0858cfd04e2154c6dc8a95218107fe36381050a8a0d5c05d86ad01fd05062fe81410176370440b878b0d5a041455890830ac207fc48541e38dea19f20a0c0bb0d5a1b1c082854506ae17f407fc10b14a233f484180db81fe040446640bb8342370441187a7102e1e2c40f87170d5a1b1c0828545017605ec06d81c10236190c4128221044608740f1860903fa050457b899314a62ffc155800920c2305a0a0c1411faa25520fec2f7049618e485a822703fa0aa609381291ea6321c076802b01521b020fecd2b1a7234c461181b704fa20c405e87510eaa39143bc820319060ac206dc5fd0342036c05d817b1b82205c3c588190f2a1ab40828f5f156207f433b81ff9d2e2b920fec6c70a8a338c1fc81fd0e02131c74b834b17c63f1c6448d2f08ce176c75441fd8c661a9447e8cc506f23b2c0a690090855036e67680bb8342370440f87170fe61ab436381050a8a0d5c05d80db021603e467e86090aa62a540a0c59d1b7218fc4c28cb91315036e36385450c862b5205dc6c7020a15140d083571b82205c3c5881f0fe620643fb86ad0cc617dc2fe81411b92165c6718f1d008e042c67e8553135607fc16c81d71ada22a47bb906307be036c16280131b1e1df415880bb18ad050636385450c862b3a082c1a1020a05040bd8f7f0d92207c38b81fd0c0a0aa42b08fe512b636e447942a98c0a07f40a0817b1efe1b2440f8105070218ec30085611fca23cc15688ec8457289c5128db912e107f60d0814102f63dfc36488230f4e207c38b8105143223940cd83b9054a181450e8db9190625bc11383e2828304140a08a110ac2239a0a0c6050d8e0d5c08281a10282042c07c86ab0d9e207c38b856111e623bc4638db90202373c66088b316be23841bd8e6682831aac30281a10d9e208c3d388210e32207c38b87f310321e040828a1d136a218470380f911ca3f9407e8e2d03360e4c20b8db51b72320c16e822b02821db446d4105820a06846e0881f0e2e07f40bd8605038218040bd8dc110461e9c4108719103e1c5c40c87f70fca0c941548561127e36e445c4325870218ec2b0893f127624e4156c63f1c4107860f087570f69070656a8ad11b72320c6d181c1131507f60828dc110321e040fe8f0d0ac223420fec1051b8220643c089cf1f5a24920e0c227054a0f8a082c1050d5a046c6e088170fae134c27b4105834207040bd84310c0a1804082814283c70e041bc897f14ae36e452941438d5a046c7bc8dc0820b0bdc6e088170f161ab434384db20c604144228aef1b9223d467141058d5a046c6e088170f161a1c19284d909b6208438c814503fa04144478af3147e372401c80bb095104160a28af30d5a046c6e088170f161a1c19281fd103e1fcc20b8e1d071a418c26c84db10421c6440c87f71b92338c78e804702861c3439e8104838318140e081a10bf6370440c87811e1a158421888dd028a23620e0c5fb0342))))) (q (q (q (ReplayFast.packedGroup 6 0xdf427b8e9109ee1d0427b800d069e0df441f86b71d86182227bcc5b00191286369801504250c5618a8ca489173d047ee87ba88cf3f3c2978998865735247b88c22864b313c6ca843b1b25080e7f0820304fa365a18ac4450876328a0b5c16b09150c3e2338c48802b0e4c1e6400d801a0df435284a1061e0d3c006837d002a13dc829831506560c94030860889ef00340f9801506fa229c30444af9b06127e09b8d2c85d3103c1f4862d01ae00b42d8862505360ba218bc5d101750056187834f001a0df400a8fb91be20c5c11286971dba17942f0804907ca18b471143e58c5e228a00ac00d0be60d3c0f881e903da0f9400a8ab087cb16b420783e90c5a3bac016865905d3345c120401587ca07b40f481f10bf21514006814d1bde16b41a7837d0c5a3bac24180150cb209041748f0887cb00346fe837d069e0f92187c34f001a0df416782c1043e0c541958fb91be20c5c030869b203a3b7400e84af093e18241878dfd0a81127e15d82cd059e17e42a28ab1029a37f424f44af9bde341c313449f98fa127c72785ee864b1bfc2fc83248953018464f8ed289431c0c7a144998d6a386a245cda50b7a315a233cd7d087636021f8c29b04810f8e0288c1886a331146b9843b1add08ae672812f1a61003600686331156003600683e304561d041a8834a8457003411543e3801a33fa084c02d003a04221e0cedd062d0036006837d06a20d3c0f987fb1dba014431b8f3c8773178c1f84393813202a40d543518d8e05ec3044345893631ea192c731079d0c8e3828f3685d339c430c808484c721cc1dc8d9d18a905ae0b58c550872314a0b5c43d0b0504460db9087214d0036006851312320d446fc400d868a003472e834f068a00341be8111107e3b0a088c54506fa18240f987fb1dba0074028842b01770e4c6cf400d956204441a886b50e8a02ec006837d0bf217fc41f83250bea0e140b582631616267c52e859d0c7e08a424582e11445098e7e287e30fda158449d88b9093223e20b5c37d0d6a0d44006883f0bea1d141928e370bfe17e408880bb05d205ac1318a3313ee28ec1e0897684c73f143f185610f9a19220b5c4d302361acc69a816b0ac223fc11488be82d7165c1ff8d3b1c7a0b5c29941118d6a0d443a280bb001a0df40888a11149621e417085f5070a0d442fc832515a20c8c4c5411181760d4400682e90d6a0d443a2800d06fa17e441f83250bea38dc1f1811b1a6a044447b8229116d04461a8874506fa1ad441f85f50222344c1d186a502d205ac0b28ec7195a323c1318d1a87c728644f9896f0b460f0674e84988647167431f8e5e81770f0405d85590ace2c0a05dc351001a1ad43a2837d09a61584479884b1202046c35985f505c20e14191878d01763f544ae43c186a2003417486b50e8a0df44988a1d15aa224452b811b0bea0444689814b0ace2b821a2c34f0a3e15041be86f9068a0f8c1e083d1019a105e0c381aa8783150428f83451bf20e8c1cf83c10252357c69f8467082e3972233cb09033a250220bc417095e03cc6d54417823628e21f1c6f9079e0f5c6f983e30dde32421a2cdf9115e2c3c1a282e91f22290a208c56707f7336c2b08c3687cb1be424e83e398f62d841eb43b9a00210cc628439780ee120a14ac2950cc10e4e62b84371b490e461ff84d31c790d9e028873b005a04221a5c9650ac22bf2115c22b19fd0cae4c18316864b0df41608e6f1e3e25ca115c5f906a21adc00682e90456286c55a8ad31eda2bd420a8f4f1a7900361a8837d20a6003417186b9106a038c795431f958a140455b431b985e158467042f78fca1fdc7e18e531f250b767aa8cd885630bac2358e62855335b44594275853e1bc211ac1d10d01040e4618103132908ae2ac85610ace25220ffc561117907f603a807104e9078e6d5867b1b1d07867e38e710695077656a8521156d076620a81c103ab157c56641c1924a24b420a8914830306042b085590ace234a0c0c8cf0ab6159c4e8411d871e04741914161870e30740b08f24828f0b4433e40bb8b2e1f944088fa305ae3c1202cc14700b214dc29880bb0ad22ba20a3c0590a62149456980bb81760164363851b028e0d9a05dc0bb00b206040d085690d5a1b2c41187a70a6214dc4c78aed1252066c5ff860515d5068629885370a4a2b34492855b03a9060602c85370a621b1c540856914ed02ee0c080bb00b214c429286ad0d96207c38b81a102f617f462e81c08343016430088b48177016429c8ab100b21ab40d085310a4a060405d855b0ad207562b38ec081771b2c40f87170fe60bdc125892b0b2e33446e5817b0c0a24b405d89308343016429b853103022bb453b86010a6214dc494819b0d5a1b2c41187a707720a9431d8f25070a0f94527881f0d8e01541c08cbb0b2e372c68e81d10c7a118c11a418180b2068429285310ad21ab44e781811249068602c85370a621ab449489d303030b646e341358d5a1b2c40b878b05c20e1c19181351e49051e2b18870828b04047db411587b61282082ce0f184103fe7c6810881f312bc04a40df8d8e182205dc0470c7e320c04a85d3037207845f2405998ba016447880590176045456940bb81be02ec07c817b1efe016436488170fae1e2c07f810503e63dfc36488170fae1e2c36385610236209418f86010a8a190c2fe8223028a) (q (ReplayFast.packedGroup 6 0x73e60f80491c920214240809b07ed0596007800903e60d1c79a86bf0d4a170c1f141358fbe15a42a440e9801e07cc00483471e6a1a9420285a70d7e0f8a004c00f03e60b9c3528059216e101431585a7080e103475c813506f237c4004821d047e00c407280e906de1b9c370415780720ca209ac2e7001e016485b8405080e103475c81f30b4e1a9409a83130bce0f8c5fe86eb1ec24074112413598ba003c17380590b4e04d423086c70c0224647b08227084104d600782e700b2169c31584050d4a04d418583e30dc61b8209ac2e700b2197400781f30d8e180448c8545044610142d3813500560f5c120847908de326406e4135801e0b9c02c8405080e1b1c30089190a8a049c09a84e50ace06b401e413585ce016400781f3080a103485b84071d7208740e7861b044e1b1c300891920de108206bc3eb17ed003e00785f7026a003c0ab80d70d8a18cc17186a50caa15d42bb856f09ba181429a84bf002e059209ac00f02ae1b1c09a851303b2181428a4135801e055c36381e10a8a04d40ecc7010ace38d209ac0d702ae078417181350d4a2ac40e681fb0506207c3f988190fca33fc5728ae71f8a07645f842bd8ada194a141c6c91c2e1aac7be8b0483c3181400741cd8d7e1d2c7078f3882cb00a403b80932052130c63c4157801e18a406b86bf0caa193437a8ee707e60eb40ab84bf1d35055e007813501ae319479a86bf07e60eb43268ee70caa18a436385e70212090477484a3015e0b4414186050f562b1c191836701762ac206bc373026a003c173805902ae193431486f51d3607c436380d70c0a131c2078ab1039a2b1c19180ba82af003c1738059026a37c4589831300b219340ab84630aee177415e83ae82af01643638e850c0a15141b381e11989003e00782e3026a1a940ab86c302c907760ee85190a5a2af21e0c4c10c11097635f83ab041a0cea0bdc46f20dd055e12e86c702ae05ec699425d8d8e055c12e81d11f1632bc3dc425d82ae003c17181350d8e0b9c79a817b1a661afc36380551502268c50a87b90ada1aa443d833d070a377a0bdc5670ade01520abc00f05c604d435286bf02ae05961078c3b02f6195c19d818f0b5a17c4285883a82af04d4007816506f2203c68281571069059600782e704ba1afc0b28cc484bb15bc12e86ab0d523e0212ec00f026a1b2440c881f0fca1c5c12e8567078233fc5738ae503a2338c77883f90dbe255404ac0950f2212d212ec25d0ace2b9212ec2e30ace09721b6c5950ba909765738f4904ba21b2184c3f9095a38120b2c6f70d9e0a3c06e8f731f95037629085610ab62632007c37305ce016400780dd0a36059206ec6bb0cae16b469280dd0ad215b42f883af0bf637bc14c8e1482cb0b9c007856705ba34bc438828f070e3704608881910461e543d38c1d076a059429082ab1ad232bc4b0400f801e0b9c02c86570b5a118466240dd8b5a195c35d87ad0c421774685400f85ce01641b68c5b1efe0374007851d160e2674184852481bb1b3440c88170f1633143ca854b01b9052660e81491b79037602c860b11fa240c66080dd12a9149654285190a52296a271d0750de103766088c1d02ca03721b9c2e709c6016209ac37305ce0d1c02c813509c63a14662437385ce0d1c02c81350c521bd432684c71fd504d61a382e700b2138c09a83728a371b1c2b48a811f7a13ec28d86950d5a0c261c38dde81bb1ab460882e1110e0e1c60e83211f3a377c0ba80dd02a21d3411641358d4a016436384a906120c2c29285691502146c09a86948a4b159c6978871051e221c60883871b820b84113819b1f3a208c09681330f4e0ed4152852b0a4322dc2ac88ba86e70b9c1a3805909c623f44818cc112aa0e1c1b944e38d4a0de41b684a98c5a3b1a1b6c3790d4a1cbc17284a906f20db41c2836f1e1203946f881f105ca0de443486a5198a39ac37284e289530b941bc836d070a0dbc6d88f270e8633121b6c36d12aa0dce43f837311d625d42ad8ddf145615bc687437390fe1ab47928ddf033622f21b6c2e71205068e0d1819b12ad052611381490ca106760ce8912839f169c0e784a883170db40c5837289f728547e9407980f204bc5f343159f9a0a3a188c31517d907367a081cd005e0c42241c4550b2110be2ac8561126910861478871110e34ba16ac5f900bd034640482d501a21222202c1f300c10fc62d8842f09f50c462d8831087df19c4337428f851e337a1ebc62d1dd60fc430f43d190b208a4435419d833a066c55143cf80b2017a1a7c09904250c8e3018548839b10a47ee8f41015a0732188c6290c9e187a173c2e7069e0df441f83230ad61be476483cf05760f42173c37d069e0b9c18886f9043e1bb41e743d18df23b24057818707a10c461a782e70a4207a40f881f3107e00341be86a507ae00c475c8311183217ec70743d798b60d3c1be883f0bea0e8c1d086f905ce00343038543080a12ec22d83ef0842087c2418ea907ad148637c8dd08a3f1a9473545018b6213ee2368eea8943258c2b08af887832b946e48cfe85cf00341a78fb920a60b9c1e082250bf612821e0c00d0c0e0f0227cc25d19890f061a7837d1f720aec166800d107e1a5c2fd84f9078200743f885430bea0e8c7778ea308b50f061a783c089f33ee434b837d0aea32fa1e0c37d078113de7208eac801b) (ReplayFast.packedGroup 6 0x60436588190abe03920c0c9e3137223544e389c10d5a052c36587931839059682089068207130c07a8059198a03ee32682b908c21a64349836907e503d600480f501f60594081863b0b2e33043568dcb03a20e6c37c83770582228c1e983930651059607d83770e0a0e6c2b38d290986113c252856d0ad60ada0a2c377073634a4382841b0d160afc37841198c7a0bda07dc0f5020618ec1bf80fb0232059416c81810abe3f040e88145149e0b0413782270d5a06fc3658169207a20620c0c2d90d5a0dfc31d8fc103a2051447b86f905821b2c1378819103e089c6fb87951a3a0d743458fba82cb03ec66041198ffe03ee081863b01ea113c0c0811902ca28c40a282d91f82075c0ef86ad0e0a0dfc2cb81bf0d96334407d8819103e205c3fb88110fe61c5c3c58f1d07be418c38380131c7609c471087af0c7a3f8465486f082cb15844f984630ad2284208cc18101ea165c08c86ad0d96051440c88f70cf215a42b381e8828b1ab40de84e919a1046647088e50a620512081c0f5098613740818d6d0969040e15482d91d6a22f42ae88b681eb040c0b280f511e21ab473e81bc81eb135407a81190d5a330208cc0f50d96331440c87e50df20dfc08c8e6b07f21a342e0846100c607442b986e901c103d67d985690ace317c31d868306fe34bc43886810d5a06f40e886cb01ee0b041f2881904de020c8368795044e08dc6e780fd01ea3c8449389250062153408d846d16e513561cd8bf482cb06043ff41198df20dfc31d846f1cd6369c7d2868d01021894119876081cb232446388d311b2234417080e48207130c26e8d6d0232040c6b686c7136218b436788190fca3b8c23784d518c20fe47f48ae6823313742618d6d02ca040e081811882cb35b482c862d1ada03742b7846f18c23dfc47e8ae71c5e0114274816489bb130c3ff44d586ee0e6c69486f90ae638146d387d10ae2032c348868b1a2a02ba052c70506ee39ac34586910c5a0e6c3e48a291a2a1bc40c688630c363adc0d38213090202941e944c3830235b42b380dc823335b40df897a80cb11bc03281190d320da225ac55f0ac2263a166c2cd0635056e016815a88270b6c20944658dea1192241c6f70ada08fc7ed856b1ee911963148f98858f1afc32b820f0bf60b1a202c56d0c9a3b9c202446381fa320222fc8d913da25ac3b289e8880b195420244258b2a2faa1b9c39f0d7e108c2c383490cba08341b98f0e88470d2410788011fc64382210c6a90d5a3f646e642cd9ada037215dc2cd057620fc057415580320552208c5ad17f50b4e38182d2880b18d460342698b4e09a20aac09d02a90fde63b8c2a87eb18a421143e38f360e521ecc43717a1003e6308e150db6003a15bc2b7015d0f5632b8d24877f42f41fa436f85d63d2c1b7429388760a4a1c0cd571b160f546cc43799fc6438419c437386921a4c34d839f04ba3c521b3c39f0d7e17d21a9c45709050d3e1138c82868f265c82088c486531be41cd83d31be6061c75441cb8736072a191c39b06ee1be47398cd481e311bc2308063046e00c4270855501e23b3a189c10b1f290c366b58d831b560a4c62b430b9ad632841b28d8e860b115c29f42e995ee2b5420a8ab6848f05a479040d78c6e035a053c0a7048d02a635f80a9075a3c52173ceb704263aa42c842e58cae4112171d0b7047d0b467508e6104590b1e2d68e1885470e9c11e82a2850708fc3114241847a02ba0e3c1c71dfd08fe32e865b015d072e0e58e3883e31be41d0865e83db1ab4170871a83d303fc49284d7124d0596388898e81ff1354269893481cb135c78340119d2631a2004c0110bf20022008c00906a6004435b8c5a802300241a980ff1e1237c40f482e508ca0de443486a51d06180c30386f30d6a10947a78ab102ca380c78a80e51db60044377895518b20736573863f19fd00462b3801082cb002407f86f306f2147a07fc0ff00120d4c30381098a8237e207fc00906a617fc07f82e303da1a940e68567042e059479a40ff80120d4c3038df90a8200240f686b506a637e430385ff0d4a159c2c2824106ce03fc08480491f5d07b600483530c0e37e42a0800906a607b4171825d1f6615b475b85ff0c0e2ac47a786b9058e1a940f88f350b5e098a0f8c00906a617fc0f481f105d2098a0f6c0090de60c9c00486f30d4a39ac1f8800906a637e430381ed060a08fc2a041ed8012181c31685ff03da005c13ac40f205107b600483531bf2181c2a080090d6a1bcc303862d06a617fc352856704820c342d785e71bce07b409a869f090e122411286171da909060048353047f37e42c485b5198d084e75b8484828f18cc37a864d1dce12fc0a340d781ae17220f9c56114b107b64048049044a0d3c04241e1881a1722004c00903b3104402f41cf95ae2be420a8ab882cb1ae42ff82e30d4a179c0848de71dfd041626f8104826b084c369827481d31cdc71b86f081a30ebc78a40a78482382405480ad0cba322a007c61509c50026004838103da003c63f8df10d4a0b9c16380590c5e3b1c27c400f8d4a002417382c700b218bc1c08ec703da210c11180a704ee020c007845f07b1003e27c80588013003c2f9800f03e618040748009077e1b6436f82e3068e3cd417386bf04ba05942fe85c91a82034478a85a9044a287c0e785670d8e04d42a281ad01d5))) (q (ReplayFast.packedGroup 6 0x15b42678c5d049616dc12d402383260bb407582e30f76088c16081ef0bfe17f42f980090c721a8c77e8073004a01c40fe810d18ba0dec2428be91ed21afc2b3881b01ae058c16b884d109207a4011884685db086c11182c103de023420381f70c721a8c5fc82ef05da1afc19f42ed81560ad416082ec85df02ac10d8223056a0b0431c86a305da1a8c19a8abf0aea4382176cf29075d0b8e16182b50bfa17cc17682e320f90bb607582b50bfa17cc31c86a3015619848278ed284b70c1428a823f82d60c32075c2c3044607bc04685ff0c721a8c03b86e118ba096c1768621047e37a437585eb0ada064418280ea85db07bc04680770542128c2b98efc824f235c03589dc823712747b7402d8632046c368802d05da3bdc8308c631ac204e4686402d88623e6c2158f7b005a049c19542ed8da23512166c6a9199e30ca105cbe1216e002416680791f2e0afc1a490b7001201e436282ed04160e7c19d42d59a120892002c549000902761cf87050692222c2b4834900120b3403c8027004a01dc04e812520420f5a166c37705d630fc40e428383263ac211cc2290efe39da0ffc1db1caa39d20f1c2fb1bfd071648b85611559068e68083a51df106761a88c43088a10e462041758b9a34320a0c56b0ada32540574131838a1d22096c27d0eed046631b88a08213131c3808633023219f2078c6670472183a01ecc75080e03c2010c03d191a04244ec8020821332345f78bf2820700f45478c8d1a96066c09840d18de61ad42b680d0817700641778ed6801f01e40ce81090d8e34842a3812d1562040c00785f70d9e20643f28c57035a357c416894f1f863e8c1fc81d101763e241a2822482071afc0818ab10a8e315c6c1805b0c12198c32a8f4f1b4a02ec21d81e31b560a9413e80bd0ce608946d6905d1d4a125c2e7824b1abe21140ba8e3082130b540a081091e9e14542a38ab10bd202ea0a0c5411bf214540d18140833b0834107819d0d8e34842a3860918ae2ac47a78da5087636ac3398161203506760ff80790c0606720d1ccfd039e0a0c4f784152069067628a8547035a357c0d1819c83ff083c084860883db05fc74a415985de384a03cc34900f21afc1cf837880f3042c02a860100aa17fc1a48545123233f402a8349042e086c0ff86a321823fe41fb87ac80ab01541a481ec80ab01e430383490d7e0d9c2c3839f0c7a0de421181fb00aa150c4198cfd0aa6277446b86a9199e1b2203cc3490d7e0e7c1bc821b06921afc6618be1073e0de43d6820d08463d9421683670dba040c55881ed07620f346f281871d4a3aa4131907706420cf43b5815900a20b3403c90c086430624328833704e905d60bb81751a7e06246ab42cd99ee33a465e835b18990b261e888ac858f15ac05740f18d46169c0fb80f0812b1c5c04a404b80963f5a007c20f058e216c36b86db094e003a15fc3f100620cbc2068060857b18f415cc5a708c10ade1bd8d048553020406941ff86fe0d9a0c5c18b03fe263a141c101139906367988dc3031a366c19e42759076383c092411785d60e641bb811684833d942bc41e785da079a11cc4ad08ba3a32007c20f0d7e0b1c42d86570bf618bc6f7836b001d081e31d8da708de081c702422d9b4e38140408dda840f020412f8c7d050503e610380f8836737bc0d98486840f200c2d1412d8d7e04b20f3c1e70b6507b61b386dd037b1c142b48587073e3d942b68f5b057a0dcc057418b8aba1c420c0c07500e209ca0b0c3ad097d0526041840b040d051e10b8527059100a600b802904e904b61d28708823b01d461c410380560bb4105900e81f73a0405940f5815e12ec6b140e587b22f5a035c00901ea016403580e50206047409686ad0d9635b471481d101f60524166881f0e2e20643f2862d0ace11bc0a38c6107f23fa42af89ae829303d402c811d0206039471481d101f61ab436588190f0235b40358346825b1ab43658d6d1c52206440f81d10fca1c5c07d88c5059a18b4237814718c20fe47f488c0823b040c07a805901ca04740a48d2f037e0e1c0f6812d1e49052607a828e823b1ab436588190f2a159c481814911f9040e07286ad01ea01ac36580590206047418d881f0e2e20643f2862d0ace11bc63089eb028e0fe47f48c6c828f11bc3168e051b4e40a425680cb0cce18f42b986230ae2090208ec10301ca1ab407a806b0d96208c3d3881f0e2e0164465831b11ba18b42b3846f00ca3184458845f1b7e0c24022410381ea039402c81030d5a1b2c40c8795023a156c4df89c5070e3c2c60e411d8d5a1b2c40c87950ace157c4e08149138d040e07286ad01ea016446588c90d9620643ca8149063503ee316837b0472107404180810a0201c4178870f03163aac11f84690c4503964388567198101ae07a8059020601ac11c8bf51dd20ea41d38469028d01ae07a805901f6040c125860b146231741fa8f7f01ca058436588190f0206f40c082d91c3e157c36588170f1620643ca855711f624d46de8c1d0642047411680d900d5060607a805901f60fd47bf81610d96205c2af88e111ce23a447784d7030106f607a805901f628c448441619efe03d47ef89090d9638ac40c88170f2a06f4154816114be296c2128a668553250c4a88425126d06f64fa8a371a3206062ca903a81cb03d402c80fb020628c462e83f51efe) (q (ReplayFast.packedGroup 6 0x8b467f81cd0b461fbc3f087f7100e03c2077c5950d5e3fa471e87e309b2136c3e6870b08ee176205dc91b00e62b9c04a818b18ba036c36c895500062b942ca86af06f623f416d86dd198a03e467f86bf0175036e077855d0ac224da064c09503163174031807315ce1b640018ae50192255406c805f0c0e246c06d86af1e763fa41ff80ef83aa249206dc6d900e62b9c04a818b00062b94064895501b2017c30386b90b2a0dec47e82db0dba331406d80bb845a0fe405d8e3d09a205ea06dc07315ce02540c586d900062b94064895501b2017c35c859506f623f416d86dd198a33fc0e68669100a1fdc408860f09a211740ac906e81b333143548da30cda01141848cfe819302540c586d900062b941bd88fd05b633142358c5d00c601cc57386030c0a0b1402f891b085614fc28a86a91c5601146c98c0b07fe05bc0e0409580c601cc573809500be17fc3018ae512aa076c84c8f48812b018c0398ae70d521b2c6b6881f15ca1c5c04685fd12a902366628db91c96022615e8cfe80c7240c1a489030b0e18f41cf86bf06ee23f41bf818b011a01cc57386d9198a152c0448cff08de063434c8ff300c607241eb40898d7e0b6c18c860b045216740748d89047218441b0816901b21fe43fe817d02a238443b9874f1c8e415c3cc872d072a022413f807d04ad01ce36c83190b961b0c039890306fe0ddc0c588fd212203a41cf8cff0452083c60a83491aea370c6c490811aaa0a143af817d07c501ce662809503160dec23586d90dbe03243ff8c5d0dba17cc2fc8ae500be1a040e885f70bf6255428a86cf1032207c41187e50fee1c5c3d380ab19fe165c7e183f90ae203c4213863d04223f6c1c28e2700e502ae662846f18c1025600485f90ffe017c6b685f315c902361be87fe8047036c48a80fd1395000e00185a70046170c2c985ff0c0217f42f9808d0c7a31cc62e84a1012a02ac35780ef0ba5023600185a70be617fc01184a10bfa31cc046856115fa18fc57f408d800616a42f986010d26402c04685a70b5638e40f780230bfe12842e185930bfa092c2db8c5d18e602546d98d711b1a011c0dc81e50ea2391407785d30bae1ac443a820081df1fbc3f087f7100e15841a580f115fd03ae28b9004812b15840e7408d8c721a8c794402398ba18042ff8545004617cc30080030b5210ac2e185ab0b4e1a4c34d85ff03de17f431c86a3011a02541528223062e3c640e286ab1015025602c80a9001201cc7ed8b211e2a026414d825d192e1cd46e189191baa1b3c278881f04e2154c04a8e7e811b1a8c6fb40238be6180400185a90856170c2d585a70d261a640f786a30b6e18f437883850326008c039805903961dd2039c11d03260e941d5901304da3944040811b015e128c788402384960a9416082b50446086c18b81c50d561b2c41187a7076a361c4378ea3047d000e0f785fd0be618e435181f7011a101c011811d0dc20dfc039800304d2097c04080eb00b2398c80f803101521afc057869f041a0eac0778c0081d7002408581ef011a000c23e86010be631747cd85ff0012151448c89dd01d63972055c56115ad000e35186390dc20dfc2ff800900060d5c2f981ef004609b40018a6280573ac40708c8a8007180462e85ff0a8a00ac0118c5d0bfe18042fe891903de09b4113808d0be618047cd811d080e07dc2ff80090d4616dc001821d0e6a02ac07980d703ce00c4090810317da04bc6494103820631140978d2a82070d9469c812f189d03ce000817519ad02ae0da8031024202ac0db8c451a5604bc66b40ab8456312a001c30b194235ac6c78003036e214c05b8d830e560a5c3908c5700ce05ac050c56d1d6d00ae03981ef011a17cc30086a30c72008c3708c5d1f3617fc2fe80090b6e145418280a100560c2c6508d6b1b1e000c42980b70e561c8462b806702d62d84189402b8bfe07bc0468c5d060a180428a837f04da089c2f98f9b023a00242db821d0e6a06b40558c7d01e600ac0da81e704b503ce1bf81ad03de1cd42ff808d18ba0c1420381f70d4600c409080208157180428a81ef04da089c08e85f30012092c2db80f30156035a050c1ef004617fc35186390dc2047405080ab807a3312050c37f079d01ce351863903de023401186e106f60dfc62e811d0bfe18042fe85f3001216dc056807304da089c0508249005606d408680ab015a058c081830482c702ac04d800902c606bc28a825b824a035c6ac800102eb0d946794163815602b4081ceb70aca3e3a06bc27113ba154c6418e7e814311a475d87ba80e702ac04d81ef011a1804351863900461b8462e837f023a101c0fb85ff04d2097c03980a101ae1cd4731901f1baa00c4090810281e7335c6888d0d18120a4c67240eb82ea302206bc37f00b2017c02c856507f5028603981ef011a11f4351863900461b84300826903de02342f98c5d1f360fe42ff85fd001208940fd816b1e32071472e86ab0d96206440f87cf0fe6028455a8da9156502862b084d30a32247c466891d09d635ac17c888880e707bc0468c5d0bfe15ac18240238d4618e477d82b501d6008c05080ab00e618042fe80f3090901ce31c86a3042609947624023804603ac17187bb0586086c11182b5058217fc0398efd18ba225402c8df5067101ce2f9860103de023420384290586086c11185ff0bfa) (ReplayFast.packedGroup 6 0x60c2828453094e3b62012c0251a5a31240978062804b01cc03f8c49008212b418780651ab6326c0c18125004a01a4027807c808301946ad807f105233740208d7b1da2112c6c1813d189101fe03f8cdd189204f42818d8280ff01046bd800919a501ce0208d7b00123124112805300e6360c257813d1bf63372039c0411af608942e38053189201cc0048c9b00ca356c02784570bd233740978d2d030639b46be848f00fb00d4441857b035501ce256830f186a0892020c08919360fe42568073072e312402080651ab601a401988830e3e1ca42af882e80e731246bb8c9b011a1cac3e087cb0faa214c844824b049e35946c28d750386226414d82431afe182c323406989223afc6c24065989204e4031ccdd0012042a027c06500c6013c34d8697012e2e7441d873280cb025c04c809b1d52326c62480931d6635dc031804f0d361a5c5ce883b1a5a04bc66e80ab04a60c1c6b2406389da01a46bd80651b0231240318d7d00760452031c4ff00c501a60328d8100d2124424780731b0901a60348d830a0634b40278c49025e33740738ea680d301a40278513189204fc257813d1ab60cc47208cdc80d3013c04d8099012635e403f8c9b00fa356c7598c491aee09fc0598d8300d205f40bf8d531a5a04f480c8cdd05d63c0a034cc49006a01a404180b11d2902ce6bc80930136026403e8d5b1d6635dc13f807f1936312401a8069010602c428181ed1a5901f603e8c4880ff031c6248d5b00fb032403e40639b06143424f404f80c6360c624804f1936031c09f8d5a809f31240318d8300ca360404b804f1af612bc09e807f19ba35f4286887a809f024c04d80990166356c7598c4900c6360c0328d81012e2e74257813d19ba21ec071850f0a1a14241f5804f01b235f2059cc4900c601f609f8d8280c7018c64d80bb1afa31240328d81091e020c05880b3006a1c7c39287290f3e01f42af84b081b335dc6b280951d02214a031c0c700c5032628181331a59018e6ad8063189102ee04d8b9d09fe114c1dc8f4e8157020c07d87d4812b31240ab8d64811b1c84059408380ca36040418d83088a3122041c0651b02020c3938d7b01131104624408380ca0c3a039c01f1af9019662480cf1ab6025c09f87330272360c66e850310f5018e39981390a063cbc66e405f8de61ad477286f0808b01142c0857d0f45011623f857f101900f61048134801f01144aa800f19823314031806515ca1a8c31b8be90dc21be4379890300be1ab402c803d0572062c31e8ee080cb00243ff800f00d6017c35080630de61b8431d818b03b639ac67f8ecd1981018e031800f15ca01ac02f86df00121ffc66286070bf200a4032856f01b501965738595001e330435882d900ca1e143c787970f4a1a2426c84db00e630c40c54073801e330416c8cc50a960dfc1bd890311fa0e1c6168c1d1c3e1d1c83183b703be075c7008b4480cb165448d804512aa33143f387f30b7616e42d181db07f233fc103818a80c71b6400487ff008a25540078cc1198a000c0c585f30c0217fc573891b00be1ac40df86cb103e1c5c046890306ee11ac2b7842b01b614fc28a84151b4a0f146b0813918c50116032800f00d6180c02f400f80c6003c37d805f008a062c3188ae51ada01ca032c5fd15c901160228ae5198a018c00786fb00be20e43198ced0caa1ffc162868103a21ba42b98cf0808b018c318800f812a017c0078ae70d521b2c40f8717103202ac4aa806300121ffc022818b05f62b945f4808d06ce240a022c09500121ffc02f800f15ce1aa4365881f12aa018c662863b01122b9406c8681008a0ab415281d107f233fc7288277023a1ba42378065046608dc116808308d603d40aa80308113025402f800f15ce1aa44aa8cc50d4637dc48180bb1b460224405400f8bf600243ff80ab00c6025402f85f315ca35b40c5863b0d0207440fe8cc50ade003a055c349012a017c4aa8063198a240c06482a5055602ec0c58ae50c7608840c08e5104ee1ba4113808301562b9c304804519060fe467f846f03ce019411984e101ea05540bd40ab812a017c2fd8ac70d9e20643f287f7015633fc7e1861307f211746ed8e8c815718ec05540c99206025402f895500c633140048735044608843ff80c915ca03646b68ae703161b0c2fd863b04ee047448d8ac70a92020c23f8c4f176a0ac476b8d908193025402f85f30c022b9c56385490d52302c6798139189d02ee5f4809500be25540318cc5054a0aac0c5803d0be607bc7288cff069e2b9a04ac5ff15ca255403180090ffe17e404a8903022e304c45388fd03163bb467f40958d42018c37986e11cd618ec0e681e30315018e031807380121ffa031c095031601cc57386d900c602ec001860315ca011402f40bb812a062c36c80bb00062b9205dc06300e62b9c04a818b18ba036c357837b11fa0b6c18c85950c0a246c20a840107fa180c02f86cb195e2aec612881903ae0a2c02d82010f2a20443ad874720bd018e0398ae7012a062c62e80db0d5e0dec47e82db0db2000c57285951fda077c0eb80630862181c02f86cb1c56011440c84e90f2a20443a384d909b61c1c02d805d1849018e04a818b0db20324031895500062b941bd88fd05b601cc5738fed03ae077c2ca82a718ba036c3578319198a246c20a83910176221444080ef07f2)))) (q (q (ReplayFast.packedGroup 6 0x17e44f340b1808a025c1ff80b1016a1fa43f587d30f1214bc080888d09d502d602283ff1fd217e44d440b1808a0ffc44b40978012274404b898c80ff02d414785b7001201fc4e8898d016217e408b8add03fe293203fc07f0932144c02286a107fe030c34286870b721fa43e984eb001e0404004885d037a26da03fc5b70d6a002418c80b101860b64170807e81631ad400480b113a1030e02280090186003c2fc856913ce340c4ef40c38932144c02282ff008a15740ed89a50bf215a44d48d03133502d660982908163042478b8a4c812f0aac17d81e30f4232aa03fcf17137d01160228ab10c0a252a027c56111750116022804f0c0233bc037c6f70005013e022804f02462ac4007806f00fe08d41bd806b029215b415b81030dd2218a03fc009065a1b2c40c8781152201ce10c8e7680df2b6c2b08944809f048404b4045824202c40378ac30c0204844d68a990556227c02281231636076c0398a3505b230c467a90af0f0a1e041c2838f071a12843b887f50e2e1e8412c8bff016a01fc31e86570cd62c7c2cb860f0b02013a03fcd25162e067c4a64073935a076c15583a500e6039c7ed82270dee095458b87710f4a3832039c9ad0c7a078a037c0b1008a048c0378d6d156201fc31e860100e62a4a03fc0c3074a3f6c30086f71ada2a4c03f8b10818735b402c860b0c022a4c51680930d5a0aac6b6889b06b238a438a81bf0d96202c33681d3051a0e3c40c882309221dbc3d38bff01861ce43b6822f1e4605b44a24073855604dc405406f930e01bc30089a680df02c4022806b130e01bc365881f0fe61afc17583a5001e1bdc2b4856d1fb618f409a8709068601cc0d881250dba0dd43d88fb0826b07ec107836d135101be35485fb1351011609081231562011430089ad163629940ed82db026901160918ab10c02051c6b68a93055601bc58c86bb008a0f2c09f8b1080df298444d8a93024601bc56d414793022634007832d1b9d04fe4c886ca826f01141e5406f81260b6c3548e2b0aba1c54405866d09ce0e2c1c4864100de302a058c123024202c41434097812e2532058c60101622c6c44e8137103a251436e81bd0abe2c4209bca2d1f6a2b6a058c0b100d628d416c89ad03b604d67f685fb094102c62c3863d06921afc6618135135a29940ed82db1cea3fb43c284a10fea424405841359ada22ec2b0898c8247002418d41218c0e2ac208ec8df16bd044e36a86dd07a63a3a087c5df0c11042656d806b15c60d5416d85f915ba42bc4c682c106fe3fb40e8863b1505041630380ec81df2d9c593813716a902ce2668635010203ba04ac6930dd61884264861f0ada393c11d8233047a1afc35e906d1f6601ac2b3815d204a0afc16e4093811a024c41e8559106d024e2ad856110f9008e5b28b5d0cca2da2002c6050c06001404985fd18ce008a049c603098e00146338377059e1c0c31985fd0cfa042c09380b2810f042c09380f8800b0b3c002800f098e119200ac39d0029008e0858104800b180c30280870216008c0028109021e144c48c809302be158c6e18095197a052c0f9410f821e0012084c0050212043e2c48cfc821314e455840238bee18142fe8603059e27742a980231cfe235c35485390d9220643f28fa303a208940848527028e15247fc90c0821b15245638bc2820f005c08340878bee17f41678703194e3cb47a383cd1066331c0c7808706660cc419a822504ea007428481c6810f063c0438c86820b1524563812719f9040e1d382310e1e056c1b840fd9dfa0aa207dc69d05e503e65af86e081eb103c0268d4e81e710bc33f40f185fa1ef2077c959090903b60048356817302e47b340e78d7e068a06dc55118bd03660db820281931cfc00740bf8862119a05dc0391b6e04b203fc2ab008901b612a806d1c9501a632b86bb00d201fa059cb5f07dd02c65458b1e813b027400740ab8d6a303a049cc47012500b620a802c812f1584571409595c614bc5614093924614bc499408d8ace003a045c4c7001d02260d381a503e20b1a03fc6a30cae07c435d807e810f048c07681048093012408740838caa1bd4319867d02c23f6a03fc5a50c560b94711908f0f5a41e47c28c030a0e0daa00ec02f003a07e203ec0bd1eae00e41f64073874a0dba037c0c31bad01a637c85c480cb13fc29f40638bee3d02027c06f091a375a020c4c1001d00662c2800e801b01946ad8041189212bc6c1813d19ba00640278183001a06a200cc0191b021304034404180ca356c027879c801b00340854025801201e40944019808235f42478025095a01946ad804f00d215ec03981a900c6312418780870032013c0328d5b00d201cc0d48063010e022c38283b1173a00940208d7d0496375413582671aee3a2c04a407380ca356c0c18d2d004a3124257812f0b1e337473883270215018e034857b008235f42478025095a01946ad81a518920c3c05f8063003339c47eb8cdd0032013409784b11af634b43e583db024a3964276841880c72e7402780651ab6009403481a5189202fc38283b1008235f4247805d04d637546b2826104ce018a034c0651ab6013c20b40639aee38cc6ba4041804a01946ad804f1892010466e806300d21e7425740698092044c0068dfa80c700940208cdd009237846248453095d010662480651ab604bc09e8d2d1b06) (q (ReplayFast.packedGroup 6 0x159c0088117063621c401e8f731c3e0b6402188b71326213c40882df0b42167c43b80128097002421085fd00620014001856703a2156401e81168007000c7d9804b0ada120c02984c9013603f2029c5670dee012c00280030ad23ecc24184c90102004408188230f4e18bc244856d0132084c1f48055070a1bc430d861701363acc13982b30dba014c41d8e63204d01563638055032a0c541db8a8080ab132414783b5054a0aa2001c5690dee000c04280890dee012c31d806f00da0044002856d00aa02343d9829f00b20eac1bc8099035202b414a863d0ace00ac21880450012317c08188190fee1f643ca831904961b1c11083531ca23a3436e845d098a156416b8117012234bc04a835f029624bc7c9892a812b02541ad8d510766353204ac5590eba0b442a78f93159d02463fb878101ea035c17b80f0811b15ac31d85670ef602ba044c055009618ec037806d01bd0216025863b00de01b402a86c7078101be85f802880db15ac37b8c710c7615b42b381411d6e0204732821280b3015402586f70ace00441bd8569074a0bac15b84a50de2042483e40559f56012c32a856b080a15b42b380b3015d012e035856700de0b72008c00f0022159c09140118d7e003c2b3801100963ed4438404b801e159c35a83fa8063001402c40118d6a076400780110bfa001435a86a70d761b2c40b800900621afc08b86f70ace1af4300804b0d96208c3d3881f0e2e03745ff8dbf032a12b44a9404b8fae2b545108af7143a077457082e909ea2faa01ec6cb1032207c3b78717007a38a4438403d92ce01b45104031801e01bc008c00f0ace1ad41fd800f0ace1afc0084005800a1be40018c5d001e001402a803d0b5220fc025808d0df20b2c2b6803107423adc6f685c31e2100c600285fd00aa00f42d2804b0b52023401886f9001218dc78a8ded013231e42c2858b20da01a6085802080ab012c01880050d461be41cf85fd0be6022402a8f14807b001431b8601012217240f086f9000a18dc0258069001e17cc2b682cb107e068401880e9011a317c35186c70a8a15ac15082e71a1202641d0803d010a048411240918df2001431b804b00d21804018800f107e023435186c703ea15142b5856d026a0b9c04c80850b8e121a044c04b000a023437c85fd01520902034c04b000a00c4351808d0df20ddc1cd890f01b61bc2025c005041600142fe90b700621a8c04686c70df2012c1bb839b1986029425286f101b61f240348601044237ac04880fa80d3001485b80a5073600c404686f91a460c8a025c0050b4e00c431b804b0df242dc35180690de2187c82283a309461eb41dd82d480d3002400280690096169c08c84210bfa02245108413012a0c7c2b481dc812b00142fe800914421b2440c878104e20bf2044c009011a0c6c002804b00d2169c08c8421011a21c4044808d001e09e42b480f3019207a40a140898d9620643c08e1f185a1e5431e808d20820224405824d0ab6091c526408980124302025c00503d6012c002808907e242dc26f832e81130fc400280690b4e00c435186c700121a7c17a81310c02122c02585690a921442025c005006218dc85b808d0df2029c822865d0dde0224691804b0139015604f81bc8063001400786bf0d7a1a4c04686f900120b2c31b8377107e01540d283c7078a05740948095080e10343e2810b204a00c404e81eb0412089204ec1a7034a085410940958c6e1724025858b1149015600286370d261bb402a85c90113088408e4055800a1afc37c82cb107e101c02a83770d7a0234004832f021641b462f902480ab003c2b680050812003c36386bb0d7e1be416586ed06ee18dc2fe86bd0d460234004815d00aa127423e82bb079a2464055810b0252048404a8cb5044e035a02ac6f90156164200ac4ab0de10016044809d011a015409b813f000a3d942c382950df21afc1cf8f1500aa0d2400a40058c0a001202ac0050c0a04fc37c800901121afc1cf85691e2a027c02a413f8bf6001207acaf315de34dc57840a1999203d2044c08d002301ac16e4005956202341d880050d7607c40088319073e161c84885e1182a108c1a48c2917c2140c5b7800d048a14e41c04011811a01ac008883f0d8e001437c85690112254c0f880a0800b1b1c3048ab1011a0024002834900d614e409f89e50ab2275209fc06b14f21b2440c8781027e051c0a2800e828f27dc7d688fe827f1e0400486c7024e39da002c0090d8e0014304413780d6004209ac009077e11c2092c6f90de20b4c76441218012042c1e183c519324304278411d843e0f32041c67b0ce6020a08bc00f0ace0a3a016c4ed0059042610781891d3d040e3678c5d0341024e04988da8183024c06041018126390a07fc0931d29039e0498fe68187024c72d40138126004a05ac0931c6102c608e8bc2812f076c659407f8da2098a039cfcb016200244e8807f012e011437986a1001e15a4565852300e6030c1fc8c3d124e042c526821903361e0c73b83870f0e284c38c834d0b7e161433a40738012003c2b48acb012e011437987e30fd61f343c4807315be168c05a407393a21a843178f2900e62932061cfe9016b17e456e40b180fe025c091804507fe1bcc3508009001e1584102852f0ad230f407f8d2f1f5213aa04bc009012e02c44b482ab001201141ff8f3b1fd2) (ReplayFast.packedGroup 6 0x42a4088876316a21edc23c8bd907c2124c2a284ed083d00d6351800b00222e8c00a86db07ce3c6c6648ef516a22e542e58110806710c400a8011088210ec0198b9f17423c6c61a801f16922e2c5d382811ed500ce21d8441006608845dd8c35177900ce00a8445088210c400586a30d421824019801d17221c9c5cb40338b9610ec222844108621a84854875b0e5200cc2798bd109fe1512019c6a30d421a942f4885300662d8c5eb812f0a8a140c5b840338d4a1a8c2f486db1e3606cc0008b530a0a04bc5a340158022002c00b86a30d422ecc5998b9b213e005438e8e45006610c4220843b175e2ec461a801f0c122e345db906a8067005c0058bb31666427c55880150e3e1ca400b803116ba04f409c812f176a2e045b5861d1d12005c5bd8b5d1696059c4178457175d00c6352810a802b005c352801500ce00dc0858b5c802b005c0198baf0d461b6c218844508762ed45d883e71e361cec0d98b5d0a0a04bc5b540118016004410e8bc08023087410b80170016015484f80110d461a843048431002a36ec5d68b8f175200d403e8bc50c160a7c83e401580061a8c35086090d422e3c00b8bad041a10c435186a50082010c00a82ab00622aa2021c0170dba1b5440a4015802e2eb43328bc508622e3c2f687230efa1c7c394804313c21bbc00a88531699005600b8bad0d161a4436a833d177200541d981911d522e0a021c017175a19945e2827f0dde2ee2020c5ed0e4a1e7c01c86a30d421a945108b2303b6357404784b28023015400585e5002100d601c86a50cca288414086a31aba40fc0ed872515e61e7c2ae84b6802317ec10e8010803b42cc5ca401180222ac200cc61b0275003623c90731679002e00784c1006a003400b86a30d422ac400c86090b9600745998b41165a010459c84351676177c2f28b43165e42a4088875b164a1efc03880cb08ea2cf40058b310532046a020cb2d002e2ccc35186db08fa00a4592800f10a612f4264872b032639a405790a9053a2cba00ec6a30d42003400c86090b962ac4020849b008e2e5c2218b91029e007427680510085011e558803500321a8c350800d0c12172c02085df0bca011c00780030ad214bc2918ad6808f126c02b8017176a2f7c5d280bd05020364088875b1cd22d4c3df80cb08ea3c6c5ed8bd1001612545d580c302e63ac2020cab1002e0104023804a80ab087459a4035806a116402a406b8d421632030c6a10a91016600b8bb1178e2e146e98b4e80ab00d4350803f8b0a152201ec6a11ec500d601a85fb007a00d42e5800d002e2ac4020803f1682012e5da8bd7086e2f4423e8b531786044410e8ba4807f2ac40068017008e2ccc59b8b3b04fe017421a8b3908e611f459e8b25092600fc05b82530eb205e46ee8b2a808f2ac400b86dd0d421b6c221843d179a2ec423e8277169e094c05f4041965a2e4c21e8b96807b00d434586d50bbe1bc201ac6a30d420104304403183b62722013c0271672011c596400d8442085c006401d8d461124736400d807a2eec59a8057002e2eb405e86a30d4a003413e8455186a012c5588cc9177a11cc018843d003a2efc01a8bc30496124c08f87591706065c0cc807a80a709f471f903e807b2cd401e86a1042e003402584511562110c5e1804f89fe161429f404b802e2eb405e8bc50d461a3434586a119622ef421887a8807b005c10b803d0d161a443528bad166a00345de80bd007609f421b83db156240fc2fd84590e3e1bbc19d8bb90096100c5d48e9910820c7406a8b6d032204ac276882b0161012e5e18b35086e00ec00b8bad017a2efc249828901fe13b40b984ef02522db201ec6a30d4211440874031977611f45a64027807600e45c84017802e00c435089190a8a013a00bc6dd0db600f400b821f03f9005e111803d00ea1b6c34680770c4a1b743488d6700e2005c01382a50d461a8435281f917522d345c786050bf60b24128885710a2368c42a403d80621a9401e804b079201e4022404b819a06a4111804a809f088c5e1403d8d4a042c01e8223198d00f6018819104462e0c36e86d50db62cd401e813910f603e2025c68b0d2206140c1833d008900f601e8b6c808b1a8c36e86d50d421b6c35280868087237c5ab4031806217ec11186a10ad20432018c031043e088c35186a10c121b7436a86db0d4a2e3c59a8039008613b407b812f01622db4282845908ae2ef45e081151775010e08580f8807b2cd40998b828063088c36d8b350cf618145e08ab1088a110421d8bc317762ef46138f1b0909004e5978b3b0b9e2d0a008cbc108762ef2002c0b704a60aba001c00f000617f4018400380221bdc00980050006002401882cb07060e94378863d0206207c38b8567007a045c021855b131a392c5704043916e392c498403d806215a42f98103102e1f5c2b385610ab2011449a80eb128d00c62b382dd0006040c40c80090ace0c6c17d80dc802701ac2b382dd0bfa159c7e580310dee0b2c002800300120e0c02180130079010e208836307a900f600186f70ace00140088009065a1b2c40c8781007a010c7b9804e808728040b289c4807b159c00186f7000a004408b8f731319004e002800300121bdc16583830062169c351862d1f660044210804b00c2078420382f10d3e13442ac86cb10321e042fe806b0062002400280030dee))) (q (q (ReplayFast.packedGroup 6 0x44291802d064a0c4412988b2802324e44738cb71171002e2ad88d1118e2364291802c80031bf424c8df9001217e410e822104461ad42ff856720d211f4264847b097a15a4005856d20da00ac136838300420024028801105460002008c1071d5d0006000801a801b0004254400b80023b1a003c0070007000c1fd40078c0617fc03982dc800b30f4000c0050c0a0002002c00b001e00145588007087a111400084c717a9002e0028ab1000e003c00084c7002e1b5436d867d003e42aa003c001011600145588001002e1b5436d867d167e10e421f8b3b003e2ce2002c00716821a840088b3b1562001459c8433007e2cfa002c00716821a8c27e80051d0e2ca2002c6a3000e2d040088b3b00ba005c59980010daa1b6c006847d009a11e433e8b3f081e0014852800b165a2cf42468017166600043318013002a2cc41a086ef0efa024c59b4015805e000414d864d0485004e0008663002e1b7436d824b0dd209bc05a817301c100360038017166600043318b25001a2d0c1408a75214a2cb2006cb250d46005c59980010cc61b7436d8673090a0fa466480a1165a29d413e827b165e006459840078d460034003801117a20f9c768873b16ee04bc5b340118002005c36a86db09fe004c2c281530cf9001e0068ab1002e1a842208011000e013c5da4007801a0004031800d156211040088001098e004c00a850d16ee13b43398bdf0502132c05e86a517b60f74003900b025e209c0774007892a129c00086630b9617943e18ba50c1a001c5d582831791005600085f71e9d004e35080648023000400b86d50db619f47a88bdc801b2ac4350801300220034220843717aa161429f850316e201ac0998b84801b2ac400886a1007e0032009c6a100262f5c01f86a10a92000400b86d50db619f43518029156216245c2801517a60fa423c873b1992034c5a78b63003a37a40b68058802b16245c2857b17aa000400b86d50db619f45d880bd00ae198c2468de30f8e03043778bc680271a8c27e86db00522ac4000843b002600542638589170e04cc7438b74802b1a8c36d8029156210ec030801397ba00043398bdf0996127434586910dba1b543508003024a020c3788eab0bba17dc5d285cf0941004685180e4801b2f345e7843b1671002e13e8055165d001600b909f018a2cca000c0390026002c0068033002a004435186a10d4a00040118221004a00145d14025802e199409c8b7f16fa00945c440238072088400080390026002c0068033002a00443528027002e1a94085802316ae009605d83190dde044a000c00b0d4a00040208015001600440008ba30072003401986a30d421a941108005972a02ec18c8126800300cc55885fb002a004c3328039002e002c006909f006600443508221006a019c38e8e4500022e9c5cc80bb063203b441f83bd179600c4181802316f2061c01285b509da237c5ef4001800200dc35186a10d4a235c4ee82cd0aa5000600b909f00ce1c8c3be86a30d421a94018800500022d5c46b89dd195e154a000c27d002e427c35080bb063203b41d882af0496093435186a10db61a94093800116b6031c20180a2800b09f403387230efa1c7c39486a1007602ec0028319076203b201dcb5702e202e201cc01300160054008868b0d222f043328bc50dde0cec02240378d4a009e0858b588027005c005800d213e00cc00a80110026009c01a80671f3e35743928ba3011e428201ac6a5006e00e40858b56804f1a8c35086a5049600d40018b231366009a01ac6a51442005c84f86a317462e2c2f681db0e4a2bcc3cf855d0971004e1108012804f1a843528a210d462c8c0138035207e014c38e80971c8a166c8534035806e00ec22340278d461a8459186a514423d243f5878913e20c02009c6dd0daa1b6c018801301f100360068031164d00360068013800627c2006c00d00161b6c2408033156217ec35280131676114c8338b4109da010a009c6db001a002c24480331562005459f85fb0cca2d0c2018b31214a2cb412680170dba09bc35280131ce243045934013801a2ce41ed800b167e123c36d848900662ac400a85fb0cca2d0c2018b31214a2cb41268011002e1b741378027165e06ec13e805b018a1a940098b271cf6012406a80e3181a0402009c6a521810036852800b15b20054008803315621b543508457089a2d0459d800d002600d402384ed09de00f427d8b0116520aac0c180251501011e5a086a50087237c0858b26807b005c36e86d50d421b6c27684ef1602268c59480c70306038413740359682005c0088b2d165e0054005868b0dba1b5435086db0d1e09dc5928253210e26c44d1812d0b2213b418c84f71f4100360198ab10022113459d8b2f165a06dc00a90a702221d8c59287b7001900ce00a801100161a8c350843100662cfc5978035167200f45968609036e172c85381110ec62c943db8f1b08f22cec59e848f08720f8420f8b4109da151201ec033214900d601990a5001600cc59f843316761a8c35084310c12177c5a184910b9610fc5a08015018a00445978017044a2cb401e80e7165205dc59585891bd500ce218800b0d4a00cc01a8bcf215610dc5ee8bd5007a2dd4097804182162d9201ac00b006610c401a8bd5087a2f7402082211781010635186a1001618242e5803517aa00445d18015172a) (ReplayFast.packedGroup 2 0x163038004800f053422d8ab0800b17e47a740019bf20d346fc84990ace088c1108001030e00142c5856b0bb6017c75482b30002126400285db0012180c2fc80d107060032002c6fd000212646fc8105001217e44fc81870352033c2b482211562067477985db1d52088c2ff8567000e0014005855b0e26)) (q (ReplayFast.packedGroup 1 0x159c00140018002001c29e85890a7617fc36880050012042c558807f09fa438466340078b0a00060008569000e2abc83684990012206c0344007800e) (ReplayFast.packedGroup 0 0x78001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24448 : (runProg 6 (evenMask 217) (s24448,get4 s24448 0) p24448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h68 h78 h84 h102 h106 h111 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24448 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),Z5435,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1728,(R Z6740 u68 68),Z1728,Z1728⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u102 Z289 102),(R Z4561 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1139 7),(R Z5615 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6896,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u12 Z456 12),(R Z4976 u78 78),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5792,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2221 111),Z7140,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z733 71),Z5227,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1544 126),Z6306,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2469 46),(R Z7592 u28 28),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5474,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1792,(R Z6759 u68 68),Z1792,Z1792⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z326 71),Z4650,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5635,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),(R Z6997 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z531,(R Z4999 u78 78),Z531,Z531⟩,⟨(R Z1363 u28 28),Z5850,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z7197,Z2250,Z2250⟩,Z3353⟩,⟨⟨(R u12 Z775 12),Z5280,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u127 Z1588 127),Z6422,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2522 57),(R Z7747 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4094 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,Z5500,Z1070,Z1070⟩,⟨Z1831,(R Z6799 u68 68),Z1831,Z1831⟩,Z2831⟩,⟨⟨(R u7 Z342 7),(R Z4932 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5680,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2067 102),Z7069,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5027 u78 78),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1392,(R Z6014 u68 68),Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u106 106),Z7267,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3427⟩,⟨⟨(R u1 Z828 1),Z5333,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1640,(R Z6550 u28 28),Z1640,Z1640⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4331 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,Z5560,Z1112,Z1112⟩,⟨(R Z1894 u38 38),(R Z6864 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2874⟩,⟨⟨(R u1 Z402 1),(R Z4952 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z5765 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z7101,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z653,(R Z5048 u78 78),Z653,Z653⟩,⟨(R (R Z1472 u30 30) u61 61),Z6138,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7470,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3505⟩,⟨⟨(R Z885 u20 20),Z5388,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),(R Z6713 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2646 116),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3829,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z944 84),Z5440,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1750 102),(R Z6744 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u116 Z2713 116)⟩,⟨⟨(R u7 Z305 7),(R Z4570 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z5620,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6903,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z4984 u78 78),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1325,Z5800,Z1325,Z1325⟩,⟨(R u111 Z2228 111),Z7151,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3318⟩,⟨⟨(R u71 Z742 71),Z5254,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1555,Z6346,Z1555,Z1555⟩,⟨(R u111 Z2487 111),(R Z7643 u28 28),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5479,Z1032,Z1032⟩,⟨Z1814,(R Z6779 u68 68),Z1814,Z1814⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1196,Z5641,Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z7040,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z544 u76 76),(R (R Z5014 u78 78) u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1372,(R Z5962 u68 68),Z1372,Z1372⟩,⟨Z2254,Z7210,Z2254,Z2254⟩,Z3373⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5287,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u127 Z1595 127),(R Z6454 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2541 121),(R Z7755 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5528,Z1075,Z1075⟩,⟨Z1845,(R (R Z6808 u28 28) u68 68),Z1845,Z1845⟩,(R Z2849 u63 63)⟩,⟨⟨(R u71 Z363 71),(R Z4938 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,Z5702,Z1223,Z1223⟩,⟨(R u102 Z2071 102),Z7075,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z599,(R Z5032 u78 78),Z599,Z599⟩,⟨(R u84 Z1425 84),Z6050,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2294 u76 76) u106 106),Z7283,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3443⟩,⟨⟨(R u65 Z849 65),Z5350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,Z6586,Z1649,Z1649⟩,Z2611,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4412,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5588 u106 106),Z1119,Z1119⟩,⟨(R u102 Z1900 102),Z6884,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4958 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5770 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2154 46),(R Z7108 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨(R u46 Z659 46),Z5200,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1487,Z6166,Z1487,Z1487⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7518,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3521⟩,⟨⟨(R u84 Z892 84),Z5398,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1692 65),(R Z6719 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2652,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5464 u106 106),Z958,Z958⟩,⟨Z1765,(R Z6750 u68 68),Z1765,Z1765⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z317 7),(R Z4580 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5625,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z6912,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z4988 u78 78),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1337,Z5817,Z1337,Z1337⟩,⟨Z2239,Z7163,Z2239,Z2239⟩,Z3326⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5271 u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1565,Z6370,Z1565,Z1565⟩,⟨(R Z2506 u110 110),Z7708,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4058 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,Z5484,Z1051,Z1051⟩,⟨Z1818,(R Z6785 u68 68),Z1818,Z1818⟩,(R u126 Z2809 126)⟩,⟨⟨Z334,(R Z4921 u78 78),Z334,Z334⟩,⟨(R Z1205 u20 20),(R Z5665 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2052 u38 38),Z7047,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u12 Z550 12),(R (R Z5018 u78 78) u106 106),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1379,(R Z5982 u68 68),Z1379,Z1379⟩,⟨(R u12 Z2258 12),Z7223,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3382⟩,⟨⟨(R Z809 u76 76),Z5296,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1606,Z6506,Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z7799,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5545 u106 106),Z1082,Z1082⟩,⟨(R u116 Z1850 116),(R (R Z6840 u28 28) u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u127 Z2856 127)⟩,⟨⟨(R u71 Z370 71),(R Z4943 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),(R Z5756 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2083,Z7081,Z2083,Z2083⟩,(R u116 Z3117 116)⟩,⟨⟨Z621,(R Z5037 u78 78),Z621,Z621⟩,⟨Z1433,Z6082,Z1433,Z1433⟩,⟨(R u111 Z2334 111),Z7321,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3488⟩,⟨⟨Z864,(R Z5374 u106 106),Z864,Z864⟩,⟨Z1655,Z6614,Z1655,Z1655⟩,Z2633,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4437,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,Z5595,Z1125,Z1125⟩,⟨Z1923,Z6888,Z1923,Z1923⟩,(R u116 Z2909 116)⟩,⟨⟨(R u65 Z430 65),(R Z4962 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5775 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2204,Z7120,Z2204,Z2204⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u46 Z670 46),Z5213,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1497 u125 125),Z6206,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7551,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3531⟩,⟨⟨(R u84 Z904 84),Z5415,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1700 65),(R Z6732 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2665,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1001 84),(R Z5468 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1787,(R (R Z6754 u28 28) u68 68),Z1787,Z1787⟩,Z2758⟩,⟨⟨(R u71 Z321 71),Z4614,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5630,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6955,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u12 Z500 12),(R Z4994 u78 78),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1341,Z5823,Z1341,Z1341⟩,⟨Z2245,Z7191,Z2245,Z2245⟩,Z3337⟩,⟨⟨(R u12 Z764 12),(R Z5275 u106 106),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1580,Z6398,Z1580,Z1580⟩,⟨(R u57 Z2515 57),(R Z7737 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4084 u78 78) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1058,Z5492,Z1058,Z1058⟩,⟨Z1823,(R Z6789 u68 68),Z1823,Z1823⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z338 7),(R Z4928 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,(R Z5670 u106 106),Z1212,Z1212⟩,⟨(R Z2056 u38 38),Z7055,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u12 Z557 12),(R Z5023 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1388,(R Z5998 u68 68),Z1388,Z1388⟩,⟨(R u12 Z2262 12),Z7244,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3388⟩,⟨⟨(R u1 Z817 1),Z5320,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6534 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7823,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5549 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u116 Z1861 116),(R (R Z6847 u28 28) u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2864⟩,⟨⟨(R u1 Z392 1),(R Z4947 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),(R Z5761 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2097 57),Z7095,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z646 u78 78),(R Z5042 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7407,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3498⟩,⟨⟨Z881,(R Z5378 u106 106),Z881,Z881⟩,⟨Z1659,Z6654,Z1659,Z1659⟩,(R Z2637 u52 52),Z3735⟩⟩,⟨⟨⟨Z247,(R Z4556 u106 106),Z247,Z247⟩,⟨Z1129,(R Z5611 u106 106),Z1129,Z1129⟩,⟨(R u102 Z1957 102),Z6892,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u12 Z443 12),(R Z4970 u78 78),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1296,(R Z5781 u106 106),Z1296,Z1296⟩,⟨Z2213,(R Z7129 u28 28),Z2213,Z2213⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u7 Z713 7),Z5217,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1533 126),Z6230,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u111 Z2449 111),(R Z7588 u28 28),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3547⟩,⟨⟨Z915,Z5428,Z915,Z915⟩,⟨Z1712,(R Z6736 u68 68),Z1712,Z1712⟩,(R u116 (R u84 Z2701 84) 116),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z5437,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1734 u38 38),(R Z6741 u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨(R u102 Z292 102),(R Z4562 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1141 7),Z5617,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6897,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u57 Z2945 57)⟩,⟨⟨Z459,(R (R Z4981 u78 78) u106 106),Z459,Z459⟩,⟨Z1315,Z5793,Z1315,Z1315⟩,⟨(R u111 Z2222 111),Z7141,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z736 71),Z5231,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1547 u78 78),(R Z6310 u28 28),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7593 u28 28),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5475,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1799,(R Z6760 u68 68),Z1799,Z1799⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z327 71),Z4654,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,Z5636,Z1177,Z1177⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7018,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z540 u76 76),(R Z5000 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1364 u28 28),Z5860,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2251 12),Z7198,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3357⟩,⟨⟨(R u12 Z777 12),Z5283,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u127 Z1589 127),Z6430,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2524 57),(R Z7749 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4096 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,Z5506,Z1072,Z1072⟩,⟨Z1833,(R Z6801 u68 68),Z1833,Z1833⟩,Z2837⟩,⟨⟨(R u7 Z343 7),(R Z4933 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),Z5685,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2068 102),Z7070,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5029 u78 78),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1393,(R Z6026 u68 68),Z1393,Z1393⟩,⟨(R (R Z2291 u76 76) u106 106),Z7268,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3428⟩,⟨⟨(R u65 Z843 65),Z5343,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1643,(R Z6554 u28 28),Z1643,Z1643⟩,(R u116 Z2589 116),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4342,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5563,Z1114,Z1114⟩,⟨(R Z1895 u38 38),(R Z6865 u68 68),(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z2878⟩,⟨⟨(R u65 Z415 65),(R Z4954 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5766 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z7102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u127 Z3242 127)⟩,⟨⟨Z654,(R Z5049 u78 78),Z654,Z654⟩,⟨Z1475,Z6142,Z1475,Z1475⟩,⟨(R u111 Z2428 111),Z7479,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3506⟩,⟨⟨(R Z886 u20 20),Z5390,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1674 1),(R Z6714 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2647 116),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z945 84),(R Z5444 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1751 102),(R Z6747 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2719⟩,⟨⟨(R u7 Z314 7),(R Z4571 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5621,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z6905,Z1977,Z1977⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z4985 u78 78),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1326,Z5802,Z1326,Z1326⟩,⟨Z2230,Z7153,Z2230,Z2230⟩,Z3319⟩,⟨⟨(R u71 Z745 71),(R Z5268 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1556,Z6350,Z1556,Z1556⟩,⟨(R u111 Z2489 111),(R Z7648 u28 28),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5481,Z1044,Z1044⟩,⟨Z1815,(R Z6780 u68 68),Z1815,Z1815⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z331 71),Z4712,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,Z5643,Z1197,Z1197⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7041,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u57 Z3021 57)⟩,⟨⟨Z545,(R (R Z5015 u78 78) u106 106),Z545,Z545⟩,⟨Z1373,(R Z5970 u68 68),Z1373,Z1373⟩,⟨(R u12 Z2255 12),Z7211,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3375⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z5289,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u127 Z1597 127),Z6478,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2542 121),(R Z7759 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4112 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5542 u106 106),Z1076,Z1076⟩,⟨Z1846,(R Z6814 u68 68),Z1846,Z1846⟩,(R Z2850 u63 63)⟩,⟨⟨(R u71 Z364 71),(R Z4939 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R Z5753 u106 106),Z1224,Z1224⟩,⟨(R u102 Z2072 102),Z7076,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z609,(R Z5033 u78 78),Z609,Z609⟩,⟨Z1427,Z6058,Z1427,Z1427⟩,⟨Z2295,Z7289,Z2295,Z2295⟩,Z3445⟩,⟨⟨(R u65 Z854 65),(R Z5353 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1650,Z6598,Z1650,Z1650⟩,Z2613,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4416,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5589,Z1121,Z1121⟩,⟨(R u102 Z1902 102),Z6885,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4959 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R Z5771 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2160 u58 58),Z7110,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u46 Z661 46),Z5203,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1490,Z6190,Z1490,Z1490⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z7527 u28 28),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3522⟩,⟨⟨(R u84 Z894 84),Z5400,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1694 65),(R Z6720 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2655,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5465 u106 106),Z969,Z969⟩,⟨Z1771,(R Z6751 u68 68),Z1771,Z1771⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u71 Z318 71),(R Z4582 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5626,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),Z6913,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u12 Z496 12),(R Z4989 u78 78),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1338,Z5818,Z1338,Z1338⟩,⟨Z2242,(R Z7178 u28 28),Z2242,Z2242⟩,Z3328⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5272 u106 106),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1574,Z6374,Z1574,Z1574⟩,⟨Z2507,Z7714,Z2507,Z2507⟩,Z3589⟩⟩,⟨⟨⟨Z35,(R (R Z4081 u78 78) u106 106),Z35,Z35⟩,⟨Z1053,Z5485,Z1053,Z1053⟩,⟨Z1819,(R Z6786 u68 68),Z1819,Z1819⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u7 Z335 7),(R Z4922 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),(R Z5667 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2053 u38 38),Z7048,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u12 Z551 12),(R (R Z5019 u78 78) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1384,(R Z5986 u68 68),Z1384,Z1384⟩,⟨Z2259,Z7227,Z2259,Z2259⟩,Z3384⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5310,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1614,Z6514,Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z7802,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4238,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5546 u106 106),Z1088,Z1088⟩,⟨(R u116 Z1852 116),(R (R Z6841 u28 28) u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u127 Z2859 127)⟩,⟨⟨(R Z386 u68 68),(R Z4944 u78 78),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1228,(R Z5757 u106 106),Z1228,Z1228⟩,⟨(R u57 Z2086 57),(R Z7085 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3120⟩,⟨⟨Z625,(R Z5038 u78 78),Z625,Z625⟩,⟨(R u84 Z1435 84),Z6086,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2336 111),(R Z7322 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3489⟩,⟨⟨Z869,(R Z5375 u106 106),Z869,Z869⟩,⟨Z1656,Z6630,Z1656,Z1656⟩,(R Z2634 u52 52),Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4474 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5608 u106 106),Z1126,Z1126⟩,⟨(R u102 Z1951 102),Z6889,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u65 Z431 65),(R Z4963 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5776 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,Z7124,Z2209,Z2209⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z705,Z5214,Z705,Z705⟩,⟨(R Z1498 u125 125),Z6210,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7557,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3534⟩,⟨⟨(R u84 Z905 84),(R Z5421 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1701 65),(R Z6733 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 (R u84 Z2696 84) 116),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5469 u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1788,(R Z6756 u68 68),Z1788,Z1788⟩,Z2761⟩,⟨⟨(R u71 Z322 71),Z4625,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5632,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R Z6961 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u12 Z503 12),(R Z4995 u78 78),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1355,Z5826,Z1355,Z1355⟩,⟨(R u12 Z2246 12),(R Z7192 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3339⟩,⟨⟨(R u12 Z770 12),Z5277,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u127 Z1583 127),Z6406,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2516 57),(R Z7741 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4090 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1062,Z5494,Z1062,Z1062⟩,⟨Z1825,(R Z6793 u68 68),Z1825,Z1825⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u7 Z339 7),(R Z4929 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),Z5673,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u102 Z2057 102),Z7057,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u12 Z559 12),(R Z5024 u78 78),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1389,(R Z6002 u68 68),Z1389,Z1389⟩,⟨Z2274,(R Z7249 u28 28),Z2274,Z2274⟩,Z3390⟩,⟨⟨(R u1 Z823 1),Z5322,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1633,(R Z6538 u28 28),Z1633,Z1633⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4274 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z5552,Z1104,Z1104⟩,⟨(R Z1866 u68 68),(R Z6856 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u127 Z2865 127)⟩,⟨⟨(R u1 Z396 1),(R Z4948 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1242 57),(R Z5762 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2099 57),Z7096,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z647 u78 78),(R Z5043 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1461,Z6122,Z1461,Z1461⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7413 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3500⟩,⟨⟨Z882,(R Z5379 u106 106),Z882,Z882⟩,⟨(R u1 Z1663 1),Z6658,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2642 116),Z3756⟩⟩,⟨⟨⟨Z268,(R Z4558 u106 106),Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5612 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1962 102),Z6893,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u116 Z2923 116)⟩,⟨⟨Z446,(R Z4971 u78 78),Z446,Z446⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5783 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u47 47),(R Z7132 u28 28),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z716 7),Z5218,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1535 126),Z6250,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2454,(R Z7589 u28 28),Z2454,Z2454⟩,Z3548⟩,⟨⟨Z917,Z5431,Z917,Z917⟩,⟨Z1714,(R Z6737 u68 68),Z1714,Z1714⟩,(R u116 (R u84 Z2702 84) 116),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),Z5438,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1739 102),(R Z6742 u68 68),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R Z294 u78 78),(R Z4563 u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),Z5618,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6900,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u57 Z2946 57)⟩,⟨⟨Z465,(R Z4982 u78 78),Z465,Z465⟩,⟨Z1320,Z5797,Z1320,Z1320⟩,⟨Z2224,Z7145,Z2224,Z2224⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z739 71),(R Z5248 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z6322,Z1553,Z1553⟩,⟨(R u111 Z2485 111),(R Z7596 u28 28),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5476,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1805,(R Z6763 u68 68),Z1805,Z1805⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z328 71),Z4666,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z5638,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z7027,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z541 u76 76),(R (R Z5012 u78 78) u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1365 u28 28),(R Z5954 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2252 12),Z7203,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3359⟩,⟨⟨Z794,Z5285,Z794,Z794⟩,⟨(R u127 Z1592 127),Z6434,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2535 121),(R Z7750 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4103 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,Z5509,Z1073,Z1073⟩,⟨Z1836,(R Z6802 u68 68),Z1836,Z1836⟩,Z2838⟩,⟨⟨(R u7 Z344 7),(R Z4934 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),Z5690,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2069 102),Z7071,(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5030 u78 78),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1421,Z6030,Z1421,Z1421⟩,⟨(R (R Z2292 u76 76) u106 106),Z7274,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3437⟩,⟨⟨(R u65 Z845 65),Z5344,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1644,(R Z6566 u28 28),Z1644,Z1644⟩,(R u116 Z2598 116),Z3670⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4349,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1116,Z5564,Z1116,Z1116⟩,⟨Z1897,(R Z6874 u68 68),Z1897,Z1897⟩,Z2888⟩,⟨⟨(R u65 Z418 65),(R (R Z4956 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5768 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u106 106),Z7103,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 (R u111 Z3243 111) 127)⟩,⟨⟨(R u46 Z656 46),(R Z5052 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1481,Z6150,Z1481,Z1481⟩,⟨(R u111 Z2429 111),(R Z7491 u28 28),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3517⟩,⟨⟨(R Z887 u20 20),Z5391,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1675 1),(R Z6716 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u116 Z2649 116),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3832,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),Z5449,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1757 102),(R Z6748 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2735⟩,⟨⟨(R u7 Z315 7),(R Z4578 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5622,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z6906,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4986 u78 78),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1331,Z5809,Z1331,Z1331⟩,⟨(R u111 Z2233 111),Z7154,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3323⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z5269 u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1558,Z6358,Z1558,Z1558⟩,⟨Z2498,Z7672,Z2498,Z2498⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z5482,Z1046,Z1046⟩,⟨Z1816,(R Z6782 u68 68),Z1816,Z1816⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 Z332 71),Z4716,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,(R Z5663 u106 106),Z1202,Z1202⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,(R u57 Z3022 57)⟩,⟨⟨(R u12 Z547 12),(R (R Z5016 u78 78) u106 106),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1375,(R Z5974 u68 68),Z1375,Z1375⟩,⟨Z2256,(R Z7217 u28 28),Z2256,Z2256⟩,Z3376⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5290,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u127 Z1598 127),(R Z6494 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2544 121),(R Z7765 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4116 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R Z5543 u106 106),Z1077,Z1077⟩,⟨(R u116 Z1847 116),(R Z6818 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u71 Z368 71),(R Z4940 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R Z5754 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2076,Z7077,Z2076,Z2076⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z615,(R Z5034 u78 78),Z615,Z615⟩,⟨(R u84 Z1429 84),(R Z6062 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2304 46),Z7294,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3446⟩,⟨⟨(R u65 Z856 65),Z5361,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1653,Z6602,Z1653,Z1653⟩,Z2629,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4422,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,Z5593,Z1123,Z1123⟩,⟨(R u102 Z1903 102),Z6886,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4960 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5772 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,Z7114,Z2189,Z2189⟩,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨Z663,Z5210,Z663,Z663⟩,⟨(R Z1495 u125 125),(R Z6194 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7547,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3524⟩,⟨⟨(R u84 Z901 84),Z5409,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z6727 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2656,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z998 84),(R Z5466 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1773,(R Z6752 u68 68),Z1773,Z1773⟩,Z2749⟩,⟨⟨(R u71 Z319 71),(R Z4584 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5628,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z6922 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u12 Z497 12),(R (R Z4992 u78 78) u106 106),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1339,Z5819,Z1339,Z1339⟩,⟨Z2243,Z7188,Z2243,Z2243⟩,Z3333⟩,⟨⟨Z758,(R Z5273 u106 106),Z758,Z758⟩,⟨(R Z1578 u63 63),Z6382,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2509 57),Z7723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4082 u78 78) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z5486,Z1054,Z1054⟩,⟨Z1820,(R Z6787 u68 68),Z1820,Z1820⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z336 7),(R Z4923 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),(R Z5668 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u38 38),Z7049,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u12 Z553 12),(R Z5021 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1386,(R (R Z5990 u28 28) u68 68),Z1386,Z1386⟩,⟨(R u12 Z2260 12),(R Z7228 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3385⟩,⟨⟨Z811,(R Z5317 u106 106),Z811,Z811⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6518,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z7808,Z2556,Z2556⟩,Z3649⟩⟩,⟨⟨⟨Z88,Z4240,Z88,Z88⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5547 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u116 Z1856 116),(R (R Z6843 u28 28) u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u127 Z2860 127)⟩,⟨⟨Z387,(R Z4945 u78 78),Z387,Z387⟩,⟨Z1232,(R Z5758 u106 106),Z1232,Z1232⟩,⟨(R u57 Z2089 57),Z7087,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3200 126)⟩,⟨⟨Z638,(R Z5039 u78 78),Z638,Z638⟩,⟨(R u84 Z1438 84),Z6102,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7333 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3491⟩,⟨⟨Z871,(R Z5376 u106 106),Z871,Z871⟩,⟨Z1657,Z6634,Z1657,Z1657⟩,(R Z2635 u52 52),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4478,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5609 u106 106),Z1127,Z1127⟩,⟨(R u102 Z1954 102),Z6890,(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2914⟩,⟨⟨Z436,(R Z4966 u78 78),Z436,Z436⟩,⟨Z1282,(R Z5779 u106 106),Z1282,Z1282⟩,⟨(R Z2210 u47 47),Z7127,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u7 Z707 7),Z5215,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),Z6214,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z7568 u28 28),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3545⟩,⟨⟨(R u84 Z906 84),Z5424,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1703 65),(R Z6734 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2697 116),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5470 u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1789,(R Z6757 u68 68),Z1789,Z1789⟩,Z2764⟩,⟨⟨(R u71 Z324 71),Z4628,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5633,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6978,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u121 Z2963 121)⟩,⟨⟨Z512,(R Z4997 u78 78),Z512,Z512⟩,⟨Z1358,Z5832,Z1358,Z1358⟩,⟨Z2248,Z7194,Z2248,Z2248⟩,Z3351⟩,⟨⟨(R u12 Z771 12),Z5278,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1584,(R Z6410 u28 28),Z1584,Z1584⟩,⟨(R u57 Z2518 57),(R Z7743 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4091 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,Z5495,Z1064,Z1064⟩,⟨Z1827,(R Z6794 u68 68),Z1827,Z1827⟩,Z2825⟩,⟨⟨(R u7 Z340 7),(R Z4930 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),Z5677,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u102 Z2058 102),(R Z7058 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u12 Z561 12),(R Z5025 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1390,(R Z6006 u68 68),Z1390,Z1390⟩,⟨Z2285,(R Z7250 u28 28),Z2285,Z2285⟩,Z3417⟩,⟨⟨(R u1 Z825 1),Z5324,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1638,(R Z6542 u28 28),Z1638,Z1638⟩,(R (R Z2584 u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4284,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5553,Z1105,Z1105⟩,⟨Z1871,(R Z6858 u68 68),Z1871,Z1871⟩,(R u127 Z2866 127)⟩,⟨⟨(R u1 Z398 1),(R Z4949 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5763 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R Z7097 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z649 u78 78),(R Z5044 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6126,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7419,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3501⟩,⟨⟨Z883,(R Z5380 u106 106),Z883,Z883⟩,⟨(R u1 Z1666 1),Z6674,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2643 116),Z3760⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4559 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),(R Z5613 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1963 102),Z6894,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2928⟩,⟨⟨(R u12 Z452 12),(R Z4972 u78 78),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5784 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2216 111),(R Z7133 u28 28),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z719 7),Z5219,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z6294,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2465 46),(R Z7590 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3550⟩,⟨⟨Z932,(R Z5433 u106 106),Z932,Z932⟩,⟨Z1715,(R (R Z6738 u28 28) u68 68),Z1715,Z1715⟩,(R u116 (R u84 Z2705 84) 116),Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,Z5439,Z943,Z943⟩,⟨(R u102 Z1744 102),(R Z6743 u68 68),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨(R u7 Z304 7),(R Z4564 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5619,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6902,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R Z4983 u78 78),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1322,Z5799,Z1322,Z1322⟩,⟨(R u111 Z2226 111),Z7146,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3317⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z5250,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1554,Z6330,Z1554,Z1554⟩,⟨(R u111 Z2486 111),Z7639,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5478,Z1023,Z1023⟩,⟨Z1813,(R Z6764 u68 68),Z1813,Z1813⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z329 71),Z4686,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,Z5640,Z1191,Z1191⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7038,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3018⟩,⟨⟨(R Z543 u76 76),(R (R Z5013 u78 78) u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1370,(R Z5958 u68 68),Z1370,Z1370⟩,⟨Z2253,Z7204,Z2253,Z2253⟩,Z3372⟩,⟨⟨Z804,Z5286,Z804,Z804⟩,⟨(R u127 Z1594 127),Z6446,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2538 121),(R Z7753 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4104 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,Z5513,Z1074,Z1074⟩,⟨(R Z1839 u52 52),(R Z6806 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2848⟩,⟨⟨(R u71 Z362 71),(R Z4937 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,Z5691,Z1222,Z1222⟩,⟨(R u102 Z2070 102),(R Z7072 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3071⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5031 u78 78),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u84 Z1422 84),Z6034,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2293 u76 76),Z7279,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3441⟩,⟨⟨(R u65 Z847 65),Z5345,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,Z6574,Z1646,Z1646⟩,(R u116 Z2602 116),Z3689⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4359,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1118,Z5567,Z1118,Z1118⟩,⟨(R u102 Z1899 102),(R Z6880 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4957 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5769 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2149 46),Z7106,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u127 Z3244 127)⟩,⟨⟨Z657,(R Z5198 u106 106),Z657,Z657⟩,⟨Z1485,Z6154,Z1485,Z1485⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7508,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3519⟩,⟨⟨(R u84 Z891 84),Z5392,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1689 65),(R Z6717 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2651,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),Z5451,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1762 u106 106),(R Z6749 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z316 7),(R Z4579 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5623,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R Z6907 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4987 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1336,Z5814,Z1336,Z1336⟩,⟨(R u111 Z2234 111),Z7162,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3325⟩,⟨⟨(R u71 Z748 71),(R Z5270 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1559,(R Z6362 u28 28),Z1559,Z1559⟩,⟨Z2499,(R Z7693 u28 28),Z2499,Z2499⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3939,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z5483,Z1049,Z1049⟩,⟨Z1817,(R (R Z6783 u28 28) u68 68),Z1817,Z1817⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z333 71),Z4724,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R Z5664 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,Z7046,Z2047,Z2047⟩,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z548 12),(R (R Z5017 u78 78) u106 106),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1377,(R Z5978 u68 68),Z1377,Z1377⟩,⟨(R u12 Z2257 12),Z7222,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3378⟩,⟨⟨(R Z808 u78 78),Z5293,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1600,Z6502,Z1600,Z1600⟩,⟨(R u121 Z2548 121),Z7798,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4213 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5544 u106 106),Z1079,Z1079⟩,⟨Z1849,(R Z6835 u68 68),Z1849,Z1849⟩,Z2855⟩,⟨⟨(R u71 Z369 71),(R (R Z4942 u78 78) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1226 84),(R Z5755 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2081,Z7078,Z2081,Z2081⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z620,(R Z5036 u78 78),Z620,Z620⟩,⟨(R u84 Z1431 84),Z6074,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z7297 u28 28),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3447⟩,⟨⟨Z859,(R Z5373 u106 106),Z859,Z859⟩,⟨Z1654,Z6610,Z1654,Z1654⟩,Z2632,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4424,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,Z5594,Z1124,Z1124⟩,⟨(R u102 Z1905 102),Z6887,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u65 Z428 65),(R Z4961 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5774 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,(R Z7118 u28 28),Z2198,Z2198⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u46 Z665 46),(R Z5212 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1496 u125 125),Z6202,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z7548,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3528⟩,⟨⟨(R u84 Z903 84),Z5410,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1698 65),(R Z6731 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2657,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5467 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1782,(R Z6753 u68 68),Z1782,Z1782⟩,Z2757⟩,⟨⟨(R u71 Z320 71),Z4594,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5629,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z6936 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u12 Z499 12),(R Z4993 u78 78),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1340,Z5821,Z1340,Z1340⟩,⟨Z2244,Z7189,Z2244,Z2244⟩,Z3335⟩,⟨⟨(R u12 Z759 12),(R Z5274 u106 106),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R Z1579 u63 63),Z6386,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),Z7729,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4083 u78 78) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,Z5489,Z1056,Z1056⟩,⟨Z1822,(R Z6788 u68 68),Z1822,Z1822⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u7 Z337 7),(R (R Z4927 u78 78) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5669 u106 106),Z1210,Z1210⟩,⟨Z2055,Z7052,Z2055,Z2055⟩,(R u121 Z3047 121)⟩,⟨⟨(R u12 Z555 12),(R Z5022 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1387,(R Z5994 u68 68),Z1387,Z1387⟩,⟨(R u12 Z2261 12),Z7243,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3386⟩,⟨⟨(R u1 Z814 1),Z5319,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6530,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z7814,Z2560,Z2560⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4244,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5548 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1858 116),(R (R Z6844 u28 28) u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u1 Z389 1),(R Z4946 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5759 u106 106),Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z7091,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z644,(R Z5040 u78 78),Z644,Z644⟩,⟨(R Z1443 u76 76),Z6114,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7358 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3495⟩,⟨⟨Z873,(R Z5377 u106 106),Z873,Z873⟩,⟨Z1658,Z6638,Z1658,Z1658⟩,(R Z2636 u52 52),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4486,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5610 u106 106),Z1128,Z1128⟩,⟨(R u102 Z1956 102),(R Z6891 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u116 Z2916 116)⟩,⟨⟨Z440,(R (R Z4969 u78 78) u106 106),Z440,Z440⟩,⟨Z1288,(R Z5780 u106 106),Z1288,Z1288⟩,⟨(R Z2212 u47 47),(R Z7128 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u7 Z710 7),Z5216,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1530 126),Z6218,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z7578 u28 28),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3546⟩,⟨⟨Z909,Z5425,Z909,Z909⟩,⟨(R u65 Z1704 65),(R Z6735 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 (R u84 Z2699 84) 116),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5471 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1791,(R Z6758 u68 68),Z1791,Z1791⟩,(R Z2766 u125 125)⟩,⟨⟨(R u71 Z325 71),Z4641,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5634,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6988,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z519,(R Z4998 u78 78),Z519,Z519⟩,⟨Z1361,Z5833,Z1361,Z1361⟩,⟨(R u12 Z2249 12),Z7195,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3352⟩,⟨⟨Z774,Z5279,Z774,Z774⟩,⟨(R u127 Z1586 127),Z6418,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2521 57),(R Z7744 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z5496,Z1067,Z1067⟩,⟨Z1829,(R Z6795 u68 68),Z1829,Z1829⟩,Z2826⟩,⟨⟨(R u7 Z341 7),(R Z4931 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,Z5678,Z1217,Z1217⟩,⟨(R u102 Z2059 102),Z7064,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u12 Z564 12),(R Z5026 u78 78),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1391,(R Z6010 u68 68),Z1391,Z1391⟩,⟨(R Z2289 u106 106),(R Z7253 u28 28),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3425⟩,⟨⟨(R u1 Z827 1),Z5332,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1639,(R Z6546 u28 28),Z1639,Z1639⟩,(R (R Z2585 u54 54) u58 58),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4329 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1110,Z5559,Z1110,Z1110⟩,⟨(R Z1893 u38 38),(R Z6859 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u1 Z401 1),(R Z4950 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1245 57),(R Z5764 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),Z7099,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3208 126)⟩,⟨⟨Z651,(R Z5047 u78 78),Z651,Z651⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6130 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7449 u28 28),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3503⟩,⟨⟨Z884,Z5382,Z884,Z884⟩,⟨(R u1 Z1668 1),Z6698,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u116 Z2645 116),Z3762⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4560 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),(R Z5614 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1969 102),Z6895,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u12 Z453 12),(R Z4973 u78 78),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5786 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u111 Z2220 111),(R Z7136 u28 28),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z722 7),(R Z5225 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),Z6298,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2467 46),(R Z7591 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3563⟩,⟨⟨Z935,Z5434,Z935,Z935⟩,⟨Z1726,(R Z6739 u68 68),Z1726,Z1726⟩,(R u116 (R u84 Z2707 84) 116),Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24448 ok24448)
