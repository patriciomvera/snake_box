import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s33724 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375481) (lf 7010555475006696325162) (lf 155653)) (node (lf 2885984291) (lf 7896107269240841109532) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 8412697192288196706376) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 6789167508031340363788) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 900818886352863243) (lf 909835982688829510) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 7822320301741961707564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 9150666042126304673878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792661942320) (lf 7453277320681902964756) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161191059) (lf 981894678989979720) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 9150503893848021368884) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 7453151213295266594824) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 87421711769747) (lf 1117012562409111563) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454634) (lf 1053967664244621366) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564368585) (lf 104462731952136) (lf 14564368585) (lf 14564368585)) (node (lf 3309887) (lf 7231952427191074488352) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 810733698323546123) (lf 7453313364872084783152) (lf 1597587)) (node (lf 6778298403) (lf 8634031075386093895708) (lf 6778298403) (lf 6778298403)) (node (lf 127008023060679) (lf 8412670172889455689804) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545429098538) (lf 108861046964236) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7527046280383705464964) (lf 1080962874132037639) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9150666053121420951658) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 114359142055956) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339626117) (lf 954875280248963148) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 8634103146174271488052) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 7674521149379438624776) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522841) (lf 10067099670) (lf 3522841) (lf 3522841))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 8855337977568157040698) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 6124985642184786214924) (lf 52232909938767) (lf 52232909938767)) (node (lf 3539277) (lf 7453232293481722200100) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 1053928084040663068) (lf 7969849224932702535736) (lf 11074117765)) (node (lf 810742502000967812) (lf 8634112140179386712092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 8412679184486756958292) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 7969669061156398088212) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695903) (lf 128651921014838) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 9150666019036560490540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1103475378200330276) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 6493974572352735019030) (lf 2023543) (lf 2023543))) (node (node (lf 117658348609670) (lf 1117004867103031372) (lf 117658348609670) (lf 117658348609670)) (node (lf 31339772698647) (lf 954873077803057206) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 6789122469836043321352) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522857) (lf 6272640667264605274138) (lf 3522857) (lf 3522857))) (node (node (lf 87971467526284) (lf 7822194192156302082076) (lf 87971467526284) (lf 87971467526284)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 7453160222693544607756) (lf 7181492323) (lf 7181492323)) (node (lf 3539291) (lf 7453367401470543560740) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598025) (lf 954857688331354156) (lf 12348801080) (lf 598025)) (node (lf 3825524773) (lf 8855247897879028072492) (lf 3825524773) (lf 3825524773)) (node (lf 972891882211819656) (lf 9150621005030519259220) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175194343) (lf 7010483405318030360596) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 1035930175722176523) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 8855274923874838855732) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 5903588682303826657288) (lf 14027448521) (lf 14027448521)) (node (lf 136905708437688) (lf 7969741119849947774998) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5973155861) (lf 981902375839809622) (lf 5973155861) (lf 5973155861)) (node (lf 466997) (lf 1035944469373550646) (lf 466997) (lf 466997)) (node (lf 1777753) (lf 7010528434717234380808) (lf 1777753) (lf 1777753)) (node (lf 3522869) (lf 7453340374375221149722) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 9150395794262824747036) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 8633995070778330677320) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7010483400919983849484) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359083) (lf 7453340380972290916390) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 7453313361573549899818) (lf 1106053)) (node (lf 6644129827) (lf 8633977032190565351452) (lf 6644129827) (lf 6644129827)) (node (lf 8412670170696942895236) (lf 9150566955237920948296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 7674611223571009454092) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217805837) (lf 954862086377865268) (lf 13288325190) (lf 42334217805837)) (node (lf 102816082665643) (lf 8486403088396713525292) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 9150621008329054142554) (lf 1679437) (lf 1679437)) (node (lf 132507057660081) (lf 7674674278363839266836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 1026930675532202056) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 8634031088580233429044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107586579) (lf 81372987424776) (lf 6107586579) (lf 6107586579)) (node (lf 3326221) (lf 7674728322658879438870) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603027) (lf 1053967666459263076) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 1080990361923141686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1117012018962530504) (lf 7453376393276635529224) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3211591) (lf 7453340377673756033056) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 900805696441352220) (lf 104465416306736) (lf 872488965)) (node (lf 6778363941) (lf 8412679153700431380508) (lf 6778363941) (lf 6778363941)) (node (lf 8486466154191170060422) (lf 8043744298613848326220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407546245323) (lf 118756651761676) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187979) (lf 1116991672695062580) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458380) (lf 8634040091381441675308) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 1103492968507588616) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 6051225692985136201750) (lf 2007219) (lf 2007219))) (node (node (lf 810733704834072708) (lf 1026932874287022156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387137825643986964) (lf 8855473082258443518004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 8781325793804024987656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3375389) (lf 6789122479731647971354) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635348) (lf 1117021359509012586) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819243169) (lf 8855355991966666555450) (lf 12819243169) (lf 12819243169)) (node (lf 1576312102153994270) (lf 7305577262904345001996) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3391829) (lf 7010528450110397169700) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 107764488110136) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 9150638988642703196188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 9150548947436481200212) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175177933) (lf 6272586620770541846548) (lf 16175177933) (lf 16175177933))) (node (node (lf 1140957193) (lf 131950724382774) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 963869282075590708) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 16443031590) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 7969714098252183502870) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972877333) (lf 1026937272333533268) (lf 5972877333) (lf 5972877333)) (node (lf 93694038668630720082395158) (lf 1035937872303685686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 87970057289736) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309867) (lf 91269800181786) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 8855211860285916020764) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 8855464078357723643962) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 118758262374436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960357789828) (lf 1035922479140667403) (lf 7969903271426765963326) (lf 109960357789828)) (node (lf 3825524745) (lf 954857684640120876) (lf 3825524745) (lf 3825524745)) (node (lf 50032947060803) (lf 8412697199984778100822) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175194287) (lf 87970862596116) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879587985) (lf 1116994971229945914) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 7896107282434980642868) (lf 12819226795) (lf 12819226795)) (node (lf 132505178579145) (lf 7453115184498247565320) (lf 132505178579145) (lf 132505178579145)) (node (lf 1999084) (lf 7453250300183650320406) (lf 1999084) (lf 1999084))) (node (node (lf 5973155849) (lf 1080981565829988363) (lf 5973155849) (lf 5973155849)) (node (lf 16711622837) (lf 981902372551442486) (lf 16711622837) (lf 16711622837)) (node (lf 66526426882121) (lf 6789194527430081380360) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473719) (lf 7674755346455666966554) (lf 3473719) (lf 3473719))) (node (node (lf 2214846493) (lf 963856087936057372) (lf 2214846493) (lf 2214846493)) (node (lf 125907571876035) (lf 8043735289215570313288) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260036) (lf 6125057699778824273932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506539) (lf 107763280150566) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 107763548586026) (lf 1597573)) (node (lf 15235063971) (lf 8412634117704157593628) (lf 15235063971) (lf 15235063971)) (node (lf 56630151012419) (lf 9150611991234194735176) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108016365720846502) (lf 7453277316283856453644) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136398098442) (lf 981883684142137396) (lf 118760812511306) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 7822338316140471222316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8855473108646722584676) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124760752) (lf 7969849205141493235732) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3557007381) (lf 1053952271081603083) (lf 3557007381) (lf 3557007381)) (node (lf 3959873587) (lf 8412679166894570913844) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 6124994647185017716744) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 108861718052886) (lf 3260687) (lf 3260687))) (node (node (lf 120409073868947) (lf 1117018060974129252) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432179320012783646) (lf 1117024657037197366) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1558297154224209946) (lf 7969903241739952013320) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457353) (lf 7674755349754201849888) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483134469) (lf 954848892238331932) (lf 7969885249331675054128) (lf 2483134469)) (node (lf 55528357404677) (lf 8412697168098940895260) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535120453701) (lf 8855464088253328293964) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 6272568606372032331796) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695889) (lf 109960223064118) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1103466581033435156) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 6789095455934860443670) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 1035940073810214988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 9150666023434607001652) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 6272586614173472079880) (lf 119311307415701) (lf 119311307415701)) (node (lf 3490077) (lf 7969714100451206758426) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397525) (lf 1117024658043895920) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752126112) (lf 8634031091878768312378) (lf 12752126112) (lf 12752126112)) (node (lf 1704096) (lf 81373255860236) (lf 1704096) (lf 1704096)) (node (lf 3539285) (lf 6789194542823244169252) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 94567328563244) (lf 7969885253729721565240) (lf 319495)) (node (lf 6912663591) (lf 7379508371979579588652) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013063) (lf 8855419056655101018196) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906480301) (lf 7453178241490100633620) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731785) (lf 900822189384204346) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 1053941275965177908) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1103500669115629636) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 6493992586751244533782) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825393673) (lf 1053958868151468043) (lf 3825393673) (lf 3825393673)) (node (lf 93696104730989123407757334) (lf 981896874993221686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 7969732104954111623176) (lf 135804250415255) (lf 135804250415255)) (node (lf 3457325) (lf 7453250302382673575962) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 7379508363183486566428) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8855491099955487916090) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 7305604284502109274124) (lf 15772442819) (lf 15772442819)) (node (lf 3457381) (lf 93469628776486) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106507) (lf 1080958477897957420) (lf 108864805060676) (lf 106507)) (node (lf 1333096279248781348) (lf 1053936877918666796) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 120410416455883) (lf 8486529212276024311894) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 90169885884436) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 918844284206678088) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 8633977045384704884788) (lf 16040583343) (lf 16040583343)) (node (lf 16174948553) (lf 5682263782215928414216) (lf 16174948553) (lf 16174948553)) (node (lf 2015422) (lf 7231952421693516349462) (lf 2015422) (lf 2015422))) (node (node (lf 10330573028833030733832) (lf 1117010364661170262) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 32439015923739) (lf 1080981565829988406) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 7231952413996934955016) (lf 5973385289) (lf 5973385289)) (node (lf 3391803) (lf 7453223284083444187168) (lf 3391803) (lf 3391803))) (node (node (lf 10805829789) (lf 1116978477548355612) (lf 10805829789) (lf 10805829789)) (node (lf 117111747322053) (lf 8855392028460266979400) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820014244) (lf 7010501415318493364236) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3482023) (lf 7674755353052736733222) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 109960223064075) (lf 909820589526040618) (lf 1204363)) (node (lf 12013887651) (lf 7896161312436369653788) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 8855491107652069310536) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 7453313345080875483148) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 1035926879670681652) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 7896161321232462676012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1495237412451287052) (lf 9150666049822886068324) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 108861583835156) (lf 974899) (lf 974899))) (node (node (lf 83418980840616371454885892) (lf 1080973871060746312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148170899) (lf 8412697181293080428596) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 7010438362724686807048) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 111060741341206) (lf 3227927) (lf 3227927))) (node (node (lf 8043618171440365453450) (lf 1080990361923141643) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 14698561690) (lf 118756383326216) (lf 14698561690) (lf 14698561690)) (node (lf 3375437) (lf 10738188320) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 1026906486276390940) (lf 111062486171696) (lf 10000343173)) (node (lf 99517413499013) (lf 8486529180390187106332) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 8855491109851092566092) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458493610) (lf 7231799298206673846292) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 117657073008694) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8634112148975479734316) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1103469879971020826) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 7674539171474529533974) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 1080976070084001868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 1053944574500094006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098997070629994644) (lf 7453178234893030866952) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244321) (lf 6493992588950267789338) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 774704901438930972) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 8634040099078023069754) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 6272568601973985820684) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 96768029491236) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 900814492802809900) (lf 111063023042616) (lf 1368199)) (node (lf 126455045701766) (lf 8043591158634331406380) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502109321) (lf 8855464092651374805076) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076833871) (lf 6125039689778361270292) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436219409) (lf 963872584167505978) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 7822257255745224917044) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 16443441240) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 90170020102166) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825475605) (lf 1117009263874179079) (lf 3825475605) (lf 3825475605)) (node (lf 66524279136309) (lf 1117004865827602486) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068054) (lf 7453232278088559411208) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3391797) (lf 7453313352777456877594) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 8412526031313100505116) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 7896125307828606435400) (lf 55530505150531) (lf 55530505150531)) (node (lf 55531981545509) (lf 84671790792716) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408231) (lf 96768163708966) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155211) (lf 1116987274916986924) (lf 13154107460) (lf 1155211)) (node (lf 32438747504683) (lf 7822257251347178405932) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 8855473100950141190230) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211025) (lf 91269397528596) (lf 7584211025) (lf 7584211025))) (node (node (lf 82814444134824463330082835) (lf 954873077803057163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7583703085) (lf 8412634130898297126964) (lf 7583703085) (lf 7583703085)) (node (lf 8855378520966094717072) (lf 6493920521460625080328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195139) (lf 7969822184643240591382) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 1053962168901124186) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 1053962166686400566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 119311441764553) (lf 7969822176946659196936) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522875) (lf 91270202834976) (lf 3522875) (lf 3522875))) (node (node (lf 1319069) (lf 8855274910680699322396) (lf 1319069) (lf 1319069)) (node (lf 125907571875973) (lf 8486466154184659615816) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 90169349013516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473779) (lf 7969930279830390702118) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 7453277332776530870314) (lf 286739)) (node (lf 2886000675) (lf 8043681221830785957916) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 8486484168583169130568) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012120989734) (lf 7231889365801174908940) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 24740957921293) (lf 900818890849321012) (lf 111063962566726) (lf 24740957921293)) (node (lf 90068884532267570048622602) (lf 7896107278036934131756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478226456714) (lf 8855464095949909688410) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192107217) (lf 792714904586289172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403111059) (lf 981894679258415176) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 7896161325630509187124) (lf 16174686381) (lf 16174686381)) (node (lf 5839151171) (lf 7674512142180183867400) (lf 5839151171) (lf 5839151171)) (node (lf 3178765) (lf 855766398881218582) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 1117012563684425818) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 1080989262411497526) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885013) (lf 7453367386077380771848) (lf 16711885013) (lf 16711885013)) (node (lf 3326271) (lf 7453313356075991760928) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1597603) (lf 810733704162213916) (lf 7969822198936891752496) (lf 1597603)) (node (lf 29140078338083) (lf 8855392004271011168284) (lf 29140078338083) (lf 29140078338083)) (node (lf 118211393151171) (lf 8634031101774372962380) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545428901930) (lf 7674755338759085572108) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7527046286980976582794) (lf 1080962875676033076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 1103463281693196296) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 118757188632596) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 963882479503720524) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 8855464075059188760628) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522516036) (lf 7969669054559328321544) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195163) (lf 6125039693076896153626) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1080992560946429963) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 9150485882748046737466) (lf 12819325087) (lf 12819325087)) (node (lf 52232909938719) (lf 6272559594774731063308) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178833) (lf 91270471270436) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 1080949681536499740) (lf 104465953177656) (lf 13221601413)) (node (lf 1026919682631049378) (lf 8855473069064303984668) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 8486466160781729382484) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726093) (lf 675621314274443284) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695919) (lf 128652189450294) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907620) (lf 837768490630168628) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1103483074781839396) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 6789122477532624715798) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214780949) (lf 963886877550231636) (lf 2214780949) (lf 2214780949)) (node (lf 30239992635415) (lf 963880277192015926) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232641372183) (lf 7231844327605877866504) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 7231871359099246788634) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 7895981168451274506268) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 9150566947541339553850) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7674521151578461880332) (lf 15504023779) (lf 15504023779)) (node (lf 3162463) (lf 107763145932836) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79174032212100) (lf 963864887586111532) (lf 7453367415764194721854) (lf 79174032212100)) (node (lf 2617548809) (lf 9150395803058917769260) (lf 2617548809) (lf 2617548809)) (node (lf 972891882211803272) (lf 8855491114249139077204) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507192058063) (lf 7305631310497920057364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805715081) (lf 1053944576715079738) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 9150422829054728552500) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595529) (lf 6272523563778688778248) (lf 132505178595529) (lf 132505178595529)) (node (lf 1121531563521802424) (lf 91269531746326) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825475593) (lf 1026938371845161046) (lf 3825475593) (lf 3825475593)) (node (lf 8120639541) (lf 1053958868151468086) (lf 8120639541) (lf 8120639541)) (node (lf 48934106603593) (lf 7453250292487068925960) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359031) (lf 855768597904474138) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 837755296490635292) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150469) (lf 8855355999663247949896) (lf 55530505150469) (lf 55530505150469)) (node (lf 195719848296484) (lf 7305631306099873546252) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391851) (lf 7969849215037097885734) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 101166478721066) (lf 1138821)) (node (lf 11208532131) (lf 8855337961075482624028) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 8486529204579442917448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 7969759128750899150860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 963869282075574283) (lf 7969930299621600002122) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8633977040986658373676) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 8855491117547673960538) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124990160) (lf 7969822183543728963604) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 8781316786604770230280) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 107762206408726) (lf 3162383) (lf 3162383))) (node (node (lf 120409073885339) (lf 1080989262411497483) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 1117019159478976566) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 891787499318853640) (lf 1794139) (lf 1794139)) (node (lf 3227975) (lf 107762877497376) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 900805696709787676) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 6778429477) (lf 8634040082585348653084) (lf 6778429477) (lf 6778429477)) (node (lf 8486466157489772093574) (lf 8412679180088710447180) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407546245291) (lf 5682272796012252938260) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 1116991671687872523) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 8855401020266358947884) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 16442785800) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 6125012669280108625942) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 1026932871938015243) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387139475112755220) (lf 9150620987438333214772) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311307530437) (lf 5903651732698609958920) (lf 119311307530437) (lf 119311307530437)) (node (lf 3391773) (lf 7010483408616565243930) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635340) (lf 1117021358502264843) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416589985) (lf 9150503897146556252218) (lf 12416589985) (lf 12416589985)) (node (lf 14564335777) (lf 7453151215494289850380) (lf 14564335777) (lf 14564335777)) (node (lf 3424597) (lf 7453250307880231714852) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1105927) (lf 1116978477548142603) (lf 8781532985775163473976) (lf 1105927)) (node (lf 1026919682631049348) (lf 9150666010240467468316) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614661) (lf 8412697198885266473044) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175177901) (lf 6789095454835348815892) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 136348502523958) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 981883680853508148) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1103490772168654896) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 87970996813846) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780937) (lf 1026937269984591883) (lf 2214780937) (lf 2214780937)) (node (lf 93696104730989123407855654) (lf 1053952271081603126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 6272631650169745866760) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375405) (lf 6494019610548032061466) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 9150359765465805717532) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 9150611983537613340730) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 6493947545257412608012) (lf 15772475619) (lf 15772475619)) (node (lf 3375461) (lf 6494019617145101828134) (lf 3375461) (lf 3375461)))) (node (node (node (lf 109960827576454) (lf 1053936877918584843) (lf 909831584642318398) (lf 109960827576454)) (node (lf 3288637449) (lf 963864884029079596) (lf 3288637449) (lf 3288637449)) (node (lf 58829979623499) (lf 8486484176279750525014) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 6272631656766815633428) (lf 16040943847) (lf 16040943847))) (node (node (lf 14027071633) (lf 1116994970222805003) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 8043681235024925491252) (lf 16040452267) (lf 16040452267)) (node (lf 16174948557) (lf 7674476113383164837896) (lf 16174948557) (lf 16174948557)) (node (lf 16577847487) (lf 7453277321781414592534) (lf 16577847487) (lf 16577847487))) (node (node (lf 10330428900450144256008) (lf 1080981567642140758) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 16644513972) (lf 1026938369496236086) (lf 16644513972) (lf 16644513972)) (node (lf 5973401673) (lf 7453277314084833198088) (lf 5973401673) (lf 5973401673)) (node (lf 3506487) (lf 7969903251635556663322) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 1026906483658768412) (lf 2214830097) (lf 2214830097)) (node (lf 117111747289283) (lf 8412670170690432434248) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260004) (lf 6272631652368769122316) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539307) (lf 7453376409769309945894) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 7453376411968333201450) (lf 1204359)) (node (lf 11476983971) (lf 8633995046589074866204) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8634112164368642523208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 7969786150348663422988) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95118293082253) (lf 1026919677798285323) (lf 118761215164496) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 8043699245025388494892) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104516) (lf 9150621013826612281444) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132506990543024) (lf 7453367392674450538516) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5704491029) (lf 1053952273296474184) (lf 5704491029) (lf 5704491029)) (node (lf 3691405331) (lf 8634040095779488186420) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 6272568599774962565128) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 7674755344256643710998) (lf 3293455) (lf 3293455))) (node (node (lf 6862900449933387776138) (lf 1117018059967332363) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1432179319744348190) (lf 7527172404258653405242) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1558295504352788506) (lf 909801897828368392) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490121) (lf 909815091967901728) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630618117) (lf 963856091493089308) (lf 108863462883376) (lf 4630618117)) (node (lf 99517413499043) (lf 8634058096983858167836) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 9150611993433217990732) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 6493929535256949604372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 109960491499574) (lf 1302667) (lf 1302667)) (node (lf 130304007577771) (lf 9150566939844758159404) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062963875027697804) (lf 1103472078591655956) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 7010456384819777716246) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519248516) (lf 1053954470104891403) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 900822184887795766) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098997070630109380) (lf 6789095448238279049224) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3522845) (lf 87971265249306) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397517) (lf 1117024657037197323) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465954111648) (lf 8855392020763685584954) (lf 104465954111648) (lf 104465954111648)) (node (lf 14497218720) (lf 5682272791614206427148) (lf 14497218720) (lf 14497218720)) (node (lf 3359063) (lf 7010555471708161441828) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 837764098019508268) (lf 108863999754296) (lf 581639)) (node (lf 88859811120685952352403462) (lf 7527082324569524437036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125705) (lf 9150566961834990714964) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855504637150434525356) (lf 7969687075554907602964) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288473609) (lf 918836583665713163) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 1080962874132054068) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 16443277380) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 6789140491931134230550) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972877321) (lf 1080980467862077524) (lf 5972877321) (lf 5972877321)) (node (lf 1515577) (lf 1035940071326974006) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 90169080578056) (lf 135804116066455) (lf 135804116066455)) (node (lf 3506477) (lf 93468823470106) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 7822230220953321111580) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 9150639005135377612858) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 7453178237092054122508) (lf 15772442787) (lf 15772442787)) (node (lf 3506533) (lf 6789194543922755797030) (lf 3506533) (lf 3506533)))) (node (node (node (lf 221195) (lf 1116987273641295879) (lf 111063828348996) (lf 221195)) (node (lf 1333096278577676296) (lf 1080958476085542956) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 129206509478091) (lf 8634103164865969160278) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 6272640663966070390804) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 918844284475113544) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 8855337974269622157364) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 5903624711100845686792) (lf 14027399313) (lf 14027399313)) (node (lf 1949886) (lf 7305739397988488773654) (lf 1949886) (lf 1949886))) (node (node (lf 1269787) (lf 1026940568519524363) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 1117010363385823286) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120901717) (lf 7305739390291907379208) (lf 8120901717) (lf 8120901717)) (node (lf 3440955) (lf 7969732118148251156512) (lf 3440955) (lf 3440955))) (node (node (lf 1319071) (lf 7379535384781250838556) (lf 1319071) (lf 1319071)) (node (lf 125907840344261) (lf 9150539933640156676168) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 7305649320498383061004) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 7969903258232626429990) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1335435) (lf 126452897726475) (lf 111062083518506) (lf 1335435)) (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 9150639012831959007304) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 7674674273965792755724) (lf 1925227) (lf 1925227))) (node (node (lf 112711552966797) (lf 1053941277911760948) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 8043735273822407524396) (lf 1417261) (lf 1417261)) (node (lf 1495239061920055308) (lf 8855491124144743727206) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 7674755343157132083220) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1117002667811340360) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 8486484157588052852788) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 7231799291609604079624) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 8781559988681230073878) (lf 3293463) (lf 3293463))) (node (node (lf 8043618172539877081226) (lf 1080990363735162982) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564859) (lf 8412616119798322495546) (lf 1564859) (lf 1564859)) (node (lf 14698496154) (lf 9127575560) (lf 14698496154) (lf 14698496154)) (node (lf 3440973) (lf 6272640672762163413028) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 1035913683047514123) (lf 114361021104176) (lf 11074084997)) (node (lf 125906229502117) (lf 8634103132980131954716) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 9150639015030982262860) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062978719843958954) (lf 7305586274501646270484) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 119856096297014) (lf 1433735) (lf 1433735)) (node (lf 130304007577765) (lf 9150620983040286703660) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 1103472078994309146) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 693636812295585814) (lf 2007269) (lf 2007269))) (node (node (lf 86871553228934) (lf 1117004865827602439) (lf 86871553228934) (lf 86871553228934)) (node (lf 1098979476296204436) (lf 1080966172666970166) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 7969687068957837836296) (lf 1761367) (lf 1761367)) (node (lf 3227943) (lf 7010501423015074758682) (lf 3227943) (lf 3227943))) (node (node (lf 87971467575444) (lf 6862963500321660567580) (lf 87971467575444) (lf 87971467575444)) (node (lf 5033746499) (lf 8855401027962940342330) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 7453313358275015016484) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 918828887084204043) (lf 7969930289725995352120) (lf 1630343)) (node (lf 126455515504774) (lf 8412526040109193527340) (lf 126455515504774) (lf 126455515504774)) (node (lf 119311039013001) (lf 9150611997831264501844) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090855) (lf 6272613642368306118676) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940489) (lf 981886982677020730) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 7896044232040197341236) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 2007134) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 6789149499130388987926) (lf 2039929) (lf 2039929))) (node (node (lf 5972959253) (lf 1117009264881107028) (lf 5972959253) (lf 5972959253)) (node (lf 466999) (lf 963886874261880886) (lf 466999) (lf 466999)) (node (lf 9076770979996205891734) (lf 7969741112153366380552) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3424565) (lf 7674674281662374150170) (lf 3424565) (lf 3424565))) (node (node (lf 10805829783) (lf 8486313007608072929308) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 8043699260418551283784) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542276) (lf 8781343810401557757964) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424615) (lf 7453313359374526644262) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1269899) (lf 98965375074356) (lf 130855037943876) (lf 1269899)) (node (lf 58827831877675) (lf 8412553061706957799468) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416439491) (lf 9150621006130030886998) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584210993) (lf 6494019607249497178132) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 954873081494143048) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 8486421107193269551156) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 6789068426640514777096) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 828744801116946454) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 1080983764853276683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 1080983764853276726) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043093) (lf 101164197019656) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211583) (lf 7453250305681208459296) (lf 3211583) (lf 3211583))) (node (node (lf 1319057) (lf 9150422815860589019164) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 8634040106774604464200) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 8781388846397831544844) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506547) (lf 114360350015526) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548883) (lf 3424633) (lf 7969786166841337839658) (lf 548883)) (node (lf 3422871587) (lf 8412616103305648078876) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 8634058121173113978952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 7305676342096147333132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 42333143965709) (lf 918833285130780683) (lf 114362497499206) (lf 42333143965709)) (node (lf 90068884532267569981440010) (lf 8043681230626878980140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058123378647646346) (lf 9150612001129799385178) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192107185) (lf 96766955749396) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 1026930675263766600) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8043735278220454035508) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151123) (lf 7969660047360073564168) (lf 5839151123) (lf 5839151123)) (node (lf 3195149) (lf 104463671476246) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 1035953265466703883) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155389082) (lf 1117018059967332406) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762026697) (lf 7674728314962298044424) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 7969822190140798730272) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 85771235541020) (lf 101166881374256) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 9150539909450900865052) (lf 55528357404707) (lf 55528357404707)) (node (lf 7896134315035445444742) (lf 8855392030659290234956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630361895557480490) (lf 111060070252556) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046286980775231620) (lf 1080962874132037643) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 8043744281021662281772) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 1103469878763061256) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 9932881940) (lf 2007267) (lf 2007267))) (node (node (lf 117110136348821) (lf 963882479772155980) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 9150611980239078457396) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1531272257522515988) (lf 675614717204676616) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277083) (lf 6272613645666841002010) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1080992562758418538) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308721) (lf 8486421110491804434490) (lf 12819308721) (lf 12819308721)) (node (lf 12913148743045081579550) (lf 7010429357724455305228) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342673) (lf 8781397866791225835556) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 1080949679992307723) (lf 7453367412465659838520) (lf 11074183301)) (node (lf 1026915284114751620) (lf 9150620974244193681436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039095364) (lf 8634040113371674230868) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726061) (lf 82473304375316) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842271574581133446) (lf 131950455947318) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693907596) (lf 900818886352879668) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 16443015204) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7231844335302459260950) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675913) (lf 963886877818667092) (lf 1543675913) (lf 1543675913)) (node (lf 34638307581975) (lf 981894675969933366) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 7453205256490795139080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 7453232287984164061210) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 8412490002516081475612) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8486529196882861523002) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 6051225687487578062860) (lf 15772459235) (lf 15772459235)) (node (lf 3277151) (lf 7453376408669798318116) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 981879286095626284) (lf 7453376422963449479230) (lf 900799099506311300)) (node (lf 3825606695) (lf 837764092583657516) (lf 3825606695) (lf 3825606695)) (node (lf 1663051) (lf 9150639019429028773972) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 7453205263087864905748) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456905) (lf 1080966172666970123) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 7527172400960118521908) (lf 16040468655) (lf 16040468655)) (node (lf 16174948559) (lf 6789032397843495747592) (lf 16174948559) (lf 16174948559)) (node (lf 136905573990584) (lf 6494019608349008805910) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5972959241) (lf 1035945568885194763) (lf 5972959241) (lf 5972959241)) (node (lf 8120639541) (lf 1080980466318344246) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 765686709752250376) (lf 66526426882133) (lf 66526426882133)) (node (lf 3408183) (lf 107762474844186) (lf 3408183) (lf 3408183))) (node (node (lf 855771900802187414) (lf 900805692213346332) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55531042021381) (lf 9150503904843137646664) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497681093) (lf 7453205258689818394636) (lf 130307497681093) (lf 130307497681093)) (node (lf 3441003) (lf 104464745218086) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 7453340383171314171946) (lf 1204357)) (node (lf 11476967587) (lf 9150485866255372320796) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 8634103157169387765832) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941351) (lf 93467883945996) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000833945388945089052676) (lf 963869285632622644) (lf 936859779476357194) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 8855337969871575646252) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 9150639022727563657306) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124990128) (lf 101165002326036) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 1035937872303685643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 9150539922645040398388) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 5682272789415183171592) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 7453376400973216923670) (lf 3211535) (lf 3211535))) (node (node (lf 102815008776339) (lf 1080989264223535204) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 1080992560946430006) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 108860778528776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342663) (lf 7453376406470775062560) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 918820095219302428) (lf 7969876242132420296752) (lf 4630585349)) (node (lf 6778298373) (lf 8855401011470265925660) (lf 6778298373) (lf 6778298373)) (node (lf 8486466157489704943750) (lf 9150548943038434689100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307900137643) (lf 5903633724897170210836) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302673) (lf 1116991672963498036) (lf 1302673) (lf 1302673)) (node (lf 1351106279510409228) (lf 9150548925446248644652) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 1103466580496564236) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 6272586621870053474326) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519248530) (lf 1026932874555457612) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973740197) (lf 8855491096656953032756) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 6051225685288554807304) (lf 119311307530389) (lf 119311307530389)) (node (lf 3440925) (lf 7305631313796454940698) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 1117021359777448042) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12752191664) (lf 7896161328929044070458) (lf 12752191664) (lf 12752191664)) (node (lf 1769680) (lf 7674512144379207122956) (lf 1769680) (lf 1769680)) (node (lf 3473749) (lf 7969759141945038684196) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 7453376419664914595896) (lf 73735)) (node (lf 1368103) (lf 810742494550982700) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 8486484175180238897236) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676941) (lf 7010456383720266088468) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 136348770959414) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1026919677798301748) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 1103492971191943216) (lf 14027448519) (lf 14027448519)) (node (lf 7986667575) (lf 6125057705276382412822) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475607) (lf 1026937272601968724) (lf 3825475607) (lf 3825475607)) (node (lf 93696104730989123407855638) (lf 1080973869248479286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 6789140484234552836104) (lf 135804250415303) (lf 135804250415303)) (node (lf 3391789) (lf 6789167515727921758234) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 810733698457960476) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8634112156672061128762) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 6789095450437302304780) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 7010528451209908797478) (lf 3391845) (lf 3391845)))) (node (node (node (lf 109960827576452) (lf 1053936880133685292) (lf 111063425695806) (lf 109960827576452)) (node (lf 3825508361) (lf 981879282806997036) (lf 3825508361) (lf 3825508361)) (node (lf 58829979639883) (lf 8855419057754612645974) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 6493992585651732906004) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027202705) (lf 1116994971498381370) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 8412616116499787612212) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 76974940848136) (lf 14027432081) (lf 14027432081)) (node (lf 2015470) (lf 7969786155846221561878) (lf 2015470) (lf 2015470))) (node (node (lf 10330573028833030750228) (lf 1117010364392734806) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1531963) (lf 1035945568885194806) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 7969786148149640167432) (lf 8120901719) (lf 8120901719)) (node (lf 3522871) (lf 111061009776666) (lf 3522871) (lf 3522871))) (node (node (lf 1297054836638056464) (lf 1053928081825644572) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 125907840311491) (lf 8486457146985404858440) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 6493992581253686394892) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3285391) (lf 7969885243834116915238) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 7674755355251759988778) (lf 1335431)) (node (lf 12013854883) (lf 8855355975473992138780) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 96766418878476) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112710479126669) (lf 1026919680415924276) (lf 13959413840) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 8412634126500250615852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12248998395249496195084) (lf 8855491123045232099428) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 5704687637) (lf 1080973870792310856) (lf 5704687637) (lf 5704687637)) (node (lf 12550840499) (lf 8855401024664405458996) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 6493929528659879837704) (lf 14430134467) (lf 14430134467)) (node (lf 3358995) (lf 7969903249436533407766) (lf 3358995) (lf 3358995))) (node (node (lf 8043492070650799079562) (lf 1117018061242564708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 7822320309438543102010) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 120410684874907) (lf 111059801817096) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 111061412429856) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 981870490002604060) (lf 7969903263730184568880) (lf 4630683653)) (node (lf 125905692565667) (lf 8855419025868775440412) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 8855473095452583051340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690250) (lf 6789077440436839301140) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 112159514787894) (lf 1433739) (lf 1433739)) (node (lf 130303739125925) (lf 8855464070661142249516) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1103475377126588436) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 7231817313704694988822) (lf 1728691) (lf 1728691))) (node (node (lf 3691175955) (lf 1053954472319729740) (lf 3691175955) (lf 3691175955)) (node (lf 1098979476296319140) (lf 954865381221548086) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1098997070630109332) (lf 7010456377123196321800) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178785) (lf 6125057707475405668378) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 1117024658312331376) (lf 86322065875085) (lf 86322065875085)) (node (lf 12349472928) (lf 9150539925943575281722) (lf 12349472928) (lf 12349472928)) (node (lf 14497218720) (lf 6051207673089068548108) (lf 14497218720) (lf 14497218720)) (node (lf 3490135) (lf 7453277329477995986980) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 900814492534374444) (lf 8781541992974418231352) (lf 1122439)) (node (lf 95668720124038) (lf 7822230229749414133804) (lf 95668720124038) (lf 95668720124038)) (node (lf 119311039013061) (lf 8486529211176512684116) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 693635712783958036) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 918836587893719098) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 1116991671687888948) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 16443293766) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 7453223278585886048278) (lf 2023655) (lf 2023655))) (node (node (lf 5973155863) (lf 1080980466318344203) (lf 5973155863) (lf 5973155863)) (node (lf 3825655861) (lf 1053954470104891446) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068102) (lf 6272640657369000624136) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522861) (lf 7453277323980437848090) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 7896017197248293535772) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 7969687071156861091852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539301) (lf 7453277330577507614758) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 1116987274648551468) (lf 114362363281476) (lf 352267)) (node (lf 1333096279248764936) (lf 1116987273641377836) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 120410282221763) (lf 8855464093750886432854) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855513644349823500462) (lf 7453232284685629177876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 954873077803057159) (lf 1812111379) (lf 1812111379)) (node (lf 3288719405) (lf 9150485879449511854132) (lf 3288719405) (lf 3288719405)) (node (lf 132505178546321) (lf 6124985639985762959368) (lf 132505178546321) (lf 132505178546321)) (node (lf 991345) (lf 7453313350578433622038) (lf 991345) (lf 991345))) (node (node (lf 32437673631771) (lf 1026940571136852058) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629402) (lf 1026940568519524406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901705) (lf 7453313342881852227592) (lf 8120901705) (lf 8120901705)) (node (lf 3473723) (lf 7453232291282698944544) (lf 3473723) (lf 3473723))) (node (node (lf 10805813393) (lf 8043618171436002656284) (lf 10805813393) (lf 10805813393)) (node (lf 125908377215173) (lf 8043744296414825070664) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808365639) (lf 7453223273088327909388) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391859) (lf 909818390502785062) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1597579) (lf 774704900767711243) (lf 114360618450986) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8412670146501176623132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393167559) (lf 9150666034429723279432) (lf 118211393167559) (lf 118211393167559)) (node (lf 61030076604459) (lf 101164465455116) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 1053941275965161483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8412670155297269645356) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 9150639029324633423974) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 909808494898135060) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 1117002666804314123) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 8855419039062914973748) (lf 12550824083) (lf 12550824083)) (node (lf 8043744303020015894674) (lf 7305586267904576503816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3408153) (lf 114359276273686) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 1117019160485757030) (lf 1286173) (lf 1286173)) (node (lf 1564847) (lf 8486403096093294919738) (lf 1564847) (lf 1564847)) (node (lf 120410617757850) (lf 130851011411976) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457357) (lf 6789149506826970382372) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 1035913685531148316) (lf 118759067680816) (lf 13221568645)) (node (lf 125905692565637) (lf 8855464061865049227292) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 9150666036628746534988) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 7453160227091591118868) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 125351036895243) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 8855491092258906521644) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 16442933274) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 84672461881366) (lf 2007253) (lf 2007253))) (node (node (lf 963857191810515078) (lf 1117004866834595916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930791) (lf 1116994970222805046) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 693629115714191368) (lf 52232775721031) (lf 52232775721031)) (node (lf 3408169) (lf 7453223280784909303834) (lf 3408169) (lf 3408169))) (node (node (lf 87971467575436) (lf 7379472334386467536924) (lf 87971467575436) (lf 87971467575436)) (node (lf 5570617411) (lf 9150548933142830039098) (lf 5570617411) (lf 5570617411)) (node (lf 6778806339) (lf 6789077436038792790028) (lf 6778806339) (lf 6778806339)) (node (lf 3473755) (lf 101166076067876) (lf 3473755) (lf 3473755)))) (node (node (node (lf 139273) (lf 918828891312324652) (lf 114361557975096) (lf 139273)) (node (lf 1035923583015338118) (lf 8486313016404165951532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 8634112170965712289876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194347) (lf 6493974571253223391252) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 1026922976333217803) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 8412553066105004310580) (lf 7449600047) (lf 7449600047)) (node (lf 12396716465226540187664) (lf 5460866824533992112136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1693419988264353848) (lf 7305658333195195957270) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 3825377289) (lf 1117009263874179083) (lf 3825377289) (lf 3825377289)) (node (lf 8120639543) (lf 981901273039798326) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270018969750) (lf 91268592222216) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3473717) (lf 7969822186842263846938) (lf 3473717) (lf 3473717))) (node (node (lf 12819112095) (lf 8633886960198017777692) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 8412634141893413404744) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542244) (lf 6125039685380314759180) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457383) (lf 7969822193439333613606) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1400971) (lf 837768496066019380) (lf 7674755370644922777670) (lf 1400971)) (node (lf 58827831894059) (lf 9150422824656682041388) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314800843) (lf 8855491115348650704982) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 7010528441314304147476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 963880280480464968) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 8633995059783214399540) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839167571) (lf 7010429355525432049672) (lf 5839167571) (lf 5839167571)) (node (lf 3326211) (lf 101165136543766) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 1080983766665396314) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 1117012562409111606) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 8781478916191355863048) (lf 14564384969) (lf 14564384969)) (node (lf 3244351) (lf 7453277327278972731424) (lf 3244351) (lf 3244351))) (node (node (lf 1335331) (lf 7527172387765978988572) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 8855401035659521736776) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539315) (lf 118758396592166) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 96768432144426) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 8486403079600620503068) (lf 6644097059) (lf 6644097059)) (node (lf 8412634141899923931268) (lf 8855419050058031251528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42333143932933) (lf 954862082686615563) (lf 118760544075846) (lf 42333143932933)) (node (lf 96218878664867) (lf 8412616112101741101100) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478159274122) (lf 8634112174264247173210) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507191877809) (lf 7453313349478921994260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 1026930672914726923) (lf 14161207443) (lf 14161207443)) (node (lf 16174686353) (lf 8412670159695316156468) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 666607517949919240) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 7453367393773962166294) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 1053967664244621323) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 1053968763756265526) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711885001) (lf 107761266884616) (lf 16711885001) (lf 16711885001)) (node (lf 3547567) (lf 101165807632416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 7453340386469849055280) (lf 1089541)) (node (lf 3557138469) (lf 8043744272225569259548) (lf 3557138469) (lf 3557138469)) (node (lf 8486430125394151096454) (lf 9150539935839179931724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245347) (lf 114358605185036) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 81605370723245044590002182) (lf 1080962875944468532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 8412679162496524402732) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323589) (lf 1103483072902791176) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 5903651740395191353366) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 981896878281670732) (lf 117110136283269) (lf 117110136283269)) (node (lf 11363446580124630417428) (lf 8634112153373526245428) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1531270608053633044) (lf 82472499068936) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293467) (lf 6493974574551758274586) (lf 3293467) (lf 3293467))) (node (node (lf 10477894764999764770828) (lf 1117021358502264839) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819308705) (lf 8633995063081749282874) (lf 12819308705) (lf 12819308705)) (node (lf 1576312102422429726) (lf 7231790286609372577804) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3375445) (lf 6494019616045590200356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 1080949681804935196) (lf 7674728341350577111096) (lf 13221666949)) (node (lf 1026919682161262724) (lf 8855491083462813499420) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460469257547055112) (lf 8855401042256591503444) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175177957) (lf 6125012668180596998164) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 131948911968267) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 954862082686631988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 1103492970520854566) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 7453205264187376533526) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825393685) (lf 981901276328181844) (lf 3825393685) (lf 3825393685)) (node (lf 65424633159703) (lf 1026930672914726966) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 7969714090555602108424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260715) (lf 747682206847385626) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 8633850931400998748188) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 8634103149472806371386) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 6125012663782550487052) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 1026915279751708683) (lf 7674755366246876266558) (lf 900799099506311300)) (node (lf 3288653833) (lf 900814488306368556) (lf 3288653833) (lf 3288653833)) (node (lf 50033081294923) (lf 9150666041026793046100) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 7969714097152671875092) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940553) (lf 1080966174479351866) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 7822320306140008218676) (lf 11745452199) (lf 11745452199)) (node (lf 14027432137) (lf 7231754255613330292744) (lf 14027432137) (lf 14027432137)) (node (lf 2007277) (lf 6789167513528898502678) (lf 2007277) (lf 2007277))) (node (node (lf 5973155873) (lf 1080981567373705302) (lf 5973155873) (lf 5973155873)) (node (lf 991289) (lf 1117009263874179126) (lf 991289) (lf 991289)) (node (lf 5973401685) (lf 93467615510536) (lf 5973401685) (lf 5973401685)) (node (lf 3424567) (lf 108861986488346) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 954848888547098652) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 7896161336625625464904) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 7969714092754625363980) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457387) (lf 7969876236634862157862) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 7453367404769078444074) (lf 1335429)) (node (lf 12013838499) (lf 8043699236229295472668) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 8855464086054305038408) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846534) (lf 7010555458514021908492) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017446539126980612) (lf 981883680853491723) (lf 972888576495386698) (lf 81000834017446539126980612)) (node (lf 102816082649251) (lf 9150485875051465343020) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 9150666044325327929434) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919390896) (lf 7453340371076686266388) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1220629) (lf 1053952273028038728) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8043744285419708792884) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 7969885235038023893014) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 1117018059967332359) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 1117021358502264886) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 50033349713947) (lf 7674755336560062316552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408201) (lf 108862389141536) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 7453376415266868084784) (lf 1409392645)) (node (lf 55528894341157) (lf 9150548916650155622428) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 9150566957436944203852) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 6124994653782087483412) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433745) (lf 102263909990454) (lf 1433745) (lf 1433745)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697860) (lf 1103475376589717516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 6493947550754970746902) (lf 2023603) (lf 2023603))) (node (node (lf 954862087049461892) (lf 1035940071326973963) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 9150639001836842729524) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 6125012661583527231496) (lf 117112149942421) (lf 117112149942421)) (node (lf 3473693) (lf 7453205266386399789082) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305586188) (lf 1117024657037197319) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12752191648) (lf 8412670162993851039802) (lf 12752191648) (lf 12752191648)) (node (lf 1769632) (lf 7969660049559096819724) (lf 1769632) (lf 1769632)) (node (lf 3490133) (lf 93469494558756) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 810742494416699403) (lf 7674737348549831868472) (lf 188423)) (node (lf 3691372583) (lf 6862999537914772619308) (lf 3691372583) (lf 3691372583)) (node (lf 110514274869385) (lf 8634058127770183745620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 7305604288900155785236) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957261) (lf 900822189115768890) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 1035926877187260468) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 16443179064) (lf 16040730831) (lf 16040730831)) (node (lf 2040055) (lf 6272631657866327261206) (lf 2040055) (lf 2040055))) (node (node (lf 5972959255) (lf 1035944469373550603) (lf 5972959255) (lf 5972959255)) (node (lf 93696104703966975552176150) (lf 1117002666804314166) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 7453223270889304653832) (lf 119311441649815) (lf 119311441649815)) (node (lf 3440941) (lf 7010528444612839030810) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 6862999529118679597084) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9150620990736868098106) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 7010456379322219577356) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 7453250308979743342630) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 1080958476085461003) (lf 118760007204926) (lf 1138699)) (node (lf 3825606665) (lf 1026915279751790636) (lf 3825606665) (lf 3825606665)) (node (lf 99739700883462732043010058) (lf 9150566962934502342742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 7453223277486374420500) (lf 16040943791) (lf 16040943791))) (node (node (lf 7674638256168252833928) (lf 918844280247222279) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 8486403092794760036404) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 5534689829625983565832) (lf 132505178579089) (lf 132505178579089)) (node (lf 16510730430) (lf 96767089967126) (lf 16510730430) (lf 16510730430))) (node (node (lf 10330573028832359645192) (lf 1117010363385823243) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 34638576050203) (lf 1053959967663112246) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 96766150443016) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359035) (lf 6789140497428692369440) (lf 3359035) (lf 3359035))) (node (node (lf 10805829789) (lf 1080949679992520732) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182403) (lf 8634031099575349706824) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 6789140486433576091660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408241) (lf 108862791794726) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3342721) (lf 7969903260431649685546) (lf 1597575)) (node (lf 15235080355) (lf 9150503880653881835548) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 9150620998433449492552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 7231952416195958210572) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552868493) (lf 1035926877187244043) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 9150503889449974857772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920104460) (lf 9150639028225121796196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 107762072190996) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 1080973869248479243) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 9150548929844295155764) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 6789077433839769534472) (lf 14430134419) (lf 14430134419)) (node (lf 3227925) (lf 909809594409762838) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539944263818) (lf 1053968763756265483) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 7896107285733515526202) (lf 12819325103) (lf 12819325103)) (node (lf 14698561738) (lf 114358336749576) (lf 14698561738) (lf 14698561738)) (node (lf 3244363) (lf 118757993938976) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 1026906483658555403) (lf 909823888060923952) (lf 9463472261)) (node (lf 125906229436579) (lf 9150566931048665137180) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 9150621000632472748108) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690218) (lf 7010438369321756573716) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 116557561364534) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 9150611975841031946284) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 1103492969312894996) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1108019663920054450) (lf 7453178242589612261398) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5838921751) (lf 1080976068271767563) (lf 5838921751) (lf 5838921751)) (node (lf 1098979476296319124) (lf 1026922976333217846) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098995421161226388) (lf 7305604282303086018568) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211553) (lf 6272631660065350516762) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 6641602571436743295004) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 8412679170193105797178) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 6124994649384040972300) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 7969786163542802956324) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 900814488306286603) (lf 7674755362948341383224) (lf 1237127)) (node (lf 1035923583015338118) (lf 7896017206044386557996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 8634103163766457532500) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 84672327663636) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 954865384912748602) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 7379535397975390371892) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 16443326538) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 7969732112650693017622) (lf 2023639) (lf 2023639))) (node (node (lf 2214764553) (lf 1080980468130512980) (lf 2214764553) (lf 2214764553)) (node (lf 3825655861) (lf 1080976068271767606) (lf 3825655861) (lf 3825655861)) (node (lf 972895731106496662) (lf 6789149491433807593480) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3375413) (lf 7231952423892539605018) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 8043591149838238384156) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715075) (lf 7822338331533634011208) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876069) (lf 693631314737446924) (lf 1876069) (lf 1876069)) (node (lf 3359079) (lf 7969786164642314584102) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 1116987273641295883) (lf 118760409858116) (lf 614411)) (node (lf 1400875) (lf 7379535393577343860780) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 9150611998930776129622) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 7969741118750436147220) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 954873081225707592) (lf 1812127763) (lf 1812127763)) (node (lf 3288702993) (lf 8043699249423435006004) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 6272559592575707807752) (lf 16174948497) (lf 16174948497)) (node (lf 25770786928) (lf 7674674279463350894614) (lf 25770786928) (lf 25770786928))) (node (node (lf 32437539397651) (lf 1035947767908483083) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814563866) (lf 1035947767908483126) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564384981) (lf 7674674271766769500168) (lf 14564384981) (lf 14564384981)) (node (lf 3506491) (lf 7969741125347505913888) (lf 3506491) (lf 3506491))) (node (node (lf 10805813393) (lf 8412553052910864777244) (lf 10805813393) (lf 10805813393)) (node (lf 117111478853765) (lf 8412679177889687191624) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808365607) (lf 7969732107153134878732) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424627) (lf 111061815083046) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335443) (lf 774704907143184412) (lf 118758665027626) (lf 1335443)) (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 8043735291414593568844) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098570) (lf 7453340366678639755276) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7526974222789667537028) (lf 1053941278180196404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 8634031084182186917932) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 9150666050922397696102) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 111060607123476) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 1117002668079775816) (lf 117110136283283) (lf 117110136283283)) (node (lf 837768498751226002) (lf 9150566944242804670516) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 7453160220494521352200) (lf 1744981) (lf 1744981)) (node (lf 3490073) (lf 118757322850326) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236565) (lf 1117019159478976523) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564831) (lf 8633977048683239768122) (lf 1564831) (lf 1564831)) (node (lf 120410617757850) (lf 5534689831825006821388) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490125) (lf 7305658340891777351716) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 1053928081825431563) (lf 7453340390867895566392) (lf 10000375941)) (node (lf 125906229436549) (lf 9150611967044938924060) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 8043744303011894837332) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177963) (lf 7674521155976508391444) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433759) (lf 125353654517814) (lf 1433759) (lf 1433759)) (node (lf 130303739076749) (lf 9150638997438796218412) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 16442982432) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 6125039690877872898070) (lf 2007221) (lf 2007221))) (node (node (lf 117657878806662) (lf 1117004865827602443) (lf 117657878806662) (lf 117657878806662)) (node (lf 34638441930775) (lf 918844280247222326) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232641470535) (lf 84671522357256) (lf 52232641470535) (lf 52232641470535)) (node (lf 3457321) (lf 90170288537626) (lf 3457321) (lf 3457321))) (node (node (lf 86321998758028) (lf 7527046286976412385308) (lf 86321998758028) (lf 86321998758028)) (node (lf 6644359235) (lf 8412697184591615311930) (lf 6644359235) (lf 6644359235)) (node (lf 6778806307) (lf 7231799293808627335180) (lf 6778806307) (lf 6778806307)) (node (lf 3490139) (lf 7453340379872779288612) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899086345) (lf 954857684640038923) (lf 118759604551736) (lf 4899086345)) (node (lf 3288653861) (lf 8633886968994110799916) (lf 3288653861) (lf 3288653861)) (node (lf 972888033719779464) (lf 8855473099850629562452) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 6789122476433113088020) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879456909) (lf 1026922978950807610) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 8633913994989921583156) (lf 11879702699) (lf 11879702699)) (node (lf 14027448525) (lf 5682227753418909384712) (lf 14027448525) (lf 14027448525)) (node (lf 136905708437720) (lf 7453232285785140805654) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5972860937) (lf 1117009265149542484) (lf 5972860937) (lf 5972860937)) (node (lf 8120639543) (lf 1026937269984591926) (lf 8120639543) (lf 8120639543)) (node (lf 1108003719927611542) (lf 6494019600652427411464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3506485) (lf 828747000140202010) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 8855247889082935050268) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 8486421118188385828936) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 6272613637970259607564) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539303) (lf 101166210285606) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1663115) (lf 900818890580885556) (lf 7969903275824812474438) (lf 1663115)) (node (lf 58827831861283) (lf 7527172396562072010796) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 9150639020528540401750) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7583965233) (lf 93468420816916) (lf 7583965233) (lf 7583965233))) (node (node (lf 12013707411) (lf 963880280748900424) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 8855355988668131672116) (lf 16174686383) (lf 16174686383)) (node (lf 6107603027) (lf 7305577260705321746440) (lf 6107603027) (lf 6107603027)) (node (lf 3514795) (lf 7453340372176197894166) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 1117012563415990362) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 1035953265466703926) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 7453340364479616499720) (lf 16711885015) (lf 16711885015)) (node (lf 3277119) (lf 96767761055776) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 7822320292945868685340) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 9150548940839411433544) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219142) (lf 91268860657676) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3252619) (lf 130853024677926) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p33724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94e12987131faa3f3c6ac8f451dbe01d41b781cf01ee1c640bd8395033a01d416880dd0e363fd43a188110e1a0eda38dc07500f20a1414182010536453c7d0471986de01d41688718872b052c7ba41398e7604e438d91bd07291cee2d0918b07291c6639287ed0e8e0a0c0a5814505363dd48968e748e2747048e182d900e6073c80c90030823099c6b14253a376094c8e08fd51f9e35647a28edf1bfa0b4403a836f01a6073c014829f05061d0c3a488110f8e1c34383808b03423dd47fa83b7809a0b448d48ff102a616ac7f94253a38a46ec8c28073039e094c7ea8fcf1bfa0b441b7829f0efa0a0a129c1cf00e6014416c87131ad6400c7758e1106de080c07b80c900520a143a287430ffe204437d87190e761c34003813904a6029c1db84110a7617cc25c902f085b016c216471385b2073c039871320330dbc1018781850a1df63a188110ef60e52389cee91ac6034c80c80f705b201440e7807307261df43c087ff0f8e1c6438981390b42029a8c2d185238b3d148e1cd3904ce3d528c2d1c500e6073c8e181cf00e60b648c290031dd60dbc10180f702ff05fc8c6d1790509461616c8267039e01cc6b18d1f06de463407b918502fd471e32e86f2a38b47147a283451d6d471603981cf2382470e7ea8fcf1dbe37f4168836f01ee0a7c0bf828322f345e439251c1868a3bac1338d1ea37f03ac27c51bd8f8e1e028dac265236946ee7f091b9a04e46de1338d7ea36b09a46b551b3a042099c6ba51b18d5a1bc28d7d1ad1dbe0cfc7ed51ad868a0cf477a513181ca44c28a9d153050942ae03e90aaa357015401d8066a353036425f80a68e231c4405351a7806e430a8d2c03700aa44d28d1c03b218546860ce817aa33f00ec86b519d806e435a8cdc0ed099a03128a2d145011d466609d800d223901b601e806ca32f13c4349519583ce16c23cac8110f29464e03e82df0189120e03f8482860b0c14062448780fe121a8c8c4eb0d251376184867709b9463e014808e8e171c2c053518ba316029a3fac8130fea1a82865c045219546361b7838ea3171c443bfc7ed0efd44de00380a7226e1be28c4c7c70e9144e603e9138a30f0834162478d8f0a1e328c2c7810f8e1c9a8c1d11522b945168a280a6a3030834120517f8e1a029a8bec2e50d1545ee07d9126a2530164894475990261d623b8c8130ee145e63f68746a2ef01548bac0392239458602a91608f4b1e943c28708a2e70a048b8c08b22df1d243e38706a2db01e406f82b9229d45ae0888115144109561708254a2d31d7439fc7f10e7d02e605680b9228544a617091288f73204c3dc4805900e20128b3c713014d1ea640987a8a2cb0c3c1925163861e0dd28b0c0e52285457e0fc83b0a2bb0c3c191515b876a44b606e912ca2b3133c062515782f24542893c057224d45561998240a2a30c3c8a85153814e44dc3a15141809e029c8a08138a2a30c8c88783748edf20543b747598eb20c8a382c8110e0943de35090f70f95453e020809ca29b20443a1514b83f20ed28a4c1c50342451e053808d228b1c2c40787028e1f1c3c053478b8ffe1e2a8a1c03900c5450638c87ff0e1d44b603c81b7225944fe176913d80b2095289dc8110e4544e61068298a26f2044386419780f6065a89ac0db00c544ce07d813aa1ef20543f9509fa13e43dc3f2424b80fa092a898c03700c51f8e40987e284970ba414a42438486003c125512f88b244920cdc07b0206066a896c03f013944ae02c82ed2253082c12a512783c604ea892c05500d1448e02c82ed0416095a890c0110046090288fc03d216944760718062a23701ec0cd51198cc21bba3b6c6bd07e214ca380c7010ed9443e887876e842b085410b86b68dbf1ae42c286dea22f05e40d451159006444e4098758a223083c0124763902a1d8a887c8150ead443627f8524a21704dc1a65109861a09441a547f78fee1a82277c4ef0d1d1cb639687ab900e1eaa3dbc7b7102a1ca2883c6cf0ddd1c7e36786e18d721b8237fc6ff0e3d441636790f8a20701842b58d22a2031efc3e48776a1ff1e9c87ec8150f6d43ee0bc8378a1f31ae436f4f0f826e3c3a87bc8070fed43d63d387b3902a1eca879c383070a0c6c14950eba1d61ada878c32521df1cb43adc8070eb543b618382ff018943ae00f80210ba943a610d82eb0525439e0fa8095037943961748290a1c70b9c14950e18c9a0fec25750df8ac6437627e8522a1b700340108404a1b30e6c1c150d780aa039403150bb879242ea86ac07f09a20f2424350d3886e3632032c05501c60192868c3150669433e05b80bd0049083e10782110d6d155e36c855700b6134421350cd80b6134421250cb866604a2864c6490ca22ad2863c1010a39431635586b10ab1430e07190c180aa018a3e1c80f0f851b962c386e4a17f1ae436786e2a17b01540728066a17701fc268847e8abb15743568556a17315642ab86d9216d42ce03f83c3216542de266805b08960f0421350b580aa039c22b8064a1671274265847ea163145428b86b50d4e0cd4857c23f046e0092856c6a70dd142ae1758294a153084c14850a788d6188a3e6c8130f99429635390a38ca21ba2850c46b0b25427e2dd86a0a13b138427980c4a137042c0ca50998d621ab430a860f05de095284bc50f0a22009212ec21305ce0972222c40f0889) (ReplayFast.packedGroup 6 0x4e60eb81388fbb01c48a245578aae1562389c2d70e251f6e02d919a8faf01c48c747d1808a45523e7c44321a51b9635c86e4811f01c4047428180ea0a020bec07302f910560298414811701c4045441380a6104a20bc053082d11be03b846e811b01c4046409180e20242142c07505091f2602b91428f8f201c3fb47c5900e1f6a3b3c8070ecd1e1e40387ce8e9b204c3a6472b90261caa37dc7ff0df51c5e3ff87168e17203c38547798f0e1de23b0c7870ec11d563c387548e831e1c3a047338f0e1cca390c7870e411efe3e487be8f6b1f243da47af8f921eba3cfc7c90f3d1e4e3e487928e631f24398479d8fe21f9a3c8c7f10fb91e163f8879c8ef71fc43c847518fe21f4237ec8150df903e640a80f88e9320543f04745902a1f5a37bc7850ded1d0e3f687c48df3204437c46f7902e1bda350c7fd0d411c9e3fd86a08e2b1fe435046fd8fe61a8207cc71501f1001e37e80068df71bec00346f98df2001a386c36f039e0b5c1c746e3838a3d4212ac05904a91b7e36886de8be301f487445ef80fa438a2f6c07d21c917ae32690c888ff01fc23f40a580f20292050c079014117a635d85ea86731afc19c448180fe1202242c07f0909096602c825884af016412b425b80b2096a14cc07d05310a4603e8290852701f4149429580fa0a5229cc07d21510a5e03e82968a6b1af429a442780b6109a09dc0570275050602b814080d70154035409f80f2027a04ec0790139028e03c80a2827f015c09f413d80ae04f229bc6bb0bd114ce35d85f088a71aec2f6442b8d7617ba214c6bd0a71109635e853288231af429b406780aa019a19bc6bf066d0cee35f833a866b1afc19a43b78d721b8a1c9c07b2135065603d8194832701ec0c9419980f60662141c05b0851097602d842a84a7016c212417b8da243e2069c6bf21a102e61e490cc814f00ec85e406980b20972031c1b7076d000e17891588003018c0008fe1204e3d848068051059e01cc10180031f12071406a80b91c3e0a7c0d082810e861d2440887c70e1a1c1c053808b004e00a401980691afd02e68138453236d000e80682031ec201cc81382cf1fe23a3c0018e1f019a0a7c01781a322e5000e8dc80570725000603180b90006034c7aa8d6b199a3f548018e1100e6073c16c836f0406032414287490f8e1c9c8da877b20421e047be81a11ea20004740829b05423ed419987451fd5034e0bd828301a6094c2084745808a03ec02b813b027e02cc2a7854b0aa204bc1078531049200942e383d284a7080c13382d11a8a1d1467440d380e60b447e78d591eea37f41b780d3034200a414f825282f71d440bd8283998e3d120bdcff103b60b4402b81cf06de05ec09d82d1040603c438982671a02068c674417b80ea37f473a829f01ea068c141917902f53fc60ed838980ae44ca001c0b900c6000c7aa8d6b1faa400c03981cf06de013416c8203050a1d0c3a488110f8e1c3439383891efa03440538f511d0203ec02b813f206e131c817854f1fd7059481a4f5180e603d40cf817a8713015c0ed813b001a03c408280fb07122b7a001c0b900061d462088fce8e4b174401247238c861ba238dc75d0e331fc43a840038172018c39280030e32331a001c07505a2015c6ac8f451eea034c0e7836f02ae39d407d813b027e02b47fa8f5110221c8c3a182850e36000c8d04f51809a1c3405384c71fd6153c0b28ff28e4b02e403187250406076c168805702760034078810501f60e2456f8cc784ce34e265bc63f0d252b7e06e807906de1c4c0ce809f013a194437486bf0d7a1a9465b863b22d62b7a392c0b900c635647a281db00ae04ec078800d003e0dbc0e78cc701ba01d4168807904d63e841db819d02f61c943f6874705060a6c0508eeb848a3b7e32686e8876f037403c809f2146027205cc06300ae0edc7aa8fd5200601cc0e7836f05b2080c14287490f8e1c9c2298e110ef61e047be81a10e2603d405c8e808f03015c0ed813a8ef701cc07880fb02f6068c74043b780c60edc3bd901a817302e409d477b8e323db23a2c0cd053e0684000473b8e7606840cf8daa8e7737940d18e648e330b4403a820306de0a143a188110ef6073c1c8400180ea0dbc14287490f8e1c1c389800101151c4e03a81cf06de46340bd43b785a23f3c7a28075039e0dbc1db8f7501aa114c6fe829f03420a0c3a487c70e0e1c9c38c4453806e015c89a43b780ae076c8cc4253a2e20a0a031c25300c63f848138f61201a3bfc02882cf00e6073410183b71f1203548d28e1f053e068414087430e9220443e3870d0e0e029c0458027006601a6831805500d242d42279067097a41921dbc25f23463efa1c9c0372239018e0318f551faa400c7758073039e0dbc16c8203068a1e02031c2d1234a0edc02883931ea23ba470380cd04be3eac01d91a31ef6053c80b807300aa018c03480e708b2114c80a900f2026124401984bd22910e4e168807504060e4c75b8dc1039e0dbc066829f050a1d243e387070e4e1c4c76381a10e33022c000817a8e27468c12f8ed48727080c03a82d103a60d143898dd3053e0a043a188110ef60e4a389c34503a6080c03a82d106de1e021dbc2d100aa3f3c7a28edf1bfa01d40e7836f01ee0a7c14187490f8e1c9c0bd81a103463dd48ba8e74872b1944257425384a646ea0bfc07302fd)) (q (ReplayFast.packedGroup 6 0xa1606387c881af035c6c741e59f22080c8d2817e8273079409c91771a7104e609c81e59eea3fdc00081e51a723d648cf8fbe83cb3dd47fb800103ca0ea42d5877d233e469480990272121079600083a9004e00047fb87ed019e3dd43be919f050a07941308df4850b3fdc7ba91a50ef90a0622d806a8063009c000803103ce035c7c8919d1b1d00c601380311a8a46947c84031806204e67fb8139000100c601380010062009c7fb80010fda033c1d583a90efa467c76a91a51b56051c0f2413987560ea409c41e5a0ae033c70c4139a2ee1df2018cd45233a3e42013c027006204e4797815702ca052c7288f6b1d6e03ec8bd8451027d04e601880271fee000438684bf00023fdc013803120da0a04386813903ca03ec1c481651fc2080c02890cd027e0a14228c5510de10a1684784c7050a41fa1c4cfe1040601447c48f93219a131c7c6813f050b154c378413987123f8407682d50406014439d836f219a0a1425c91890e0e04e40b2814b1e2a3c5c26484c71e363c3417286870fb6114403c84f91b82122401481a1011904e61b782d50406014403a8ec702723e4a26ec5d30e490a06140870d097f45ec13484bf02960e9477a44bf874a3e0a140c70d05aa080c02880751fc21d1c05f80ad0c1603ec3bf906720d612fc8b3870b23121e8c140829b00c213723bfc20300a2433440b8165027e1dfc2a787e1097e131c83e47e1a11a12f4840477fa11612fc847460b8e1a07943a346058c0a182c35b47478712408439dcf8902963bfa386c20305aa1cec1d2870c8e771cec0ae81571f051cee73281631d0d1c367f090171d1e055c7c44031804e3fdc00090350002009c7fb803105aa080c1d483ab0e1a09a481f438f8d7a1ba2018c3a90756080c01890b5075600c410182d506de0a143a3877f039e0e3c1c2833d235a3a1c0ed813b01ea003456f4031a07e057474740279fee080c0008027006234e46a2817f0e7635d43be814d22f6347a39dcd390e760b540e290188e770e946bf4713885a11720bfcd451a0241940ac90d10fc100c600080e51fee1fc416a817f233e3cbc7288f3d233a374c0d2803082ff467c16a820302fe469439d8713006239bc7b881591f751c4e6d58e1902b237920bfd19f00aa44c439d8713074a388a013cff705aa080c0008e1f1fd6009a09cc0f7068a04e40bf4027804e41a469c50d1874a35d2834c3ab07521df2013c0271ca20eac7ac81610b563daa813d03f02c241a270fc0011fee0b541018e1f1fd745dc7f58d388efb35d416a82030efa35fa7f5c3a90e1a35fa70fc0011fee080c02887ed1c3e34e46c983a903a212fc8668d7e9c3f00047fb83ab233e387c7f54fbf84c23cf270fc0011fee009e1d5919f234a0ea416a90912026387c0138fbea027080c8098261204d388e70f80311f7d1c4e389902701ea00c46d547ed8406363c7b48e9b234e0ea471187ed20cd0f361e683cb0d6d433603a82d706de454a864c2e50de542f66ac8372a16b09a480950a9899a109a407c2bd101d426e7ca80cb1c493e467c880cb01ae388a7c8cde5019e3e423f0cd7f0fc23402848ce6f04c23a1a832cd01033e3512831c6670dd9413600c813aa073007c0945035875609a47ac502f8dae1bc2810cfe12041404e8098e18a04f37d43f68e6ea0430b5480cc203202f0dbc14287470efe0dbc1c850158c8618ea809c7ed1d0d403e33686ec9feb171429b4ff38cba18e276acef504c23b527f5cf3d04c23d62386c36f050a1c343a34fe1839e07147c4477d86de073c19e877c8e1b1dfc3864f7b8d121ba2386c3ab0e1a3fc48d74f758756000278cc64b058d39d61cc80c49b2319243744d6b857a1ba2663c12b026603fc19a48078772104a001c1e300ae000a000c0012071009e0d1803080033fdc000802704ca4022227c5c50c75024631f863a804f3fdc0008d6b1fee080c1678cc7053e0a048c480cd00ea01440008807038a06847f091670122009c01982651aea411488f9057097a413422791249ad709947ac4cc79fee000473a82651c310006000903880630a8401847fd8e221d0c2d44091805203243fe40019eea00047fb8d6b01223db206ac0d5034a00bc7bd409184ce024222ac30f06e5024680d8feb012238940178e9f22f63c62048cfeb004e080c0e2807301aa0b3c0288143029e3fcc6748d011b220a7c0d0803100660a046a78d83229a4624199853122fe1c1c0978091004212242028455198e363a7f9c14f004e38940199125212211648394feb859e080c7128fe181aa06847bdc29f0ff935ae0008d6b0002201c1d38f7a9efb102432684b29eeb39d481c4f61899a094a73ad1a51cea3fda7a8c3c108093a0601184069ceb099c6ca4e118d721ba26b5c3a71e5d35663bc86a0998f12fc6c948079fee00044038f9504ce09941018cc722ee3652666c3c10859331e16683a71c323a1c14f80cd034600bc3fe480784ce201c1d38265234e46ca40bcf91097e3e4a40ac3c1084d204e37e8756882b1e3420a4811899a10b2407c4ab0141201e8d28d4489d313a434947ff81c212a405042018c8a0b12018c03104021ff6045916f05010f1e1e383c50d6d1fee02082bf095a02823fcc2bf0dd11fde36b86ec8fe71d8c3ab47f1807243023f6c1a30fc11f9e01d90c080c700fc031477d8efa0a123f0c0f50e25) (ReplayFast.packedGroup 6 0x44d60bc89788b3f01fc03d85130b3d3fce03f817f10c9393603f807d1fe5378603c807b1b4b39346d28e6103463782899c7710ec939367268f2aa2630aec1844f2980f201ec7948dcd034a392a88ec7011019029e05383b4a1d31afc37450e58032002c35f86bd0261438e36983b6a1a71bd44734e4d9c9a06946e74da5833e06846d24de78346379a868c6470dd1433602180a08433086410d86b6a16f01dc261870a9e873d142478f42a16b00fc84dc0df05620282848c0e9211f077406244a389461ba2846c5992165422e26a825ca1030834148507da0fa35bc1348fd8a0ff38740178e8ca0fb09941378d5c86a3015c1a8506d8a261f823a3c5770a161d1a835c5bb0bc124a683588f107be24a2835c3e107b624126d3c48d0916369a834c7ab0fc9419e2dc85c11701419631e864308fd40fe36990358afe43e21a8c05b0ab90d261a4869906a140c6022812ea05b190c31b502b8c9e0282813c4ab1e194086084911aa0330c0432880970589405e0ef810302793cbe2688f2ea0270dfc2f6470d8112126c38681ac9fd70af406f80a09fc33f7419f8ee09f7f16e42ee4fbb8e8a1f2a7c9c5b90df93e462898598826703f40c9412d826600340964f8d8e5a06b27c4c50d0ed93e0e28684249eeb160c7634f718b0e3b1a7b1c63f0dd13cbe1e484269e37193c3744f178bb61e1c3f24f158c8e1a4a40dc5c9046a17a2206c81b0931100e201801108193c3607080a09e071d841914eff8d6610aa76ac7bd0f0a1262763c50d0a69399623c817e9c0f0c541c34dd78f521f342ed869b0a4535fe2868410933f0fec208499987ea10a24cbc4f10b690f1635885e90a6e01241e2840492ef142c29a49658e921d2a4a7c3fb085524be8879164921b0a341c348e18f561dca44bc5c50c6921a60fc83ae907711e42cb481b8e921e623f0c18b0b311f262e480248e0f048c20844958b92171c01243778a1a165a182c70706ee1ef43ce8655060a265c24a8999133e1f2432288688f930ddc3de871900e201d43bec2f905510c1603b80750c450bf617e8304892b1254383c3770f821de46bf86f2892b0ddc3de879d0ef90dde039807706ee13ec24a859312ed12563e483770d5a1bb432e86670cd21bc440d806f00e601dc03880750a32144c28d842d12ca12542cd848109d616c40ee87071bae37442a1813d1b65125628d86ad0dda199c33486f10b2a07843d180c5032613dc1bf85b10e0e381a1bbc7c9103601bc0398077112e253c24a883b0e7625dc2cc8377030a1e8c37943778716125441d87c9103601bc03980750b32062c0c288e10f461bb435187e106ed1e8e3348667018a07c427b85b0892b225c4a787c9103601bc03b80711cca25dc2cc87a309ae139427b84f109d6243449783db092a1e6c3d590df12ca1b5c37886ed03c2261633480c48f471f242d881e70f461f2403980710d461aec37689850cba06ac4cb872f0f3a205a44bc7c90d7a3b1c3e486bd112e1bb43338669103601bc0f885b103ef1a0c37441f183ee07c406248978d5e1af43e488971d8f20ec3d1c6e900e601dc03886490f4624bc3f587e90e661e7c24b81ab09ae465244bc6bd00e201d437486470c961e8c4c288690fd61d54155821f045e225c737c12506711f863e487750f3a1e8c37447db85e219d23e4c99900ee01c403a8e6512ee39bc49787db0b36165c35386ad0de21bb417886550fc2265c33a8623099e1fa42d6879f092e136448685870f911f860f082f1103601bc03b807100ea19b406286e90c56381c07087070b611f6e4cc87e10fb61bb4314899f8dea38444cf4e8f822e06b2743c75505551f864cc87e109a63a1a737c9990fc239bc2cb847908e22664743c67505e21f6c3784e6f8d5a1bc437682f11cde11e423886749cdf1ab437886ed05e2195427d8e6f129e01cc03b807100ea166c74389970cea188c26787e50fd616c42d687ab0e66079c2b0852307aa12c40d981ab10753a1e35387229cdf26643ed850d0b2e1af437886ed05e2134c33a86290dd1399603980770e76164c4a784fb0a02259436b85770aaa16b485b84249c470c0c1d84e1f8ede1ca26f2c28d0c6d35fe039807507160ddc1cd88e09aeb0a341c04d45861e0de2654c2eb15bf0834149481780ee01d43c447ed87361bc23f0c6ed0fb71b3c3e4c6f5133d1df603b80750caa19743be47a380ee01d4323863f130a265c3c4c5bb0c491dfe32586e88efb188c4cb4747824a14d239dc4ff0b251c96039807700e2069c24b870d8f0a1cba383c07901ba0312305c00d0481174e1e0844d04a5075e021809e83a7120c24383c3096d07461998045048d07360e981cd03a1074e0e98eb303aa3d8a0e9c1d3039e075c75d41d183a2073c78145538e0a1e2225fc6bf0d76091a25cc5cb0c69116e22d9031088240aa22dc435087640b2228c2e50d0e113e26786748713077c0818192850b042418a819283cb077c09d417f8a26165a09cc0fd03b206c40c940d78486091418b8336818f033c0198491011d0176320844e8063064c0cb810b0b2d0006000901a804f0c2406184f88003009c02e8027000204e40188d391e5e015406591311ba500c609c80271fee000401880d7018e45846a280cb19d200fc8b08ca9101e1ba206bc20302fe469484d40318272009c7fb80010062079414280d71a89))) (q (q (ReplayFast.packedGroup 6 0x22ec0bc8883116a02244a28dc4910702d400d913d053602a432686430c9222fc184888282e33f3c45980a90fe2006c14d87d1113222e40b888830c7e352c416892702f208a47574d4b80f234ec41a897d01120be41148dec9a7724c437a8846926301e403e807b02f202247578dcb053a37220b8c8b900360a6c3e880a90fe23f3c4598899016a01ec1d283090d0a18fc37786d502e220b4493893102f23c920b8c07d19fa09ec114817099fb01e403d8841107a02241148dc49173006c14d87d101521fc47e788b31132043c05a807f00fa22e41d283090c8e18fc49689751dd2262245cc89900fe01e403e807b07620e2c45c805d0c7e24b441c8975131a02240bc82f91b9522e603c807b117209ec4208935107a022475789459b8e098c66f48b986220dcc3bb87311172191c37a8944917320e445c8974928b211c4be88b980fa01ec0bc81ad1d663aba44cc29b016a02a432686430c920c24441888d8dea2632441c07d04523abc41e827b10f73e9c6a582671f3520f689a884082d745d40b5434d88d6187a0b8cfa91d9e0d147cd416b816a006c89e8369209a05ac0b8834d107a044443d483d80160da405490c1116601ec088887d112205e441e813702920514446857b1a7520f603d8eab1a1a094403088990dbe220a1a6c019001604a405a801b227a02a486088251046160c45c8833026e440c41589990dbe20e4123883d04560944766417182d60064005836902520d4c826807d00f605c4412882710460c4419287570ec6160c1a6883311731b4c87c434d86220d32459c07f00f63aa20b8c17102d600640058369025202d400d913d01524304826807900f622cc2c1897711b204dc7178cef233a099c1d58e32916705c40b5801900160da40948f75231905c60b5801900160da409480a921820d4c826807900fa01ec457887b11120c3c192875f0dfe1cc445c81710296160c6824171835205c40bc806111763dc445948b98ac2053c76381a902f222ea0b5c01900160da409480a921820d4c826807900fa01ec2cf816b115e209443d88b7061e0c943af87310f5e22244a291a7231622e403f84ff02fe22ea4a2c82500fe01ec0f381a902f222ec0bf859d117213ec8c44889a33246741d38e368b3f167c08981111111167e4118115106105ae0b5801900160da40948353209a01fc03e807b11ae20c44448311064a1d5c3b1918d02fe25141a6c6cd026e46641a6416b8032002c1b48129016a006c89e80a921820d4c826807d00f639dc413882306220c943ab875f0ec61ebc0b58cfd1cc233bc09b814f1066149427f859f10693986188814b02ca46641a686970a4933f672c8cf31c5a0d141338e61074a39720b5c31106a60da441183250ebe1bfc00c800b025202a4860807d00f6079c1d3816b00c220ac2c38cfd233539de00c800b06d204a405a801b227a02a48608353209a468443e830d064a1d7c37f87af2352079c1d583a702d60184468858719fa38bc1338e3299fb3a440a983451ced05ae0b58cfd068a33d28d4c07f00f201ec8ce813711b205fc46d84ff234f14940a7815319e5468600c800b06d204a487a918ca33b38ac6cf81a11c594636826835306d202d400d913d207e46328cdd1991c6d3a4667e81531d21463e81783a70b5d4636188807d00f6463c1928757231a466409b834512c205e472351999c620dbc715518f80f622444468179026e38aa8c6c3110ec61dbc1ba817912c2442e366910aa31713f48c4c5670a4934be476904d1a5e45d4426918582f245e64c190f580fe01ec2cd500d8d9a04dc2b381130a8a43d42924fcf8032002c0954ee984f611ac8068ee9068a3f3a8bac07900f607e40de51738b7609ec7a7c46b0c493cee2928f39864a3cd63b087b09e4f01e403d81bc9d670a8c7a54eaf80f201f403d8dc51e6e0a7c79c4ea98a1a1672697cd2f109a233405a801b227a3aa443c8eaf00f201ec0df833306d53abe03c807d00f60b041d581bc9d5302a40058ea921823aca754ceaf00f63cd47544eaf853601e400d807b0fa206fa754c29b00fe01e4005807d003601ec75487d1048a06e402e83a7135a09ec7a74d2f86a601fc005807d003601ec697829b1d5e3c9c10f9151115a0ccc122805d135a09ec7a783a71c913c9e7578d2f016a006c89e8ea9815201e4005807d00f643047598dc51e763aa479b8d2d053e0e941d3814b1e4d3ace03f807d00f608a44ca805d135a09ec69882631e813abe69788cd016a02a403f800b00fa006c03d8eaf227a3cd4114899500ba43044d6916f04f63d02697c8cd062221e46978eb2a2e314048504f359e6a0d147544d2f90f2233405a80a900f2002c03e801b00f63abc16083ab218244f48b78f231a5e052c755516f868a34341318ea89d5f02d400d913d0716233403c807b06d60ccc75783ab1e57459c1a28e2b1d4e06946d94eaf8152002c860807b205e25c409b8eab1a1a099c7574eb3815201e4005807d00f60dd43b987871a6a0b14160864f0c8a087c4ca9143135934d61d283ab1d664304795814b1a694136059904ca2cf01e403d8f231c8e06946e3515580f2002c03e801b0dd212fc16351538c960b128a7c27b06f218848a6c79d0ee945263a885daa28b08a47df4f5384f605e47a94f2584a23d22724c07900fa01ec6e48f25034a39228a1c5bb0bb9) (ReplayFast.packedGroup 6 0x1f400d807b1282022445b827b135a43d44c181790eda095c45dc5cb0cd618f245bc07900fa01ec8c28dc8916b0e2c459c6d52231226611485e290f701ec03c876d22ce3ca41a0887b1c55222603c807b10e2249c479858d1a1a3ae421f8eb490e321c46e1848b1b7d21c6246848f1e11217636886e090b30eec89b48519ebe3aec1a08f46907b02d400d913c904b05ac4668091209a21744128583217d209645b9175104a05e435c885101520064005807b107a1b3c1db85870256019c0898cf102a238aa3f8c57f21c505ae0b591750fe2209442c885da1ea22ea42cc17900f201f403d86f5119221b4461827b1b9202243e888b4907b01e403e807b1e9a373413d808911861c8c45a47f1a09a02440b587f1107920b628586d70ab11fc68ba882d0d7a45d437486f5116601e403d87f112fa05e442c827b134a190c49c808906ba373242cc07d00f621623f8c63f0c921fc241ec16b22ea2174048904d21ea20f437a807d00f61f44423897d134a05e413d8858907b1bd405b80b500fe01e400e807d003601ec41e893912fa02240bc8dc90eda09ec12b89a50cd6172c8328638907b21b43f8c88910e220f413d87f0911301f403d889906ba24d413d8f4c90e302d403c801b00f6022489e876c908f01fc03e805d00f20074005884690bb024441648478c86239a41ac6550de520b637a88470fa243d4416883510ba2104436c63f1c99217603f807d04f611ac1ae900890b30d747a647f180f201f4044835d1c011db66e68db30682371a22bc72703731ebc29141718f5e1c9a0b5c851012205ac1ae9175103e05c442e86f510e206e40bc8944837301fc03c801d001601ec6e68f59091e12347ab8f5b09e210120b8c7d10dea21c20b5c85101224134459886500fe01e403d835f22ea207c0bc8dcd1eb23ac409b88630a1615dc2128f5d0aea054c42c8d330eda115c42e848d1eb50246826816b1a5e05c445f81b910a202d400d913d0fe245d440f807f0016006c03d809110c21af445986e910ca05e437a88710fa218fc323885d10da09142358f451e7a097c7aa409186221b1c03f807d0dea21c43e8885d126225140bc895711121e9c87e86fd214216dc048886c92af15842b2918f10c5251687a8864926301fc03d84fb09fe167443247d18c921f42473c4b50966139c2044889822614948c584ff1fe6218a3f8c1b9015202d418483ab074a006c89e885122ea207c3f890e51f9e22cc43281790dd201fc03d863f0c9221b442e846b1ed906e647386f5016a006c89e887d119206e4441c64f03a31aec37441b990fa0e941d581b900f201f400d898d03a2222416341b980f201ec0dc88470fe31fc46f0836f1105222643e86c707560e941a980a900fe01e4005807b0ca2191415d81bd1272269442385bb218224c43a885db07aa0f844ab88b312fa05e44448f4322de34d2498c8090dba15b4817896a91cf21f403c807d058a0b04322864f0dea23244d286c70622239a496c5810849239e4c685bb043e0d4c00d81d122861f2c3a886fd101213ec36e85610ae614d44ab48e38bba237e3a8875c917f05c40b58d2f10a6434c43ec07900fa0c0c8a94823861a044419244bf861a0c920b8c16b1a5e05c48ba882711be3f3c46b84bf21ea236a25fc8bf0016006c35f86bb097e21f441181171965237e35e88b311b622fe374829b00fe01e4005801b0dea239c31f86470c92238c46f824511aa08a4044846b1be922562bb897688d3119c2349136911336cc6e383451b9d220e03c807b1e56378243dc1a51d4d05c6826816b1a5e0a6c005801b02e20eac861887b110609ec44a8eaf097e22fa441c0b5003644f403e807b1e823d2c1338d3090f7002c86183ab22ea02d400d913d00fa0dac35f8883111221ec4968d5504d63f2a496c26304be357a43dc0b5003644f403e887a9113220c374800b21860e9c1d580b5003644f414d8079003201f486582451dd6191c49689311112368c67181451b71222603c807d00f6068c04488891ce60d1445a493180fa211c17c9006925b01f48008fcd04ce3582441c3a707560a6c03c827b06de24b445f8882925b0a8414e8e0e917f1ba403f800b00fa006c122805d0c8e1bd44d248b987160ec244cc82d02f2249a44ac07900f60a8414e8dca910737c414f8fb29047089c11488948fa301fc03c84eb096505c6826816b1a5e45d414d800b00361f440b888230b16220c3f8827b11321bd44d286470c9209144c48cfd126922660bc829b016a02a403f800b00fa006c02e863f0c86091418489311d5e08a44964883816a006c89e829b015201fc005807d104a220c420805d0c7e190c12283091a7620b2441c31104f6220c1c583730ee61e1c37a88470c8e20e4448c2292285220e14d80b5015201fc03e83b11dd20c24324882c904741340b58d2f22ea1f440b8882321ea20d44bc827b0fe1208e0b58d2f22ea1f4414d80b5015201fc005807d0036017431f8643048a0c2487a89751a96249a3f8c07d1c921fc40d081a31cb51fc6724807900fa368c0cf8dde8fa301fc005807d003601ec37486a70d7e1a9487284bf0b3a18ec41187d111221fc44bc48238016006c25f86bf00fa208c42087f1844e09ec66047d180f201ec0bc8cad1962069465c41719f9e22cc05487f100360a6c3e880b5227a01e403d8171104a)) (q (ReplayFast.packedGroup 6 0x35cc22d8ccb1e1135ce1338436994f3f741339022886f01546cc842f1d9a3ba42178ecd19d61ba2219c42f00b601541de84371d5235cc6bc8ca7086635c4784cee90dd13aa602d8ea8886f016c21b8f09087610e482d4f09a0a2110c8274cd1a0e211048434949886a10ec83b43bd875616ba16dc2db129233441de4f03845e0cac77fc8df0bc5334621784350876334477f8eea99a333ac6684eff887610d421786e91dd241da775c43b0872424a774c0bd0156129c66f84f8886f016c02a8d731af210dc6bb4eaf9d5e3632773c0090efe3c32766c05b00aa363402a8eaf8866361a6c7c66b0ddd33ae00b80090d7a1aec204494980aa366a16dc05505b6366a494c5311d5e14c41a349218026002435f86bd025d1e2e02a8d968e1f363c2478cea877f24a449083dd12910b6e16d8435077b016c84442db85b63a921a3c01700121024326840485b710bc16d853120f10b6e83c801700120b6a1a1c6bb1dbd0b6e20484050c9a3aba103d0850886421a102c207040a1bf2002c5fd05b61c3c3c58417000a0efc1de9141068e0d0c75dc6dd0dfa200275cc5c30bd13ace35886ab0ab537366e68d5c9d5f004c00490e9025d185e30b86ab0c253aa682f8ea78876414a6f1cef102963e02695c597032933866708f2d0346378a670c1a5033e374266fc01700121924323840699bb337c6798cdd034233c266fccdf19c2068c6954cdf834a067c66f4e91845e178a73bc6490c7e1202739c05700aa349a730c0551a91397e32385369cb716e42ed4e4d86060ed26efc05700aa377a724c4391b35354613182671aa20eac7db4e39822a14a26fac05900ae054c0b28ebe8da71b4c6fa4e3790260c8a718c8251f7d354602b80551dae35440a58f729c5b016402b80551ab63b840a58f769c1f016402b80551c1e34440af8e2e9c1f016402a8153029233d2700c30d045616e47df86cb21ed37d602d80570a16156a6f6cd0f02aa35026efcdcf1bbe37b467d8df1829a33ba6f6c05700aa05646f0c1431a2d377e02b8dcf00aa343c67981471a81373e6e781630296055c71a4dcf9b9e397c0a88e2c9b9f05140ae8ec29b9b097c6b74dcba2260c926e4c39b0761371608a91650ebe1ebc8c54dc39e6a45926dfc26704c63ec26cfc64f04763bfc19a4d7d80b601646b0c5c30c2933f601b8cfc9abf00f4897442789aa109a6aac5cb0c79352e7bf82671ef134ee10a913c9a6b0e9c1c04d3387a21ada698c0ff001e0c5c09441b5836a04ca697c47102fd33f606d806699c715f42d68351213925d60fd8974997306f4659c1c101fa446a656c4d30c5e0f44240482d8aee22542d78ff11059266e0f885b093131e743de49618e921d5a464c6c30d8a1b1c34c86950dea25843f5877916e240bc1c588c907362dec59d8f9112f305cc1ba48c9a05e1fdc178838b073e0e6c5c488c9118a2cec338866b06e60dd40628b8d04f605cc0bc81fb14e627bc4bbc093037925865b8902f0fee19541788961073e2e2446488c50ce219ac0628b8d03f6187c2358b5712eb13b42d849618fee19545c48b7b0cd605fc5c684650c3d255e3b0880d0db9251e4a38111022a28724a3c9d902262c1a3dbc7b70355251633088118daa1bb222fc45f1022118a4a0c039224924e61ef85290f5a1ec43a887610bc224d634e832692630f7c493c5bb0bb51a5e34b86991e75249628985971e5e157a46dc3dd0bb523661ef8dd691af06f40dd803f014123562e18536916f16e42ed88af892622263cf87d290f716ec78b861e90cb0c6408f833890c7195c2e0861e90c30fa41fc802490a7010c0524851a09635f421a9054908304dc77e4831812220c437086cf106120f61288270906302d400d913d000221f404888311192266c41c89b490631bd4418483986ba20ce1288fde906302d400d913d01222684466825106b63f7a413c5bb0bba209678187d482d701e403e864f04760b1a000c00102d623b4869800102d623b4457835d0122214c03c91750fa2209c46a80891c39207e330868a8edb402c70e829f204905ae00088af0122413403f8019001601ec8ba87f1104e23640b5858311ae04ac27e8113026e40347158e3d0b1a166c46d416b812242fa000c091209a20948ba816b0fe2000443190bf103e01fc00c800b00f6160c095886109fa044c09b900d1c5638f42c6859b10c9000604887f122ea413400088330eda210413d90bf01520064005807d0b06161c0958067026e38c4773815d1a251db63f88833015201fc00e8019001601f402e86cf10720edc2c18587106204ac4158067081204dc1ef8e391a3605747784001812220f43f89175209a22dc2c58179217e01ec03c876d01120064005807d0b06161c095887b0b5621440008889126a249413d81371d59222603f8079003a002c7be84b0800302a4005806700fe007403e807b0c36017442380010812249409b8888916f02443f8917511ce22dc13d89310d9e0edc2c18847209a01e400c800b025643d44b08947124e022408981371b3d24c603f807b0b3625e2473c38b117f1b3c37848b78fe20c441b987730f561b3c87a83b712c2160c4a388798226462a0b5d175104a05ac048904d10f2213445b917910f245d442680b500fa006c03d8179117e26b413d8f4d1d5a0d0489e8f40917f190c1c78846916f413405a807f00f2) (q (ReplayFast.packedGroup 6 0x1d43f587550ef92086410807100ea24ac32886490c86219c4c589870efa01dc03a874b0e923cc2410c07100ea208442788810c92190c4d1886f102e08bc74387ea9103213c0388075126e216c31f822f12660aac4b28816909f192c32889369043208444086450ca2213c499482180e201d411782ab0e9e1d2c3ad8749102e208434e85b906460c1437a835310ba2212410c07500e208bc15588210e9d22164d58643127d220642d864310d6213e40b85bb0fca20863c386808e1b1bd443b46df822a462a340c22b0bb919f61cd88d2881b1a0436f88a50e1a19f4440807700e2193c32286511126227444283dd081a205a33ec6df114a1a0433e88850ca21c3617c884e8cfb1b7c452867d0b0e3d0a33ec88f112601dc038888b092e1e643a48817113a191442780730cfa221c1f085af03f22084089870c8cfb1914427867d00e614347638425021e0f5438688211e8307e42d7488f8dbe2294340807700e21904326889d110a223c3f4879f0cff19fc24b488f8dbe2294340807700ea19ec311467d9e82221403b80710cfa1ef43c2849711171a0436f867f114919f6447867d110e160403980770b2613ec28084250a6a222c2d685af1fe242e27a0c88f0cfa221c79ec5810fdf139c2d6467d80e601dc39d87bd0f3a1fbc03980770e761ef43ce87850dbe2294340807100ea126424b83e10cfa224c853864111391fbe442864d0c86224c40b889c8dbf192c4278647112618fc44e88170fca1e1c448468180e201d434088a50c9618fc323884f113a224c7a088168d031bd44558681113a191432086431e8e213c44988850e9e08a43c38fbf0bc61b7c18246819e961fac3aa86811e7a0c12340cf4b0fc61fbc3f487bf0fca1e1c37a88ab00e601dc03880750b82195c34082a9109e193c3288893110a176c26c83d507c222044438587084a13ec2868593111d3cf67a587e50f0e1bd44558f3d109e193c3288893110a16ec2ed86df87ba0f8444086df110d3d2e40b88930c9e3cf44274f4780e201d43228641109e224c11482a69e8b0e6c3774f438dea22aa79ec07100ea3cf47a0c7eb0eaa0aa279ec07700ea3cc631188630caa204418242e185c2096a796c7cd0e793cae00f800d048d3ca610582589e2f171432085e89dd7419431b4ee7862a0e0a754c0e10145379e26982eb0c6619d2651c3e120d524a66518de71e6105860b08cee8f9f10e44944207840e365c3e78d989ce72bb45f581171409081e77582069cc331841f08c36937f26fc4e283e11381375610682449ae714342cc4d1f8d6e0f1c675c5cf0049332e1e08f608bdf084c2f749238c86174423b86348f171e2c4db822b13891e2e113822913b11c0e14682c28877010c04e42d59a0a0544720403380d64494058801104a5001602b8703000a00cc739843b1e3d00ce002803305aa1e2c2d5805702ae3b2a3c5c0051ce50b6e2c68d1e85ab00147398703000a015c21c8f1c800b00cc0a2878b0066050c00284d705a9001600282da8df306cc04f43bf874e16c2079c4ff0a450016002878b006603cc0a282d580aa0efc6cb40f3828600ca002c033028600143818dd5085e1c0c21c8ceb00aa33b40fc8cca800b1c0c01980f3021e00bc6b98005112a0b5421c80551b2a3924246854312450b56067808100e212f421c84d70176016402a804b002a12cc3288643052635746ca8d671c920eec16a86f903aa45fa6eac4391cc1001601987030f1635cc0678071097a10e42178ceb0ac2043c05e805900aa012c00b88950b06357472481d50a8625b40028d9d094611fc240858b0c6616946b3874305aa1c426b9c42f19d6005c0408d730012128c2024d73885e0d1c00b8009080a135c2594cd5886a41d2651c1a5033e37523c5c78b028a00ca3c5c033029201546cc470380b6414c3818ca30f15332e0558009013e12b43744ca38756016c02c89639fde099c8194929a0e210fc842478b8f16016c7c7478b8e06055c01946f980ea080c37c470380aa016c6c644338d62104216dc05b00aa36346c384311b2d00ce66a89290866016c02a80331b1a01546c3805505b60efe2d58d4885b710c43c5403399aa01546bd8cd500b601546c6842f19aa0efc16d870303ce16c44b181cb00ae01546938ced019600ca4b1c0bd015612ac77384f88e07335437483bf80aa004c00486bf0d7a04bc651403380e210cc4948cd505b6150c4b184c71ae6158402a804b195634246c384311b2e1ba4019857712da00146ce86830dea3aa2019c0551b0e00cc217801300121624097812b19960ccc0ce8453077e02ec0558055009612242758651093e02341848d950e0635bc16790b692c7015435c857f0b06361c4a183df07b6258c76f89229ae7335402c80551ab9335602d80591ae63fbc6b98f1700b633543744f179e2e10fc6b9805b210a02ec055805b04ce098c8198fc70d1244c2792c64711a93c5e4948d7300b641c26b9c439086a24a483a8435125235cc2198435125216ac0a58f8a9e13052c7854d7380ae3c2a494c433085e24a42178ceb1ae63c247504ecd80ae39126b9cd7300aa10e46844ea98aee259a6b9c05b1d3210cc21789289997016c02b86b10d56157a22dc7b10ec20caa21bc8c90db910ce2d68433086e116c21d8ccb04ce40f2665c0591ff9116e02d80591fde10cc21b842f00b6) (ReplayFast.packedGroup 6 0x40068be8692913b062c44e4ff39e721b7a7f7c17303513f7627585b09f9f13ac2d64fcd8db210842aa4fcb8d9e1bb27e3c499111217827dac6550d153ece1a9871e9f63161c87c4fab8eb60c8c1a986e09f5301040524fa7861a0d641914d33879e34ca7d0c08909313e06278868a9efb02241554f7789a603127bac6ad0b313dce00288289ee3010404f4f6d91be0ca27afc7d30faa1d843d78f5b06513d7626585ac9eb71a7c2934f5981c2027a7abc4d70d153d563d785289e9b19541c586f29e9705cc7c84f478a3606442cc4f4384563efa435c39b10d53cde35790d89e63132c2404887822e221a743c3e121b9389636c860e9c130f2426884808cff19fc378497b92f60a62702c6d70d6d380e24384cb096d1c1e1fe87069bf704e42d74df3a2020de26f5c021002204ba6edc011048d374e28a80249ba3060c0de4dbf8d461bb26d1d10f08a9334629389a38f5e1f4a4c3c6d50c3125ee10d820d0bd125a61f988d492cb200c88987a9064a255634f8524907f0e6c41f49498b8625224a8c5bb0d012526368860e926f1f943ad832a9267431c35b492b8a2e1ada48bc4ff0e7643fc29149118eb61eea483c6a30dd123960ec83b091bb0c0416448d39a8a443c8ae48b9881e17fa45bc7c70fca189244ed0ad0b3105c62dc8170912f0fcc215488f86b212fa443c761097d08f611e842a910b0764062486b8dd21a8c37848678ef20de222dc45b0a51211610982e7053120fe37986f10daa379a417c36b075d203e05780ad0532007c0c947d783ce22e23e7c0e300d51ef61ee88b681ab0b3406a479b89ae1f3a381c6450e051c961348dbe8da72524668467d85c64242318c4fd201913a632484e883cb076c09e4103820607922f8c0e1101d032606487d68af70c541c045798c82225a29cc57b0da5103631885f083570b9c29c41a7835618fc0d386411316103433e807100ee01d4322886f045e0aac4178752835721ac0d5807100ee389224bc887052506ae435840d034e19f4244807300ee01c403a883f092e21bc3cd872f0eea1ef440e88e503562114392888112f6435424184850b261cec70284cb07860f3c28089551c12380c2128969086215e448b41ab80e601c40d581ad022e079c08789550f42132c2d847a18906120428683c308211e6640e88dc8e4b01cc03885ef0bfa030c26984d105260a54011821b090a062c2cc8dc71bb6374435687a08bfb120c2408023079e1f8414b4497892e21ac0388075081a069c41f86470486219c6f54497881a069c41f87250cfa122403b807100ea17bc2fe84d70d06132c24b84810f320f2444245fd881a069c41f886b0bfa221e17582df0d2117f62f786470cfa122403882930046083410d848109a6134443385fc8c271bb437986ad06fe16622fecdf31bf637a42fe86130609221630b8749060a1704312486b881a069c4358885110e19f4244807300ee433405180a1007e223c437879b0eea1ef440e88e5111625ec2c9873b09f610444aa488f8cfa191c24480a1008201dc03a888f10ce3eaa447c4890142010401b800f0bde0a4c16f886700ee3ed46a782671f41222e0c5859a910f01dc03a82b7203521ae20681a710d6221607080dd0b6121ae33e848900e601d441f80a30142003c0088041090a120406184cb05262204435886f11ca1e6c187877506f122060c585990d6a0e1a435c07300ea191c4338f37036616c2433c22b044e219a41fc7250cfa01dc038864f0c96262c40b87e9105f1e7c24c849707c20f7426b895510b6245a392c67d00ee01c403a89a30e4a191c4c3822f05561d4c3cf8499092e0f841ee84d712a2216c488481d80e601d46a247a18bfa1864182479b80e201d438c822705551c964d1864b10d51c361c5915e8cff1abc1c041a7881a19fc33e807300ee01c438685ad0b5e135c0f380eb03e607e424b87a10e661c9441781a7035620fa0d3c07700e219f426b84970f421d54399848900e601d4322864101461e6c08781a7106e207442fc22f05551e6e039807700e214d42148ec7072642cc6e947258912103428f812d0e4a1914051811500ee01c403a8da30c5a36aa392c83f22d61c92386c67f0cfa1c34417885f110a19043cd89110b0e22023cdc56100ee01c43cd48858ac201dc0388885120e1e6e26c83db092e1e6c3d58e38910b161c442485f8ac219f403b807107c212643cd87870f56148c34d8680905f19f4039807700e201d44a886450c82217c4a5822f05561d4c398879f092e135c2d881e703f206ac417470d8cfe19f403b80710b02160c4408641110a191444384d907ba125c3cd87870e19221e37a891c8e1b178c117870c910b1bd44c948818dea26aa42dc5810b59215e0fc85b0909f062c6b9467f80ee01d433f8f309043082c89e467f8cfa01dc03887e90f3e125c26c84d709320f5437a87eb0e6619fc0398821109e24744c983e112ba160421485b5021e07e40d6884a909f01dc03887e90f3e125c26c84d7093216b42c38583120e0f8447c48218c9e215c43b877d8b0e441233fc07700e201d43be86230fd61fa43aa879f0cfe0aa23bec07100ea1df433d82a88efb01dc03887530f3e19e424b467d80e601dc03880751042190432786470c9a24cc49b885b0efa188c43186250caa0c1434e86d50dde19ec154874b0ede0de433e477d80e2))))) (q (q (q (ReplayFast.packedGroup 6 0x35343928f9ca55b089c13852ab844e457284acae304f62cba724d0891c92425232fc63b0cbe0a42954c11b004935a618b831900491ffe02187fe9aaf355c6b45029a05236041338fe4a54f349c2a18d8ca54b219419c83170049355e135825f1aad4a8e6bd902504ce3f7a950c09b096535a67e987251ad14a7e18f86b681ff03fc08086b6a53b07c4062809319714a6e28d8598a533024c1624e75872e39d294bc6450dd14a56049830105894a1e2b99286a527146424043b78d9e0da41db5291962a15a4579528b8ae64a2a943c56d187d49fe943927ea4eb49d42b8856717fd4a3e633856719014a362b9857515012a662b9856d15314a2e2b68c44a513127c37452878ae2159c5fd527f988a15ac5f75275989215ac5f952679546159c556523f9dfe0c8a147d2670f95063e0c786bd0dd249fc147923f0ca50a3e93a86bd0dd207e42da84a7084a1ad41cd828ea4eb160c93a528587021bbc13b8655244921560028854a4e31bd459651cf831616728dacabb045e2caa383c5ad0d061bb2147d1cf24c20e04938828f05d61bbc35684250e0e0fac8da5271a4e217f42d6528387820a0a940c5bb0c3d49fe0c78315024a0ce40fc81c100820914106927d87360e0293dc4f108c149e62358c2c9237001448d5277894e16b293ac1f9073620ba935c8030db948fe0fc923f0d521abc93586e8a4e71404623526f89fe13f4636523fa2ea07e41cd926f07020ec435182ff247e49c600a8292a4df07e41cd9265076149b609b8ef8a4bf0f8492f526b87360ec434286ee831f063c35787ec9273045449c5269873622fa933c5010df922e632b88b8a46315f42d6418fa3ae063a8d9c22914a9426e3688fb0881b16ec117830d2461063e930818f2366473c0fc839b07620e0416f8293001e0054011851d24c6426c0e0840d0d461ba432992659ef6215a931c5fd10ad49861d181830705497e1ef8be4a4bb0f7c44c525b87c2496a206c39b081a1afc097525b87be2f6a3d1c7a30dd9433627f90cc911713fc2808c48881b103437745fd89da137c062418fa39e062c1c19135031e222c1d080150bfa439c90b80c4a4b32624850525786c60d7c566523f873646843778183247d48ce91983229edb08bc7b6906aa4ab43b41da525386d60eb2412c8250bb9494636c86b719d7173467552458d8e4912927c3eb0821493602484072497008c122523f8cce48fa924d0f71f7d491e4d180f2a48b0c341ac8ebaa487200436e4e37861a0d6471b52298f9a1ea48a192290a4949062328788a47f19a4876923da332031291dc3e107be2f8a91cc30d06ae3fca651c9a3194548de88287d3246b15843d780f2a467237c835474387aa06e2388c06104e9169638887430b4946ce00f91b2a4631bf43e59142a45f0c341ab8115064948b618686cd0f8d48ae0b981ba8f2f1bec262879708dd48a6087821f0671489e3248e10a44b16ec3105223845e0aac38d832aa44308bc413521f86b62b1290ec0e30381486e2e086cb0cae48661288600a42f11c42cd441d883a157290ac4d31a66121a909c0230a39484620e8674a41f149c4d18926a41b11ac249520b845e408a904c3c7080d2ae62dc8ab8a40f2d7c09b8c40a40b0f8407989a30bc5480e1f081b8a4030bac1494f3b861a13fc79d51ff837606f48fec03f025d47ee1778d3aa3f31b248fbc4fd08ad47d62079086a3e7041c09f51f18daa1bba8f7c3690e3d47b628a8e04a3d7132c24151e988ca0f54257505b861a089c82d51e78c3e479632a8fca921f00144874ff3822a3fca8f1c20b0c2946861cd91a0a3c30f6c86f51df8caa1bb2271c66709c61a2a8eec20d234d476e2e18452a3b3191c75c51d78dae1fb28e4d1c90b2547563c287aca3a713fc85051d1801e008c2024b618d8e1b0c5b051c185f20a9243fc00510fd0c6e18d8380a36b47048da51cf80f6006c89a51cd8906472e2698fcaa39305cc79b51c58b82195c31051c38d8e1b1456451c181760a4a8dec1dd037546ee16f80df061146e61c1838500fa0c6a8dbc07b00fa0e128dac31b004a46ce0c3913486370c6c18e8024837f01ec03c81bea3430e141c1807d0d5e46828d7c0c301620c2279bcf370fd946b61cd83aea3530e2c3784e039c0612d28d3c2df052546861cd90f3070a0bac377440d8702103435b519d8d7643428cdc3c3090146660fa83b0a31f191c708518d844e0c8a8c4c1732141461630a861122fb135412949698c9a25a268fc6d51a3d45e61e18484907f20fc82848258d3220928b7c111111d459e46f8fbea2a7022487851418042004409445cf8b9e1ada89ac38707060ba4149512f8d7a364288cc6b30701438e3ad87870652438c2f0510387aa1042878c30d02220d5c87881aca1cb1fac3f487330f3e439287fc4f110b543960448499035a438e1ea810f0821434e024804508213cb67968270a19b140454c41b98372249a863c3df126206e60dc87d2a17313fc85bc4fd18dd42b6325868a922f0f8448b50918d5e1b82832c3e107be2f8282dc355064522061f08dd68c27037404e45fd910217f42698612a0ab04ec2af5051873619fa79ccf390a51413e08b8f5f20d53d567aa87d2831f063c1d191b10b31412e2b09104a06715847e747c9861a1b2c37e43ff8a6617a41ff87c891ef001447b5023861a0c8a806c8df0655) (ReplayFast.packedGroup 6 0x33c480b8cef038e341c2a18df1085e332c67f8d07098e014c03883a50dd233e43fe82cb059a0b3c1698cf719ea342c1bf82130c560a6299fc1e71ca14cee10c85ec9dd30674695842f232a079c35e85af0a5614c4774933f0dd238f425380c30182132c2cb8031032a007c00680212676042420383810c9e0a4a99fc1e707614ce60a58e449dd306840d28e569c7b1ba42538e3c9a57079c6958e518a6216ba71ecf7b01da13e2225c44b199534ae35e86e9232a394429a8581266622540d281a10d7a38f499f93431dd2129c0d281a1033a079c99c807b2682192c3229345233634aa9a0c6f526823dec27284f725da0ec29a3c6c70d8a2d0a9a2c0ad018213e29a1c4a7001a0084203864f0c8e1bd49a0cbe301122a3299fd0171cad39460f3852b0b5d38f60f38e3d0b0616ba71ed195094e06940d081e717ca022454785af094e19148cd8c1b17ca22545ff852b169e04dc2cb8c0908d6394480b8e3ca337132c8cd533d83264cd60069334a677008400686430c82101a725c31106e937c699d8df1202e392a99dc35302c637c480b8cf0a327464c2bd836aa62b05646f84d15a62a345467c53399c56052c6784df183ce373c6f88d40a667079c01e933301ce16d42c09124a66f30b409b8b58a66b008420343c78046008418f83c6a667079c999511fa23e16d2999c03d223e019c22c85b48503039c14042e784260b9c89e5331807204ba997c141027e02b40068066879313441e4842ca6271904989532d809e01441a7532b8c960b0a994c0fb027d4c9e177825aa64b078c0a04dcb822a372a7aecf5d0b2d4c8e73a857b23260eb2412c117097d1a5634a8824a6430c341ac8ff2a63f0124124481f89e2207a933c6b50d5e156254cca9924cd4c763218e10a1e70e141d881d916710e0e1c186a9070a01f437486430ca243ca98dc1d903254c663c68006a62f1a143744215842a096207ac0f5038a05f210dc2950522086c31a531582ae052c71953138b8a18da988c65d0d194c3e32e86368c070944301530d8f521e3a820c34520814c2e1159232a61308ac71853078c9e2352982c5cb16f14c060c586b507054bfe35687e0a5fb18cc24052e7817a02ec322864b0ce9105620a8006a2231b5c02d80570a26157a86dc14502863522843c30f0df940d618586fc9fdf1f343f18fbf244a087c13b82c29bcb192c181868c971b1af435b852d06712e1e5bc828d22312de63228de480c71b9c031494f8c9a253a40dc64f1035079607d81e488d301dc2344b6f80764442538c30105f603120bdc17b14e216c2461c04721b604aa460c6cf0dda0bc445f417b96de05ec5aa84ed09be230c46092ed117d2dbe0bd8b5509d63fba0bdc17b0dae2dbc5c686f5206a2e3a5b7c8c325fe05ec81788c109ee4bb20bdd2ff0912135c5b7817b09ee13c45a593010ad619845c3825d081e2de436790f90b062d8c841c3db23c21eb43bd844496f32dbc5a5856b14e2421c8448f8f0b122de40818f110296050c9538e991ecf00e40334b79a1123d9c6b98b7909061634841417ba5fa2e349738b8d16de4bfc24484d7169613e42b586f5015e2e3c33a817b0b062d8c981c3db23c21eb43bd8061089105ee5c686f502f62e3a973c77d25cd4c0697e86f309ee4bfc46188c125d94bfe26784e525fb3f2c7f752fb8daa19cc37752f98d0e1bca97bc4510de54bd608b9164a5e7011c20252f186320cda59cc0eb22b129c659c8a710de1445e88b90ef22c94ba60848194a0cf07ec9764b3994e21b3c5c781f303f6230c46086f31672261633389849fdf2e3c59cc6f5171929c60fc89ed03e6079c1cd839d16724ba435686a30d821b5436b86cf170e2dbc5c7856d14e22d8c089872d23162de43d885990e663fba538c8c311821ba45388b4b213a216a538c56d081e1bd45c68649233a192c5aa8b8120ce29c41ee85db01121f4c3a887310f2620240d7844702ba1b72974c1f913da0e6c59c88c1118607ec97681f303ce418c3768b8d09a6133c01885ad0b3615845bc872d25d22d8a396c4ff022614943969116a5df1bc4976c39f073a0312975c39d0dde0b948af52e98b064b9e37a8b8ea5cb0b547458d79028a3be246ec09311b94b8e31b81ab0c314b8603c807f09694b7e03d807f0b394b763698d98a5b71ab4357810ca5b3036c05052d78b8e0fbc29b4d1582ae050c68a460d8c1a1ada96ac1f903814b4e27f8526a5a31434288911aa56f07040de80fd20614a6e023812e830f00940c391b8a00b14541e94fb79f9236641318ffc9bc309ec1524d419b9e35046f08cfa9f5b09ec95589610c41384e1f7850f082124ae36c892a9c1701fc95b4df79bee401470982a11f6d37de6fb829d0546382a6fbcdf7053e3eb20c4c18925354b3e16f8294a59b0b7c14852cb84f60dca964c03d22494b1e19c831922354b161068296a5870d8456a52c1862a0cda16ac2d502ba051c69152bf83c2446a95ec27b11a5182e00f860aa4f331bc93c8c7ea577012429b52b787860092682d2b71cce34140a58e40a5730c0c16452b7a56e348c0ab8ec8a56f050c0a28d46a56b0dac726509585d20a626e9d09514c50f3e1e7847e820f015c0f181071ba604f2653cca71af14ace0c081bb03b60432958d0a9084e1a4285bc88b216e314a957c1850b313e763a486209aaf0f046b447259aae)) (q (ReplayFast.packedGroup 6 0x39846494e6d8092102a098c03f0261381e03c8e07058d399e7de8fdf04c635ea136cfa304da3572731c38703c20e0272bcd8b0d6d056670a815919d9395683e92a29a97352c6a44e5385021b8a6e7ce851a12099c73c4d418212064a687c0e71ecd33ce6e78d41262a33cc0a38d0e9ca310e42188d869c9f0394035434d8b820d32723c5bb1c6f1b1c71b41bf824a06fa721c4fd0aca149271dc64d1c7538f627f81130a4924a632390e8834324a40d049978b02265a4a6c573129938ee1fd92e0933316044cc4e3380f201f478c4e078016006c1234dff8b0214d26f8c2a1053e39b26eed1010b25373627892309aab01fc03e8d549b5f1abc359860e9b53378413d8f9d0e95216628087c88983130442c471ba5561c6c6f04ce1834637720f6cce103d936862988408928746dc4a14d9380fa01ec70347398daa172c39c43ff8c9a0ffa6c5c02300420c7a6c4c64d0a6d34963258e109a3b1404235922d0fca187a219c3fb0866253a2e7c6d50b9d338e28c8596997f11c42cb4cab80fa01fc02e423d8c9e100411e4703851a1c0c16380df013d32962e48235129d1f7e3ef8b0c9433038c8d5494390fa0002444c6b90d7a16223efc3e116011e2e24d88890bc51d6634e83228b3f1d643b245598e021f7a0adc15b197e158468e85731286057c0ad859f021e1aec35e86e70d7e32ac8d291a301c601ac6c48ca5128e28642ac8ce301861e2c53882c88f171aec35e86bf0f1604448d94cab82be32aa68ec15f02b6349468e4d89a3463312692c10f194934766928d1c994b07e496a91a5194935e60fc81ba967329c491e455b8ab62ce2250c4a101c2132c27c49438d7a156c4a14b39a05e1fdc2d685af05e2156459c4d658b72358e87b85da9a7b40bc3fb8d398b5a16bc69bc39d073e2ce2692c6b90d7e15cc08a811313c1286635e86bf1a4a15cc50c8111160512a65f886f517e5075e25481d69a5b16e43e44d258d721afc6924d2b822e2832692cd25162d34a64c287f69a4b1ae435e8c49022e28ba2acc6a30d4e076c2ac4d1d8d721af435f8b0d0222289268cca25022a27822cfc10f0d7a1afc2cf455b8d461a9c02b805b0ab513d627a86928b3f06fc2cf4d13861e343613d83789a1719142e586369a0f1b2c90c4d018cba3f2a67fd32705c21a3267ccfdf1dfa0d148214cf7a2d24ab241cc36b107133d60ec8f3699e30c34365825106aa463430087450ead33be33586369997024c1644a6f84560d5418688268c331864415c2ed1a751ff61cd83ac8f8706ac30847398cd6183a39bc00f1d011cd601f80a48e4b193c11d8eb88e2f0fec212470b8cd63f2a382c6d50cd6184237dc25106220d2a371c6e31b9a354a371c6e304ce098c7dc46e39f4609ac7ec45a98816160420345a78046006c00a800f063500de01b92d88b4301047864467912a15dc0238424877703f416dc1010b31069603e82eb1671067e0d2819f1b8d0b5e63d856718c10b4e1758298859b133412e42cba0fa1c9214dc69f0a8d09e62d680eb0b5d088e2c190f883db07b46d441c5838a3682109c01100cd06866d78e530342399a0f6ce630342393a0e2ce47034239620bec1a503463cca0b3c22704522c920b2c165159a089c5374165845608a4526415984ce37fa0a7c2671dc1046608c8159029e05346bc41598232345c0b38d22823305940b1814b1df103d600e8406811b1bd44e4408b81fe04a2017c1e71ca200ba026c219052100be0f385af0a561604026815901964ccc109808125aa00bc0a1817d03ce225403886bd0b62332c0468d251a3a35040e58053098e07b439b873522761c143e1870b011603d46868119038a344c0fe8d1905ba0b446948d15099e38f20fec1e106fe00c20e2c2d7053e34641d28d148233072c859858b0b4d03d6692817301ea423416d408d8b0222540f385b1199614ac02680cb2666084c017817d00e2405c8468119038a07b439b873522761c1407a86e3011a022c111827900a607f438542799b1616346c4422388ce364c2638d8883fb0a6c1b682cb04f207f46b2858d1ac507f6148801f027d04660659333112a405c026817d005e084c03886bd0a3e34f469b8d390396014c1dd81ed0e721cdc38b870501160a6c67a86fb023207f411183211a5a4c7c0e3c5e70dd105f60ab804c81ef15a436283630dba44548c6404d83ce16c444a804d038a072c0e390171ca9013606593330426020496a81e701ee05f401485af0b02160c50688951402332c295814b009a01c435e81ed0e6e1cd4382808d01161bd450584e509ee0b3480b8d73211a280c1698e9d1c7a119c74182f50e150b4e14d882b1052168438582cb1e6e4bb48e389e513e60a5413c838d1cf90b367218e3b098e38f438582f51c6505f60f388950b5e341c2c0852b1996280467f854319de405c6788d73211a1ff450140f781964ccc44a821301ee405c0be81c703da0b3439a8cef1a0e1f0c26385430b5105f680b842f199633fc0a58e3a81ef032c1098e57038a07b439b913b19ee391407b817d0b1642cc1694cf78196084c44a8e57038a07b439b913b1ae642cc169817d19eb03c409f47fd8b1a3402169cea50b1a3a7a109c213267e22540d081a505a6395a0e3c1cb038e390a169c1a5059b405c99c4213a32a34ac217933f112a332c06593331dd206840d286bd19fe) (q (ReplayFast.packedGroup 6 0x6ae2e581aa88eb11d4671418f8bae063a403c4bd100d0ac615891ba8e0b172c3824fbb86064caa787c63f261d399e32592b8836f06dc73341b1836244ea710c6411fe9119e36b906283bf142c233419b83be066a0ebc0e103ad2dbe02a8b6e8cbf18fc32f4db98da21842490c9210dd11be66dc927487970f041e5841081bb037437c44a5825204b40238f828787010c1e184a5080d34a632684e707e612ba666c2ed04b52bf62dc856515f92cbe325838e965b0e2c8854b278dae1bc47e68555073a4842590c1f507692c4e36586fa89eb0c1c32384f4848f192c181824725712c2636889491ac23ae4177882095fb452486e4af18e320ab2568c463199a118252fc1730b39180e366840f0c05227e188910a9137043c915477b826e159c72047078ef6158444d889f14be2cbc2c38583117e23042bf8af116122c4c3838ad126062bf41cf85fc95a31c1c3bd8a5f165e15fc5898fcb0caa160c584858715e21584590934115a22c9c8418afc964316c452f8b2f117e226c44f90668e0f1dec52f8b2f0b062c242bf8b131f96195445f858715e21c1c596889b113e135c26c85b115fa419c568c6b926822c9c364840f1dbe2c842dc83df26c23eec2ed4a5f8e0e49c24eec56d24d91dee3838b2d220a1dea3c9d02f1e6e1fda3bdc6f5165d1c1e3bd8707220a2cba3bdc77b13ba2c223bdc561128a2c9c3c98afd20022bc41ed8707165e15fc58991e1081e1eb43bd8061088d27762c18707165d1e4e32490011136227c3c94707888a226c44f870710ae1ba427284f70d464bba444c35d0db91c1e44f889b200211143c98af1128a2c9c568888903f607cc3838d290b5a15d458982cd0282103c787488993ba2bf44a28b2720022bc444d889f0b62139427b92ed205e388c58982cd14be028c20780891c411c1e0fd87068f273f3c7ee89750e0f07cc69488890dd111168008af10c8e2c843248afd07ba251459385b911b61f4c3c992310b5a1c1c26b86d7162615a422252318c8e2c843248afd20022bc44a28b270b72236c3a888090d86158436e835d15a14006278894520022c9c323864921fe48c42d68b2115fa2c2458985610b720f848a48e86a0034d8c2c08b090efa2cbc278889b113e4004271899b13ba04b4089836b06ce3a329b1c4f11136227c2d991970d1603a40f98984a29345243d653618b7217fa13cc27909f216b29afc1170a514d7608b81a8a6b7177446f93569d9f403c97741ab8cd612e431e8645035536e62ba856d0ae62f9a6d0c0471b4136d67678db51b714d661288137069d4d5e1878328a6ab08ac8068680a6a708ac8b3d16706554d461768256a69f11ac92c861ea69b16e477b4ec58c823b128c3c3110fe91d6611787cd22261d642ee4f6d87aa043c7b642478486091c3259186a47748ec5f883dd18494d2e1f0923ea69316e436486a0a47f0c3c91f5343a5da40ba9a0c6d5267f19c43764d5780b6355a6c2c5970331360e6c2848d1b053b964388f069d9f02046da8ecf05463b92999c3cd04a54746007801f02550ffe00f802323a20ffc204531f95da2b941f08ae6a0630ccc818531581ba028a985c6d50de14b96265847ea5c306f401f81ba898301dc26052d984f64712951c3e1241d4a862d9923d899a15722acc6fb0ab2341a90cc621229a0dca8d9c6451c21466e24a823b1f45465611d92a4a2b303f40ca4f59807e3d6289dc0fd03b20652733c0dd007e027a16fc51b0a3242ba136c0c305ca0b7c77542619cce09b413482611aa5445635190a29247008c148829705d6248a2efc22b0bbe0caa742c64b1d09440600f800d048943de24a8452858f191414682c687a30f4424249358f9a444c49a85dc9aef35dc36e50b387c24c2a847c65d0ddd423632583030d2541f66b483389eef114c35983389def0f842ed43fd87fa1042744c27706e535de6bb86c50d8e1fdc5b445df91be177a71fc22b104d38562108d609aef35dc33088c89aef1b0c3638b769a4315f42ae4d039a06044c08a89de9a07288c0888b0a99f733ec50d8111160933ee089811513ad0a8603f805905de3dda14ec2a11c2a37e414e8e0c82bb292c0888b30828f051c71f8ef702ba34820a3c1471a0605447444147828e05146bb4155a5ca055467d8e3502be345a67dc153029233ea821c3030759351e325865109f1046608c8d46a00f0c3c1178d1304f6217c0d1832887e30fc42144fa38c9e10aa7cec5651d0d3e161868ff29ecf1914146863a9b5311e480a42d58472049c19c41698ca24a820b0c6570b8236a20aac2d502aa05a40b04f3785e2423a150cf37200e0a847dc4f3785460a7c7d74f19862a0ce2774c3c104a53b4685184f89d370b7c74d403b80764492762c5c5085518360768ec48c0f181c3064ec98dda1aac31a4ec585ca4562752c0e700d5201e21888069d3b086414c4e9b855e0c22216c4d50859078e0f1813c9d2b015407280c49bcf0bac26986331bce1204011877f0525127624e919a925f24bc8b1409381260702742c64911ad3a0e83180c49d0301140954ded84d63f226f1c54d0a921ada6a3cde31a8e3e140a88ec89bc737b40a981691d8536d66da82a1053a36ea6dacdb5053e3b424dbcde3138204544db4de38222044c52a4dad9bc6058c0a88ec49b4f369c74a4dab9b563a6c2478dac9b5712442458daa9cfb) (ReplayFast.packedGroup 6 0x364447888b111fa02f405d80ab00ae005c00480150ada04dc02a8589071e46749ba8f6319be39dc42a824501420a4c4388f7b1b69015602c805700aa3b846918251029e242c1d288b281a3012c01683510dea02ec055805900ae01540688967044616042b6820521d2231409b8ee11a463be40a791311aa1081601683510dea012c0688967044615b42c0805700260024451834703f2210c0948111040a39021a3c223062716042d74223805a0d4406886f5118a00b41a886f501a2012c4b3831303f2254c2b2805700aa004c09b82231a0a04647168d2320623542111c0d1005a0d4437a804b12ce254c99088a311920c4c11184e70aca0d1c087918b0f5e202c36e4347a1d21afc055805900124b542f880a10ff2394a189c95300260024421812b0226231409b8ecc844700b41a886f5009603444b389530aca16c40f381f91086221408987b10e4205b4102c1371189034627885b124f60ea437986f10d464c5a02dcd910141012e9bb802d06a21bd40028915128a44448eb902f0fee20b44858901119e0e2c32e88f70d8613fc458890f0622170435087010df500b623087f108c21b9411188f7000a23f427e881908c2016c02c805700aa012c00980090ace22c409b86cd1db63bcc68b8539021e04ac708918b03f221a41a387a71d860e2c77887630f66081406883b9005a442c2a28313098e072c12791368a73001402b8ddf1c6a07e4089882888c3088c0028369207e1df447e88f711623e1443f42238b0a14e4002805900ae0154009800911fa088c4858583116242fc1b4813704a23b846888e0f08c237d2111c6d1044516162c2910488c307e4094435192360d442c084608a7b0c5493e44618a7a0f5448d805b00aa1184278845c88c30d4448d857d12da14f44ad84610ef621243d687b10f221d8443a88a9022a0c9418688ca90eb26c44ce90e90c8226a490d88ca909302ac004918b0dbe043c08988a9109243a496a864d20551dee1ea805b00aa26441f0893d09ce117229ec95b06a21584230899d123615f44b690dd0f5a1d44474893d0a7a4d344c8453d923611844ce835112b615842be896d21ba1eb43ce853d09e2191c3bd453d8d76256c1a88561123611844ce857d12da43743d6879d0f4e13f436480bb002a26c437486410c9e26a414988750b82471437e827b061614f2474ce5b068626423bdc0bb002a423434588750caa19744d482930b82188413d905111d114f693e88e886a314f41a8896c8e87159c86e453d88c214f230ac6b50a6914f648d80bd017602ac02b801300123d04465861509ce027c3a186bd0b5e04dc29e83ab0dd20e9c37986f125ce1ab443a8535219613c433a862b1b691d0e42488cb12b6159c02b8013001204dc089812b1c8118567a0884900ae004c004885b12b604ac089877a88c3246c02d80550e86118448d8743002e4dc405e84e7090224f44d486d500b6016402b86170c2a195435885b71d6625b47a087ed0b2e2124474936312fd1d0e9b889a90daa246c2b0857d0b0225b44ad84fd0e86139c6be893d240626423a1c91b0b02256c2be896d0ac24dc44d486d509fa016c02a8d7d08ba1d0c4c8527b80aa016c278845d24f6005c00484e91e2a16a20a7c05900ae053c776537f8b1611fa9bec6b508214dee327838ea4f7016c02a927a9eb73d6c19253798cae1c1a29ec05b00ae3bcc77c853d1df54dde2be83509b5b04946b8c4110d6a0cda6a1cdad1ae1346e6d68d1b029a350a9bac64b21d14dce278868e9fcb0f8457e433f867e0cf47714f059e0a3f929b8c05b00b2261e2e5866b130d4dbe087842892ef07d44bb50078f961f543b787550ec2401a9b6c6cd17fd335626986ec8f371e6c6cb8cd5210947ee7e882691acd36be35986af0d6a18548fd8dae9feb012406b4e5185d23fd23cdc79b1ca236329b5c6cd026e4da6126834e910b044c72147f38fe60d3a064c48d019101ee03d888480cf02a403353678eaa37829afc0891b611e9657a86f515e5136e9af8117227512ee64a8c8318b2474c618408f8976123426d87a5011d4bf68a18751101210da789c58108513b9684b84109b830bbc89e487190e23b946e084911e254a9e7b384d316f1460e27b868e900f4a9c6cd455389a64bf2063c8070aa6031a6a0c1e106fa35028b4d1830db907560e581d51d95407602780511dc53c161a08f0496b72d6c713c5670ae62dca5adcb5b0ada2d9a6f8cdf11b610a7e80e8e27053e40ea13ad16904e94d961f08f551ded184635786b30c2110ee259843b095d4d8e2808179269d4d8626b85b0a6bb08ac91f48db8b72236a4a7c1730b311c5e38b86b1129d4c0e87c856126061b8279acf3522194cae4ab9164897319ac25c40f5801603d2987c5c11a0d43be1f98ec49a1701e41604b3584ee342a561c17925ea43bc9ae45a59586278c08b8b34898701cc2c684c30b49142e2858424a6070d4c6e152b98dda34e669c86f09b87370c8864d199a32044c0888b0c9cd339a486d8ecaa1d7350487581929c7f0c3c71f5275858201a43715271976648c64fc811715c146ee0bf85ad09ce46ea915c2990581484699a8410a377144c7c883890aad45266568596a2773cd419450839f224c6c2d850018cba1fda7fac6af0d521ad474e41e3820a078a7e6c6b30d5e1ad410c884505a61842671cd850b39)))) (q (q (ReplayFast.packedGroup 6 0x19743fb8b9715fa04264a28b9c809b0134085819b17b623cc5c98be111de2f5c5ee85bb021206ac4fe811303d2158485f835306d24d5457241e989fe044c90783e502f216ec886872d0f5a1e9c3d881eb03d21d443ce90fd0ede1ccc2ee8593035a08a423687dd04fa0d42316c0050de20e7c9778a711641066e026810b10fe066c5f4925b180a44142b0857f17ea06e627e81b8833721fc026810b0c5a066c2dd862711f622c40d589ff02f222e4280903f17cd22e69a790a10caa1f0488387790716392c5a048b197e211ac5f6910510c615fc3f28be70a021b24457c7c706222d020cdc87f009a042c316891317de419427f88af033606ac50481130a4e1eb43d387510ede3bdc34e88e706e906ae00293410d9e384432992eb0355066e48986b902e605e40cd8a08915f44146098561248e396a43fc04d021618b46008beb181a13fc43f88af23a61f043bc88b10caa441c1c58e4b168d22c68e987c10ef21b3c27f934f0d3a46a41ba48af92121ae40b98179140a066e708819b0ca521fe6078c0d1816195c2e0934f02f23f2c4608a050cea133c42b462d973e2e6c5ca8b990c4f0f8423591e510f5042e45884a9009a100c08586d510aa189c6038c1906e311ac1f083708c4f228c026885507c217ec235892710f619e445745fb8dea306a1b8d1df10f506ae94e80ad25dd066e00293410dd207e44bb92e1037a4bb47f583b08217042c42a83e10336301c60c8c1d182a11ac57e887b17fa19543fb419b914618b427f83e11cb6066c0b9887e83373d940d5819b1e15042e5cf8b9b17322e845ce846b07c2195c43d410997ba2f7c27f85fa809b01341b886cf0d723f2c45f92bf0212042c35b86271c2115561a983691b8a2bb21b8c34b116212a4026819b080621541f08f0b06e20f846038c150356396a1b8c19b07c23c2c31683e11cb6228c0d5c7d30f5e13fc07981490a4d013602686b106e20f3c2aa866b035636e22aac04d06e213ec2aa8bdd17be17ee38f8369167e38045724555809a0dc427d855517d62fb438f8369168238045734555809a0dc42fd84fb0aaa0f842fd91050ac2148c38f87ad06a60da43a88e5b26ba2bba454c01f242517ee5cd85fb172921264248ba086e322c41b884a890eb05e404481ac86e30134201885507c20f3c1b88875180d0f3e356900f079d21fe43f8c1d182a1b0c2dc8d6306222d3243fc62d1eca396c37a87d318121ebc0bc8527141a043c6bc47398cda1fda2fdc3e117322e7491b8e5a8aab300436788e886e322e4451404d809a0dc435c86e90c523f2a2a2c493140e135c42b43719162013485d8739009a42ec45484a90a8a100c27f85551742307460a8c0f24761b0c2dc8f6520220dc46b1455589fe1514201885507c23d9483890110aaa0dc42fd862d8dea305a2fdccd30b72358c2fd86e90c5241ea2aac3e117462e7457e8e5b172e1f4c36b92350aa9151631684a9080621541f08cd30dd10136201804d117621fc8d988f117b62e4c5eb8a7f17ba2f7c2dc854523de4c7c117811526b523c645d91b311e230045f48c0324b6396c3e987af220a15fc3a18bf491e322ec20188f111ee2e545f68a810b7244142bf8be70a021b248f78ae7061e08bc92448f787c2151627f91050ac203cc3d687a70ea21ecc72d857f17f21b3c5a486f10d9a04dc99285451d6a163478348f18d9e2e6c5f588e9a3de233e57688cb822a4c0a10cc66d1f950136026887f0d721b3c88382190cde46cc14848c58daa363a45cc3e110e9212637a8ba285d31bd4505404d85d221243738645009a1b3c43fc87f11632f9437a8be290ff21fc454cc0711471bd4604487f880621d440c887f0dea2fc243fc3e110a921d683c90730b1a3d9242acc110dea303a424c4030dd2335c65e8cdb19a61634600925b17d1210e14691191ecd20a698091ce88f308bc71841fd88f236a40fe859a90332fcc92f8c108c5f1ac435585970c5e1bb23bdc9d1045e281237dc6cf0b06185226ec00509b9185600290f5257117c66958bf28b0b19ac98243a1874214e633786ee896f18fc9884461822e27f21dcc7ed0d461ab41cd930b0de619fc2cb86e9107e19246f3438d8b121b5c7c8810312490d4636a930b0dda0e2c32a83730d3a18821a5c66b10210d1e32684b6864f192425b40c78a86031a127c00502424aa207dc0fb0279088e6c18ce6840b170445c41639a4e058c765414d82a205346a4414f9a8e0c22068c64d21d102f632190e881770c3419340aba6fa0ce202dc12526fa39ba02cc1250c2a39ba02bc64921d10156188824f071a0d2a025c615067100b62b9811326c9005e0958338802b044c7174005800a0d4c38f801506b6232a00ac3670009004e2dc91f68013022415640058156004c0048005005a0d4437a804b01a223f448a801510fe015402b88f7002e2484094864b0c7e191c0fc8855121e2414742822f031e05cc95e88ce80af001499088b0802f001435e8017105202ac004838f1b22192c478809f26be215200bc0ab0012005a02ac0ab0012043c08a811111ee3dcc35e8017a5aa1dfc02d4015805a0d4400280d10dea245402588fd00ae22c400a89dd005a0d4402580d10dea001448a80151162001435f8d9111e223f405e80ab00ae005c00481370b120e3c9ba8cdf1cee02847788ef5091e36f200ac0050d7e) (ReplayFast.packedGroup 6 0xc2385c3e10d9e23443c68615172e158427e90dd0f5a1d4472d8b9d0e16480c5cf44db800e212426d8945071a3f3a26dc007173621245c98005172a0f845d188d1128a2e7457e8b97071a34f2084c0050d461a9c65f897525dd001e0038109244e001c08487f109b62fa45ca8beb17e62a0432488af21d227fc5738179045e0d8c1878e3122a222d45f644db800e042426d80050ac21f4469e86f88be3083478745dd8b6e09dc78745d98d5e1acc18b908f0bda3c3a26dc00702121fc445888b90c9213ac87485d918022a145018aeb045e045c18784db26ae0f543af83270e6202040d781e71fb9176600381090c9243a445c87f1116217746088a8f15ea17c411785d88bbb13fc00381090c9243a43f888b11172232c46785dd248a0d642dc8dc3022e251450345dd94ce17744f248cf8c9243a427589d1158a1cb430081e7071616d4817858891972bb473983631b8522e600388af021122c65cd8b9914ee22bc4f985dd00ae2b5a2eec22f022e44343d687b10ea21d84194869d0bb922be275885690ff0e2c8b147f1800e04243eec4eb21191f1671e81131f191c362e592e28c4f13ac324865d0d15115e2b085b486eb15842d64109800e042422b8b9517d6189c5738be90cce2a04117830f11f61b3c3c68be70a021c344ff817902220ca43ab87610ede4d24689837517da2fbc1c588c48e1b08bc187931d17de09ec7d5874f0ee6378422a82f30e19189e5f486cf06d21bc45a0838b0cce2a0418887f1263a2f9c5f785010c4d199e35c90a288af042422b8c0717421b3c8f788cb15e517fe3218cee88af042422b871e8bb33cd49ab446d822a0d5c6e14457800e04242ec85ff08ae199c000846d06a61e3498e87c51b8a2a0c5008bfb200e25423e2c9d114a21c1c57481130452450c4d1918a8f1b00142bf8d3c88db000423688be8e4f2b146e28b428ccf1b3c4678c008c4f1b342dd827b217918060bc8e3d11c2392a2ffcb9b14ee47bc56b8601173e190c3008b9f022a1c7c11783530bfe0cac8b385b70eba2e7417c87190cd60a9413b86368c0316ec08a871f0bff0d4c9aa45d982121ae4851800688af47bc084435181724b8a0f5c5ff22850426254800710aa21240848c0909fe0d4457a830f03d62a3c11785d908ae1bc22ecc6c10daa305c2a2c5b92491115e5a7822f123e0e2c22b846d800a0e741cf926288af28342f8817926ae443c72541eba1461a8c57a891f181207ac50685f10de205e41cf8197082704b465843518d7e2d3c8518a8f062213fc3748643183616ec13d8351071640bc5ff86f90b121b3420986fd141a1e9c71e4413a2be4b3c80f435186220dcc90c87730caa1f1c3fb936c8213001c42a884902121bd46038af3169a13fc363835906a2491436e9169100617646eb4351800a24642b085651a7a2ff20f5d11501360132084c8490d7e1bd460384ff169a0c4436386e90c86194460c8a8d0b761bf43e58890809b00140fc8cb9015a03049774007809a001c680810917c22f6c5c98bd717ba2cfc27f81eb128a2f7a0f5c1ff0b7611b436581eb0caa441c1c583508213001c0268d01239a04245f48b9517d62fbc002846b0d9e23ec35c8b41082613ec2808be708ce4d0c057835b1a7615141288fdb06d229bc573441388d611b42a24109800e013468086010212104c6028b4506221c7c1a9836921662baa209c3e10c4e2d2c27f841308ad18066008b9b181a13fc235894518162d1c236c5c108d917fe9b387d48a8b25145f6446d86221b2c3e387e523cd115e4a28c12882716e418886cb2096115a084cb990c4e2e7a003c04d000e2f6c5c98bd7128a04221a8c5bb0f8e1dcc20981ea821307fc27f8bdd17ca2f7c2dc86c302122f8439386fd03d61ebc4008655167e0d4437644138c3a0dca1a8c6af0dae2f642b28e430dba043c1a98359066e2b920ffc311167d07ae3e386fd0fca1f2c912914304ee09ec10f8fbb14fd04265f28bdf0d862f742dc84ff167e0c443e38773167e0c4432e91c70dda0e2c3558e891e1d001e0268109128a001a016c3110d8e1f1a003c00503d6001c4818be91812496c60185b915fa2fd4233934309ee215c0168a02800f07ac236835117de2fcc5f686c3000e2d0418887dd0b7611ac3e387150fca1d4431291731f7e09dc540821f1f75001e0028bef0b7611ac47a88fb11f2195433381ab2502120c1ec83e30fca1e1c3e28fbf0bfe18040ff88af0a0214245f3800726861e341838413098e097c81b435186a2306c2dd84ff07c2249c1b887cb0d821bf41888b4e86a313fc1f085450356480c1b886550aca1b5c1a88bf88a8b0f8460985b90d86358c1888b4a88db197423685450fbb14043fb8be68a8b2d041888bf317da16e45b0865d0e2a1d447df8de504522a02236c3e109fe11b460b8b4f0b720c443658d6288db18fc32e84ff07c20d445a483110d8e358c2db86350fee11945fc8f9d0aca1eb448b878502f215121a8c3e10b721b0c57e8d6306221fdc5a141eb98022fac0f58c0d06a20f964a28c0a86a311ac27f8c110b821b0c1a88655168e0c4438a879d0c4a09ec6f28a8686a311ac30f87e50f8e0c445a341eb928a302c5a3863f19fe094466486e8835711ac43d410b8c7e19747644109809a2e6c5ca8b9917460f840858b9f02120f8457e8b9703371b5c1b8410b972a)) (q (ReplayFast.packedGroup 6 0xdac1da404d800e1af437481f9009a194c29f83c70d5a1b04540810f023a048c59086150b3216c41bb856102e6132c31484f90de603b41c5914b06a62ce43d28b410dea4cac5d04b4197460e848a84b39973630449958aec964307e442b93451e1a2bf688d81bc95034b5420887ff10ad0f1e35e86e90ca60f1c08e812315021bb43148376950307e442b86f114e33c3495f81bc8a7f1af43748653024a4b541e386ad0d5e10447378737008609121e3d17525d61bb4424866d03e1013600386bd0dd229c47a08561009a14fc3608ba1183a2bcc1e38365021e4caa29fc0070d7a1ba45388645105a013436a83c7021e4ca442b82cd0dea2e8c6088bff18362d3c57a8c17061e16ec09b8357064a3c8478887570a7e1f221e3ca8125a9013653886bd0dd219148ba81f9078e14b4540804d0b621bb41bb84cf195a395c2404a81857a16a61b5914a878f07e435e86e925aa06ec04c82bd07620e7c9688411078e16a2538c1f90d7a1ba409292d503760afc15e886500b60ec41e18377257d277657a856d15d126c6608856d17ed26a6604856d17e9268e9a48d630ec20f549b79164933b19ac85543a187422bd2444c32d1fe912a66c59332874308bc54741f1924a07c406280e1038102ce05980bf018207840ee8849124a12ac0de42e983c246f2003c007073622fc1748bf3000e0e6c25488b317da1b0c5f585b923ae0ee41d08be70df22fa45738b41111214043e48800895312a4174c00723ae0ba24cdd1d10671264618385ee85d3001c174899107420daa4c8c39b236e1ff48d6830703e617ba1d0c3b907420e6c35f8ee70b121dfc4c281f307624be42d94985832a45648808f189237119c48d45ef91f61bca174c00723ae1be417444618dea2ff2174c8550bde001c8eb8461130a162409682e902263a8a4c2d1d70212162466c446190aa17bc00391d70742100c2c4812d20ee3a8c1f08461263d0e868eb898485630ac406f927d06121abc1d049858b123d02174c2e9141917be00391d707361afc29e8ee70b121be408189850dd2428c32185ef1ffa41bc78f8345169a1bd45a74985800e475c1cd85890df23b9c08189850a7a100c17390771ffa41bc78f83e1068a2cfa4c2cbf7168e04dc78f497f81be028a002c0051dc901ee002807a92f3001469c4793800a1e4a4bbc0051a6d25b60028ece92cf00148ca495b800a43da4a9c00520f90b7e00282de927b00148cd43ff800a0ffa492c005133524860028cea923f0014928491b800a4d0a306c0050c19245e0028f36922b00147414913800a34f2487c005167112560028494921700148c94909800a4bba0d2c00503490c6e002831a920b00145384903800a4bb2480c00520cd23f6002932291f700144c248f9800a43ca0c3c005030d23de0028e0a91eb001473a48f3800a35a22fec0050bf923c600292a491df001494e48e9800a4952473c005237123860028d1e90c3001443042fd800a0bf20f8c00503e1234600290ec919f001485748b1800a42c2062c00501891fc6002909c804b001401247b5800a425a3d1c00521311dae32e86ec8e4f1f64683467d8fc61f6226dc77f1ec6063a20ac5d123d909e632890e883ef133c13c4109a1461c8c0c74007882a042400381f709b619f234fc70718264dd48a28a8a8cfb001436790630d7243d437889450d3e155432484eb1fba19f4349469f83c2064c28d90ea8aab1664949859a89b7042468081f6898f1ebc72141f7800a042400390f5128a22c427b84e525da4bbc37986a303ed124e75480a301be1a3a20ac00707b204221f1c65d1b7e3d8a1ecc00521ea215c1ec86e90d1213dc27292ed22bd0f6600290f50d4e1a8c95787a282ef1afc7b14109800e04240bb90f50fe107fe2dc86c9249105de20181090d9e136c00390f51f961e3430a86f1264a15841c5839f03fe23e447a8beb17ae2f9c5a08137092627fc2aa835b02ed0826018859a82ef1b3418881371df63bc488583d907c61d943b587010ee21ed434f8e4b06e6151c8c3934902ee082426384148aab27fc1b48ae7025a0444722449383f2215c46584cf09f20da40708ae7256e08ac76c41ff8d9e1bc41cf838b0c2a158487a878d1f9615542498bd903fe2cfc39388cb13fa044c467918a8e4f0d4c1b48dc515c9124e87a878d07c2124c38f835306d24d74574449387c21b3c378839f071643d43c68fcb1d0e1eb43d387850ec6124c2cd80310e4e232a249c0050d9e1bc487a84652396124c83393608e4f0d4c1b4889f0e4d15565fb8b4709fa0c442aa88cb140a044c29288cf8f4e1d8c1ad910a9197001442b860d2295212600280c1268a266a34fc4fb0d3e25e42cc410989b6001c42a8849119600145a78311123e25d4084870b182e22c42dc84df25da4bbc76886f30d5a2a3c32a8599107605cc8a78c1a91971bd4424885509b6001c0028b4d062224644ba81090e16305445885b909be4bbc9768ed10d5a1bcc5468599107619540b9914f183122c61c685ac909312a442a80070c2a15844248be3183a232445888b9910249aa458c35d16992126003861510aa1bd45f288190ac20e34408834b0caa306c43d920308ca13ec2cb46158c2a09e43568f5c8e17001436a934125dd136e26d8b9517362344003870b17261fc600286cf118222fc4ba839f25de17f48e5859b10ae) (q (ReplayFast.packedGroup 6 0xd461a8804d000e0f961f2912f073646dc35e83b91ec64684222899122be0e4e1c9819522b24842222c39b19ea1bcc98b83b087cb001c597804c86df119452f435187ca0dbc457844506a2001c02684fb0a8a0c442ee869f062208bc1ac83231c621d5c3b789451826300c689850d129d1a7e3838a0515d5177635e8f628a8b20b49a38ac5168a08bc2468561180a45a227dc82d268e1af43bf8a51137a2a145338359091a1584543435187ca0dbc4578445000e1af4026877f105a4d1c27d854506a217740bc869f0a022ba45fd822f06b24af234fc179062225143508707182608bc1ac8e308bbb2744500877b141214047234351915e01341f28007105a0dbc22286bd0efe13ec2a28311268e0d440bc85dd0a022ba411783591c6221548a845dd82f2001c416804d128a0d7c188869f045e38dc2ee88d28d3f27745408aee86a3013431f865d13a228043bd83590a0238dc71885b706a2281a2a2d347158a2d0c187822f0a0225142a28b4889f74d1c5288a8314ce14041ac8945151216e443387c90ac2490a222c0070d7a01343bf882d1b223d8c27d87a513ca0c44501844517ea2f6445a8bfa888b0c4435e877f1ec61e9441693470d3e09ec4fe831113520d7c2228c0311660e2c885913306e51a7e41686bd268e3d8c190856d06be251436e88030f9a1a7a501ca091406281613d89fd8a1a16641bb817308ca0de48a6878893cb279459f8b4b168a22d613d850d0b320ddc0b9846521ca1e223d2c82d268e2a145418a8b14ce15b41af850d0b320ddc0b984650dba200c3b887e31c963d3494044fb8d7a1dfc9a388b5140a27f45008bd917f605e48b987a508d613ec87249fd862214044fe8179128a2d1c350c5bb04f61a825a3cc130ada0d7c540c5b91d7527f64fe8a8114112bb613d88b6940b27945a18b3f169605e428087a4916b26f45418a7f1516299c016c1790a0242842dd802d0f7522be1f280070d7a01343bf8a77105a2e5c3628bef0ada25145ce84458dba200c3e6914486df001c35e804d0efe20b41f288af07b224641c78f63140a1114187836f150a2fd45a2822f06ca482c718875718061d8c45a436f861e4d1c1b7822f15da0d649058e310eba1d5c3ce8763168e16ec8b98e370a022f625a3cbfb182622d645a910a95db2d0c59f8b4b0a022a0684f917286df0c3c9a38a8314fe2a2c53383650a0216ec235922d230e22dc3dd87650b260dbc885444595d229445728aeb088a2b1428091730b7600b43f24a05972e29dc5cc8ad7173e2ccc280822f1c8d0f965408aed17360f945028007105a2fdc36289b106ca2a1e088932a87cb001c4168bf70d8a2e6c5408aed061e013435e88af07b22cbc5ee8c01150e3d8c2808c0d04f611ac45b85c107c92a065cd8b470622013400386bd105a36447b1937517ee2f746068a8704f6246450289a3180214342cc894506ee05cc60584650b82439431249a388d614040bc8df30b2524669ba83d903f2049454081bb0d5a14445eb488f80921ed2433c6c5061e16e44d14855916a2fe2417d24106ed1ede3db85928f4b49648b946a190ce1a823b3c56d172d0136003804d0e0b160c882404d809a001c3b38c1d141623244168bfd0ada1c143d2836502222d344ab888e8e0b3074003882d17fa15b40268a0b10aa2d341af8137105e24645d08311172a2a3436e82291006200497e87cd0ec630648a2834f0e0a30525cacc1d169a0d7c8748855000e191460c85bb25fa1b74401880110161f343fa87630dfe176c27d834f07aa1044131810f02dd2466003882d17fa24645a68137009a14f41dc8b951dce0b9c08189851dc60944056870b182920be4168bfd07160e6c5d0889f0eca1dc4725817302f235cc603476790aa013400386f5141a20b45ff87670f4a04445a78357061a1b3465687570ebe1d843b1873122160e2c6588ba3097206a40f3882e99630ee460485010dfa4d242dd8c17118a306a3b3c7671962001c0268a0d174612e44168bff169e04dc98586f3182e4c9c1288f4907123b8a658c007105a2ffc5a78137009a0c5486c83b9172a040c4c28a8f05f202fc05683091ddd1d9e5a78007105a2ffc0268a0d07160e6c5d184b91c961dcc3b3835b113d12e60b981791ae630221a8c4b90daa0d42656caf5022208ac1954c0586ca2b12382c24d0e092fbe1af8b32972b0e6c773853d0d7a1ba41dc82b3056a0ec40d88f1896731b543f649798a0234b2387c9790dd912362868ec71bf6166215bc17921410ac620880ab0a22143c11c8233004906ce0ed8140818f414c70e906120ba3bf40639048809b3d040038583009a001c35e81b3021221520d9c04d000e1af437481b30ca60adc0fc82b11b9106ce02680070d7a1ba40d982b783f246b40e0812506d506ce1cd82bd056e37240d9838489170c3c910422387521bc2026c04d220a001c2c1804c82a321c4111815116721c3c246848b1c2d1c3e82284911c31088e111870f091612446744b399c36415c2479046823b0e9c38f404d800e01345ca811d16712fb6000890296731af4374864303f22ce40de8bef257e4c2c5f64bef8b62127c1bb4beda57e446c5f3c0bf17bf03045edc6750de52f5e95f86f0972b1af45a086e896c31b5c99f4b41a5aa2ce62558856964305fc31487f68a7f2f6409b8b3e878f36640a88f1e8247) (ReplayFast.packedGroup 6 0x325c1ef8e8d2092011c6d08021025518066328a49135a367c4588e35205e2f4c1c58cd90c02166464647698e7e1da26cfcd9f0476386e70d833a9c27136403084869c07044c652c5b926c9121e1ed811308924c342944433886638ec1fd864d1c26380c0208005194a027405880e1090e4382615cc2b0aca3082741c02103253a063e687e3124e47a49404e77947a05e46414e7587f606fa719c69b0a4d38262b288b887130e247c8817f032238242d787810ab915be2b78af29c0f192c03e8e06910f221c3ea4c0b9f22302c0bf4ccb9c660bf466580c4995332a43794b959c2602ac20088f0905f2e544174e738daa242c35b4e578b76358a728c3fb1afd0f9e78983e70466012a1fec3fd066d392e87f80069c8f0f840d5453384760fd42994e458456408a71bc06b19fa250490e4e359a1a0c5406992c1226a08fc2854e2d86224d626bcc6f51705343e0898a4697db15f448980b70fb52f6668784351af52e0609b896696ff044c08a89d092cf3c7c0a09329265e076c424cea31b32055c7cb45bd817e2122082c13f02820414959453390ca16f47d186b305a905ae0b5864f25ae206c299840112cd27765c18b7f170208145b543fd8d6a0ff2339d0f50ce5063636b8d78803300640c643a18c920e82304c6ab0c1124f61cd8bec924b1aa47e643ff80360ffa485c6af17b106fe0df892490470d5c411432789d60c9a1f6c5c707d90dee1bd8e5091f323d448545598d961562260d1b711f1014e02984c091fb364c47e43ff801e0ffa381c6450e050b5e4ee82d68b7b05ac49e431ba36e0c6a102c6c904090f5e1eb85bd0bb5389682490530862417270dc047198d386699492f1027d385e2dd84fd206a48a25d6c5730ada2eb270ad079211210d46cd4db58d6a0cbc6da491f82fe382448f4e0f916a120406081331ae5382e37a8d3a97b31ad45ec85989bf70b4c30b4df5808e102a48cc0c1123122be36a88ae9be71afc16a92089bcf19c44844ddf87ce24b26ebc5fd0b6136fe2b685011d7522be49088ae9b7b051478f4db9843e0ccc88185e29b6b493c1fe4daf86be4bf21fec3170eea0ff4479429b826e0a6c8854c45826e31121d1c3a326150fde356892c87cf0fdc1f387750f6a37fa6d4c1f925aa03f40de4d8f99fe0cda6c4d10d18d1343611b899a99b70c446864c0b8206336a24dc79f25aa020424d4925824a016c208823f18151fee2c0812500b23c4c0fc92d50ffe43a404987fa8ce74d0440886731249360e07e812e9afb34ac42b4d798afa1c3a6b4c13f2652144429a4bef8b023e0c7c4850d1eba2fbc1f384809a7b15f469e4d518ae62d9269ed02f074e16ca69dc56d0ae6311a001c4e100061f6a69cc1171c8534de97b83b09a5b15b458a4d2b89e61c2a691c4cf0dd9347e356870e8fb740bc3ed87f6800713cc210902f0fee15f4001855c96e31b143638b709963108440d85c3196237047124d17861a2cea688c6b50d5e34ec3084d018d8e1b0c5bf49fd8b8228e2473c64b13fa3eea0c6c021001a0c6c4738289031a031267fc6a91b5d33862e0914e8d0b1ab448441c5873e07bc1d886850de5067e0e2819f19c23c8a677c5c108d62bb2675c3a50de533a6378906319cf0e7c48088e896db1b0c5b64cdf8d660c5c18c88611cbd005e01180210022091400b43898a263e442cb838919b738242ae4cd99a8207840998336923f247c289818920a9335e19a833b024223ca127c24f11e60cda669c335066e44047404cbd817e0a4c65e499b862e266a664d1e30f4532f61cc857a99631b6470a40379d5200da576c31115d92db636286c716d932b608b8f38988723d41d84b498d562d22608d18504a63036061913c981708dc3da4c05847e08dc2f3800498030e2c5ee4bf5862209ec87d4bef916a3b1a5f5c651071d2f761b5886897b335043784b9f81c20b125cec0e11ee12e6e0968db0973340bc4ba89028fff16b43ff92d4898f4bd408b84c70ebd2e562b4856f188101ee075807a96931ac48a486ec968f3c340de43ed87da362259fd31300ba19b423f40ff81fe04aa540c041008a070252fc5c31ac20f048c24a5195fe1c1c2358b1c9413114c3588424940f02fc05683089403280422e4a0581da0c224b3c77512cd280e057809e94030f2425849fd9ee20b124f2c03b259214ca4bbcde5211a25dc82148538ada2eda231c56d0ae6310201bc853006e118a4eec5730ada310a4dec023002209124a7c00d0141247e28992ae8437086c31c49199afe4cf46b948b58a1a167667180fd0b3922be3da86b690cf07cc2d848558d7a143435b4775824e1dd2417cbf70aca2faa409c0990381182635886090abd1e962b9856d16051dee07e81988eeb047c012447b8b2e32fc42b847b08fa3cc2350c6730ce2031234fc4fd022e44ec29245458c8613e228ac515123d142e07e812a89f722542bb850b021e06a2222c1e7088913be3249190897315dc28541a9835200bc0d6444589d616d21f2c2771f750d46188804d84f6268a003c0070e0a013400383e506a10e8618384ee86a30d445d18c11009a001c35e877f169e2a3c18883a1141a12e44168bff0d7a36447b18be5183609ec4d1837918121dd43ce882e87430d445d1804d169e0c44003882d17fe1b3435e877f18220f6448c8c091ec62bd41d0850106ae306c8ae85bb1025)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6841608df7011903fe05386db0df2162407f8d0d198e33666cc8fc904d640f412a8fb6998f029c36d86f90b1236641b3905f12cf0ccc299cea3028a259a07fc0a70db6162437c86bf000e14cc78f8cc7014e1b6c37c85891b321afc83b92dd087e424c1668f610daa173400880ff028a3a8a663c403171b49dc8744b63804200440954b57998e0cea5a9c43f1ec2424a4d3c4510dd9187637a8b5684c71ba42fe8652814f098c1a9861d014e0cec66385890df2386401c83c692c71abc6f38610814f098c1a980a70c3a098c1a98e190df216241e348418f36001a157c2af23b91b4e1e690cf266518767d98262829f053c13491fb1ffe18747fb40a79432029a015c5ab076900a601580291b6105ae02380490675053e6ca8d670c3a3672031c2631082018c2b0814f10a205ac212850f089716b47b0829f8da63aba0b5c56110a216b40eb829f0ac20ef437182e705820a742b58aac829f158446c89a7029e10942878f610da635ea0a7c8d908963a9c6bd406384c61afc0a7885100c605ac5b180ab065e336413c8f5916a62e342668962971b219460280ab024e248419792dd0daa2e325a9cb5324ea133c6754cd982d6301443280ab024e256c42890e90ca613b426f870b16a7097496e85ab16a633267298ccd07612d8e60290e9066610a420885ab0d5a143c28882b1119e2d8a602cd9301212d8e32984ed09be2d8a5f9c6b10d5a33225b1cb63074a1bc25b1c93d076105ae42881d7053e2d8c1f783fb080205ac01388f10a622e066cc8ded20792d8e225885121d2129c3298b6319fe1b546f94b63a4ea2d4e1d292f6853f0a7c593c5e721d10a7e024833310a243a425386530e6e03d415d87b50a6a16ac1d8912b005f352c0178158804f03b4013406384c621040a78851053e1e6c87483cb015616348ed879b0172018c2d849638daa4cca031c3ab00c612c4329880785820b9c371458da11616c41d386f287970ccc20883cb0d5a1ac41418253230a030c410429f853e4a0c1e0934104a50a7e8748851040e14c414f83ef0802179c478429f90a2081c298829f06721abc2d8853d874e1bc214fc8510d7e0cb4024829f0a7a09e4119933501ea22ba29ec049040e14ac2e78244853f012442882070a5643a4794829f04f20aec15a8233266a23dc09f853d19c63614724858d12c63fec133903a853f3ca402482070a5643a435f86532202375425684a3027e14f46718d85053e16c22a1cd49005e33b214fc3ab1c9216344b18f1d053e42142a18aac8b1b36544038d3f0b1a31ba4b1c43912c521464a0803b259202aa0a7d0e9134e21447b084cd0896143c21285ab076a0ebc07682e3029d214646c90e90d7e2c9c96e85ab076a0ebc07682e306120acc768900b099e132c82c861d10a12c9e0eb905f1c3a16ac0178f86934f23643a289a7140741746bd843f2091269e35f92830782094c8be80c30b5a14c4688833687fb14c41f583fc91e323c478c809091b3250401d833a916319341c748418b060eda3c7d12904aa0cd4698833a8e8b35ec82e843920a51b963ba83368693422c7e5426384c615841db86f884c71afc8f7858906922ffc5068bf3022621e43d887210dca14cc5a781371c8205bc8e883331dae098c1358ee104aa3bb2372c58917fe38649368b4e8a67050499280bf015a03040f983b10b663b4418444bd826e2e1220ecc49026e2d9a1a4c4bd23de162420e86d50c0214cc1a4834312ce1b9409b8a2f1c2630b21a4c3491e3d1b964f88e1316b1180699286f0883b16243008d0d068609642998ffd12ce10745b9825118f5107609b841d13e118062c4853312ce0d263008a2f069231da300c4fd026e431c5c245338b1231245c08b66897b47bc5258c8118ce044c43c87b10e422e4409b848780c205ba20ec8790f5a1e441028e1316a50f5e3a287a68693044c1ef8f55126108b613d8aa280ff01e403f84b0826b04d4001c22d135a0d2403487f7205e000c593839f0b66145c09d80a5883a2402034c22d18fe0d245248ca1135a2e3c09b83d70ace31946b490e90fde30ec2238c9d04a201a42998999157e049c17c8089014a36dc1708dba80d3194c77183e700d2096c79482e1024e280c16043d7845a0d2463f8b8f026e29241eb8c651ad23c7a1ebc137135a044c43c87b10e4205b40f383d70b66138427989030de60ec4224c2e50ce9111e36a93411a561bc448085b4869315f41168a49171e160463f86cd026e1584632811310f21eb43d387b10f221d8c390816d03ce0f5c64e8251069e0d2434e8417871620d468343d7935a34ac2d8422d86d21b92110cb6304a2317209ac1350442306c2b8856b18ca20b463f42218ac20eda09ad1ef1492306c03081351b32250467e803b00d63a8c7148339015a038c142817c826b306c3008061171e29244d68135045a15dc8748c7f026e088420b865305624cd46af83d6882f08846da8279067200ec88083d7827e349a116cc1b00c22e3c4d6857721d231fc09b8221180a2e52110d3291282349a09acc1b00c22e3c65089ab134e31942c48487022614ec64b83df11b214a438e878f0f5a05bc22384490ea204d425e83d70bc6396c20b8221045a4c62243cc1b18ca121c0688c3a890f13642434601a0be18042bb8c7f171e386442046018b1222c43008b8e9163292463281131836) (ReplayFast.packedGroup 6 0x22ba0ebc37b0056075c12c83bd0dc5075e01981d70022049c19c86af0d66304467f41d786f600cc0158c0504aa219400282ff0d7e23dc012892107820fac67f820703ae0ef487481f705ce181c160863d0ca507de10381f70c2d0dee019802b000a14c4874833907de0044021840104b21b8c1d5837a88031acc3578cff230a30342e943ef980a0ce46da8d5719fe096437183ab1fd60dee030854285ff0014019802b07de10046028775164e23c2002c02b180a00cc002886508a2001c0158033180a001417f8255096a10443ba90e909220dec27684df0d56242225ac02b180a001417f8491268a12d426ec60d19d512d612c86e2892300ac2c6879a88a33ddc093895a886b3c7421f8f0a868b349c1a28d5c85ff00ac0028033180a219435f80ab024e0cbc45742558d6a143c06ac775067100160158033066610a40158033180a0ccc002823f001a04fc11c804121d20f2c20886ad17e63ca412a82ff0c36001c3cd85ab0dda18ac19e83271aba34246768d6f1a92359c10180d4867b3c2c74b81431f150c9e21a8f111d32050c7c742ff80560ccc01984110d5a0f2c8748c050ca6001c218879a84ab00ac1998033079630140028239047e095405e80271081095601583a500660f2c199841117e61ab46028005047e001c3cd84510ddd018e015835300c604d2015c8d90055068632184b48057035c0d080330bba00aa0d0c02b0066068402482ff0a7e095419341a1806600ac710823b0a7e44044de80bd014e35c40938dd509ba0684003879b004e3952193c0bd24990bfe015823b8d7e4a5a015c02b01af0cd435786b501ae09820a8c309073a0eba06bc6bf0f1e20ac1d6408d90e2285c5d58a97185e09ec0bc8eac805708ec29f808d006600ac02480d704aa3f3c92640d7a33a035a015c0a7011a00cc35f802b084a1ab4358850f233a461414180070f363dec72a402b811a08ec0198d711c321afc015811fa33a001a015c02b07a6047c8ce89bd029f1e6c8be8690823f00ac19e82ff15be029c0158327262e280c0a7815080573dec015408d847600cc04680490a7e095411d8033011a012408f8b8d2499047e29883370a7e23cc1fe90e907de194a046c033047635c408f83d3011a1094287853f119e124229fcd930001124621286ad21d235c409382450922194c00d843189da137c484408d886200cc70c8d710a5a160c11d83d30662029c24883470c221a24369808d0a7e3bf2369c36706b62d3a344c79b04ba030c05883091ca9184611d84910d7e170c36a86b68a670a4c14b80af017e030c47e415186b60542248d0e90ca612c405c8840886308ec2d583b5075e03b4171830887a745b48ad43c78092101a1bdc2cd093e0f4a12ac23707de0a1206bc0490a62035a11dc23b066a0cec357825504f20f1c1d6837b07690f1e37883a9134e16c212ac23b06760cd418b80d304f2249412a83b5036e0b0212ac6b30d5e0c0412a9185003a258a1bdc1b706f60b0211dc23b0d7e1ba415d83ad2246395219ec0b90f350a1647986e484df0cf4726423b847208cc11d80330d7e0a14137865101ea4cd420387b507820f1c29a833111c10f1e2988d8e850b09a411c8233047600cc35f8d71023e0cc414284250d5a1b4c3d14285806635c41da85ab0d7e047c19880070f361b54369426f871e00ca134c6bf05761ba20d0c0b922fa18f2046d05d2092124470e40338342023401d88d9259200cc035899b06d23b1405780e501ce162437c8007227a3f24134825f207909a67f68fe708623fe20d0c1a1133609a42c486f919b109a61e381a1811a06848f782690df20a141d58589011a001c6cc903d04ce3ff479482e71042172c177863d017a02e420192dc84d347bc37c858920be36641378269207a44a47fe434185d60a42142d1ef06820ccc37c85890a6636620d0c64121d103fe128819e811b023407f861119fa399c4cd88d9128201ac1a9836906723c64056830701c6162437c8285052e0ec40d08df70716272c4dc89c313761b1c36e911d113d184604680ff1336184412c913f11651a0e7dd82d31bc9184607f83c70df216247db43c786d2331a1dbc255227e0ec2023c32f008e005c20440ff807602341e38b550dc2184419683ab01fe1a4478a801722fa081c00340ff811a1afc8688b550dc20edc37c86bf011a184407f832d0d064b7400346839ec2133412e8f25002d03fe02490d101fd18465aa86e10b5a2d5437083b70df2023435f90e90c8e1924341868919a6100c1d686b50d5e20ac003861112ed1b86046858906d21b84357918f19a52d569ba808c92cf07ec47d43c7878e0da42c485b5011a259c1d8937509ee139449e4977859a4b724b3c3c706d216242d983c7074a4be404643c7878e386467943c786660d0670c81190e3e162219ec87d12ed0996653833d04ca09a46b6433d9ab609bc7eb416382c60cf48208ef8867b0d0419e8f0082c73f847f1408d811a49fc1e388d9128200ec019806b06d20ce44cd8cff01ca162412c903d1f92097c7fe414d829a058a1e3c08d16aa49fc1e3899b19b10f1e046927f16aa36644b38e19078e417a2fdc5fb1831331e848833496ab47bc2c4415182a22d5207fd24b0811029e894912b0759023607f8cfd014e1b6c37c8589128200ec892806b1e32266c00680af015a038c07282990326)) (q (ReplayFast.packedGroup 6 0x8e419686bf071203648938107004222542018849053e42a430287f681b34d1495084f901c2036428b810d23ae065a06cc89523ae036207ac0f52119036600392bf01b23412092c6bf252e011e00b83b122560ccc88091270087373c6a58047008503662ba80d881eb13dc27288e711ea425206cc571008e33745124063846e00962e1892b0a2a0092027cdab1b4e3a4a023c047028a055c75f82671d81011e0238e5d04ce3962023cd150296099c71740438286349a00bc01701a200140218895029d010e00b8005008615dc46191db08a61ac435585c701de0ec48bd8047215216c2023c55f0009010e00280ef000a005c1d8917b218a114c41688c2802f001429d8063017a005c2bb899b00860ce478c86b50d5e0c6400381c7074e1e042d5931b0abe420c86a8061039a35bc69f8d951b02365c6938d9b01b20b440274043800a005c2bb806304f21afc197804701ea07ec0f98ff10b5644b425886e300860a8436c86091bc6183a07ac005002e15dc4cd81c6802f0da4031827921d202f40028017112a3c644cd8007024a12b425581be802f0da40318279017a001419780f51336005c2d783a71fe244b409281d70a26155c0bf404f809e130a031c00500c615dc0a7c99b038e03be1d3902e80c7018c0028207112a0ce42018319000e053c0fd878101dd081e031800501ea266c20181c703f63fc400380ef81de06fe019816b82d6110421e8d9682d7361c221907481df48f427c406389de03d44cd8c050d7e018c0b58f191ec61a0c0e381f30b564c5434880ef264e1b8a0b5c06301ea100c4cd8c050d7e0cbc0df80071ec61a0c00b81c703e606dc2d5816a838f0edc37141bf865e301435f93750dd218fc19e84971a6a16c2031c00500c60ce418c814f0f02499a0a7c3b1224e499a031c0f513360da400286bf26ea053c1d881b70dd218fc6058063024b001c14b8cd9053a4a34092416b8f3603bc958414f81ea266c89f86e2824b15c455140f5905a001202dc0210811010e12c82171bc62102017cf8b1e12361a002c02f1c6e0012017d1ef005e001435f804303f245d48a58589024a36b40e0816b0dd20ff47f54043805e00142c480431cea00140178589180a010c6da8e6f024a4b5435f86e9095a12ac07a4043800a00bc2c48125180a1afc02181bf038e2e52021c005005e162409281f903764b5460286bf0dd2016c02183c31fd6457c174814f0ff249320a7c589024a39bc78c83772041016e092805b0562168407ac3cb1081016620180f50e6e049402c888f0a690356090833312b5012e2d0833325a900ce83b9093087e3662017cf41000900ae8318482800b00cc4288005233a00cc017802b000a012c846912f2499012e017802b000a13ac9ba924c805700bc002802b00661afc025853106721abc18b80d504b21b8c1d293170ddd035667f83c10801012e019802f009614bc015832f024e001435f8865180a03541de86e311c20962017c0050056301401986bf005e0ccc7b183cb082210a45f9850f233a001c193814e8157436c693402f800a00ac6028033005e02ac2b084250a1e001c2b0844a815700cc0158c05000a00bc055800681df1a443318665018a07ec07740ab8d7e0014019802b040e30147b180ab0a5a0cbc1058775029e139427b85ab0b9e09520a7c14f075616c219ec4e509ee16ac7bd8c42841700ac00286bf1ec600cc1038c0504161244193c4e509ee16ac12a420b90ca1afc0558023024e0cbc60288ae840f00ac0198005180a00bc212850f03ee001a0ebc3b103623b9a031c315226a32f48ac402f80c600ba06ad12f233a1cda031c6470b9210aa017c64708561acc2e380d4800b0014017820703ae00bc019802b000a0c5c011800f06d223c4003853110360fec78b85fb041618544d4832721b2018c5d18b4f141a2ffc5f28351151d0c9e0d89159268a16d2105cb810756009c2da41d7805e00140eb8207846e001a0ebc02b003e003c602895b000d018e3b386f5169a2f8c5468a0b06a22ff2017c0330056001401181d7046e0ccc108820b064e1cdc01785350d5a461494183ef040d00be019800503ae08dc19387370056082c10f801f027e0c5c1a986bf0ac214ac87480bd041e12b403186c10dba200c40487cd0e7e1e446dc833d13ba1c44179802e867b14ac2e743278056075c1998033085200cc01581d706660014106820b042208cc00f813f180a43a41e584110f362fcc2d583450f36009c6e78d4b067a050c1938d26868b127c80a834483af00140eb837b07d61cdc1f7c4a721d10fae0eb837b006600ac0028023001e23c4298881b07f63c5c01380630aea2e021bdc00503ae00cc0158023001e23c429885ac83af001401181d7089607de83b92dd16a636620ebc0330056075c05e8005001e301401188f1062e1afc0fb84910b560d1627682ff89be09564818d3683ef14b42e741d7805630140eb84910b564d1426e8cc883af00ac002800f0066008c478852d062e1afc2e74005800a0bfc0034005806600ac0028c0503ae012419987b50a6a0bfc00281d7009200ac1228033180a1ed419683530d7e158487487f90576194432293351be6018c09f86c10dba200c40487cd0f2236e40fb8f2913ba00be01783a7205201841a241f78066075c0158c05000a012417f90e9065a091432893350d7e) (ReplayFast.packedGroup 6 0x2df46448c6f146e094409b801489232db436e880310021ea43dc87630dea0a7e5b68477053e311c71e8a2c853f140414f859302f227bc7168a4288ef31b462888851469114698985ed0de50a86150800487df4c941f742a1854237fa0a7c76b029e1aac2f8444b82f21f12221c5131c0911067738bdf22b10f1664c81d707890cf65b191d10679015e188817900ad10fe85c8526887b414c8248bd91c4910d609b8f0a8847167424080c1026616620eac1d5266a338a0dfc1bf1031106620c8bce86a32f3c5228c7b19122e2c61b8351157503be0778c3c83ff0c440ff41d783ae325a20fcc33192e2f2c51f8b85190a2adc1a88c768833291463d8c89186e013455d440998c2170408d44018c7618d4337908087fb28d45118a15240a28f2147d1d1051d0fee5518c270112289215fc5e120d616e464e410b82161dac15f86ab1e1d0fbe5f3814087d712f463b43d1994230f45c88c811582292c647835117a90f3632b9362879702246ec43c598b631dc64b856718b63214649910d20d247121e1c1b71eb216d21e0d0ab04961bba1dec1dd0de10e2654b8abb1546329455b4291852217b429c437b952e272c55d8e0315450da631b86390ba211fa1afc19703c21bc2163c703007e0b1a1a2cdf11cd50cf62ea8932829f18fc32e814f0ed61a3c35592cd1e1d053e3b592e5029d0c9e7218d88860f1b6c2ba89b085d315b44b542d1986a31e47ce8c5e859f0f846b242bf8c7e197425b868b259a008c97242b1925a0a862c08d1e853f2ecc055852483fb18bc41d81fd236108b636a822c852715cc27f8eba851f44d48ac8269817e0a4c731426798362f942358c0884c70f846688ef684af1064690424f908a37ea11cd2af018908b62e587c32059082e69d928e840f030c12b40ab93f2044c5d9405f80be02aa0edc4f30b6905ae093816a83af2f2c13d8ab683ab45e448c87a0839b0b5c5ad86cb1f25072e2d58b46838f31941168bb4821b1744491810c837f06fc0e38c5a829f1aac0a741c787b60f7c61941bf87ba0f7c613416b8f6a377a0accb91026e3202023c1db008d053e31f865f0c6905368a18fbf1939050e6318b651b5e316209dca25176a2a8c6138c53083a02240bc8db2824b1bd40928c5f188e2d9462c8bb318a216e47df8311051d049693785250f5a1ebc3a8880b086e04841af8b828243178c7df83e11869046e5128c53176a309c9b18c4881af0b5c06b410d88ee4052083cc59221a320a07acc3d1932327c6528c6681df0f84633404b8306012a06bcc89221a318206ac14d1af63e1c0a58efc8167107c2e58eea80970e6477340258d5e403a002c00500d6038c07385b0802f0b0416486451d39001601280050e8e005c434914b22ea1afc3749265016603bc13c80d70602220c482842301aa012a077c6bf2296499443482e303f20c2407685b081af335c1198239049d024e2e0855880af195c6704025802e015c012800506060c1c29f891a804b005c04980a71caa024c1348017004a015e04980a71ca9009602b8017066e0c6401282e307520c24056813b19e5015e049853f002e00141988045235e00941d4806319a6034402b88c31c421f6a06ac4f9099e1fda049c01701ad018e2bb85ae80af1afc031404b88062102023cff125e204ea00bc017180a0da400286bf008e015c13c804b10ae46bc0fc80ed251203d4184817f1b5206f405f88f92235012e023801721d22d040028c05002e011c874915f00ae02cc0688279017a1afc08d885703f2098c255849f02fe0e5c57e4047808e005c35f86e924ca024c96a82bd0095024e35f8005002e011c93283ab0dd20e940908feb00960c04159857b10ae13e4265934502fe32e2025c02710ad011e00b80050d7e011c02581f922be1ba48ce80b30bce179432080d5012606ea06ac6bf000a1d1c19791ed25e501667518dbd1b31012e0238017000a1afc02c81f922be1ba40dd888305d21904049804b10ad024e78c83390d5e247c8104059802e011c602811b01a9011e00b8005008e03bc02c4047802e215c00b800522be07e460286bf0dd2011c083810d0ca6049496a809310260afc2508ed112a60ce435984cd2009049635f8005002e1ba4023915f020e0434329934503f20ccc0e380231e6205fc65c80e10dc63b441768b6104b504369a281f9000a19140258b21021a4b1c0dd410d823604845384107802e07e46e44047800a301402340f589561ba2077c5770805010e0df8006802f005c1d28025a05e001200bc043004a034400b83b080bf03bc7344017804a005c1998c05000a44ac8748279000e440489385b1203a14ec27684df093e23d40bf81990156017c0778f991ef23dfc7ca8f3303aa0b3c26140ef82ae4ce2055c0ab1a11036614f92dc804b0094021c0ef0009009601285b0806710d46934025802e00cc35f8005065a0ccc11f8c05046e0094021804700a31fdc26787da808f13dc48d4043912a171432083c51c0900ce00b8333000a225419686bf080604940238233000e010c0b5879b006615342a48de3079a1754302881080870ec409280170666001444a912b000e100c196853b0d7e2e7406c80430a96153c2a881031c2a1adc7c883d102b2352c03080cb039635bc6ae8d3f1b2a0b3c02884c281b3005c1b48333000a0ec48958c05024a011c11980f5000e))) (q (q (ReplayFast.packedGroup 6 0x4ca45b180f1090a24a40e983d101ae000e002800306b605ea0b0c16106a1074e1b3829e81e3171432084510802154c59f4057980a001402b80f0833f462c21f83e1185904d6114819f057d049e54c8b5b08c60b5c5d6928b04f608a41288f9a820f2a4c45c8a9a81ff15b455340f180520ccc0788005180a4ca41a9810f0d7e049c3bd80ff017a139c79e91d1067a096414b86c1020e0f1409a815900a616ec445814d04520be40928fb90756115a0a6ca75157629f48c3813b8fb2486a092c88b04520be40ff814d03d627ea083c107028503fe01486bf01e23014093877b06660014994810f0e6a03fc5b191d11bea096409281590276158454c8b5b05ae117c17c825122c23f6209dc389027642e429287ad0ea2070c44c819fa28a39f2093c3bb01050496014873501e20d4c087877b024a041e24f843710061ea437a810708ee08a48868aa081ff001435f8865024e1604041877b01ea067c07f81d314ea29f44e58aad156604dc1fe41d383a608a40e1c1c3147d074e76c81531aa5070e6428bcb07d60ff20cfc0ff0dea067c2b68aaa833f15b463a8c6d145a2eec11481791e7d03fe7db82e1170103d68bb81db218103c601486bf068603c40be919d23a209645b180050e6a4ca41a9810f094e04cc0cf8485053e000c1e880d7883204ec06b810b1395035e06b8abb14fa2ab45598a970b820f3206bd0b905f203fc13d81c30f5a21e406b8b7324f203d20e1c7190f3a0aa48e284ac833f108c2aa859b0d5a33520bec6410dd103c60028c0506661afc43281270dd205ac1fa84950c8224b435683c1043a096c99380f0829f096417382171e1d042e51b8a17145e27ec52289f11492222c23586c901e903fe5e78b3d17862eac5e9825108d602247ea897f1bf903c617686ee80530cdc014883100ae0012064c0f11441015e27885b110ce07ec1d385ee805320c401483390d7e015c88080838dd2020c25386530326485c4ba86850b31020e04186290dda1bcc7ba808d873e064a041cce304121ab41cf86f080af20c4014833905be034400286bf0dd216642cb85e70c820f24253819300423cc42d891a308b900a619b8339000a0a8402b8029010644040cc813f137a3ca410f86bf1b2213c47d4814f1cda4b142428015111604ec20f80c9011a4cdc1e59202819304ec00a841f193a30ec1319204810700a40028f29043e13d411b823f013a430400284f50c8e138c48186770d7e36442788f81232e042c568865505a623ec17983ab03a6158437881c30d56397c1ea808300a603cc3d686f70e321c243c1805f020603fc06489cb1bc227ea064c113033e369466e8db11cfe3a8474f82d9072209ec06440ff993a2e3c07f8a4881071024632405396fa32245e18ab3191a094413d8fd0805300141a986bf005244044de813f16da087c6c884f11f52053c2428e6d00a62a645ad846305ae4a1c5d6928b062216ec7df827b0f961dbc3a486fd06f2163c3c4405396da1b7440187cd0f52014c0418e3d09fe1b7440187a901e61f344df80f1228627dc5088a3919de27aa07ac5c115d903c651d88b91425020e0419143240e21c4610408382f6308c622887080a71b7440187a90f9a014c07881130a520f5404140f1946222e45074083809e03d2029cc4f2286312a014c0051e52087c27a8237047e430404e800509ea191c271890316da0d4c35f8d91232e13c408582f30756264456881d30386158437886dd0d56200c4048e5f0e7e0f54430844d01e21ee43d4805f020600a41388053219a020c07989c0810738f45488a79056e0882029ca6d04a22aba014c7a90e9a00a402980f313ce20f450f4053946637844fa40298e9a067c0f68da519ba0b6401482ad054a020c0be820300a63a7a07acc1f1c8630a202bc2a1066e001419c8f29043e0d4c02b9101027e066407a80bd09ce050c09a815906ea0fba0accbd5191e292c0ac83fd82f23af21f7c015111607fc0a68a3f139627ec17c81ea829b38f408987ad078a1d440a641ff976a2d9c6308c4903fe316a0a1c49f16da1b7440186f50f520fbc0a18e3d08ed0fbe52392fd147903d619c80572202066409f82a11e52087c19b83531f52049407a83cb85ae098e00a813b1116159c63b8a2f185a16e4089826281eb0cdc1a98339043e0a8402b910103323ea4092813f137a04ec1e583fd022603d21e5cfa90a3a0664794821f06a61afc24b86c116de14f402f4125893e2db436e86f5024a200c1fe80ab0f5211dc0898179184a0f2c550405785420cdc19c8f29043e0d4c0688fa909220fbc14f813507a2129c0cb8419002a04ec24b8e270ace2a6416b8a2f00ae2ef2256c089186d106634c84190d921b2c5b944a7817e03041cf8bda802b0054629429f853e127e37a820a853f2db436e880310021ea43dc87630dea0a7c23b849f1c7a291c2358a14893f318c2358c2489230a8419b835301a20ce47d482371e521afc228866f21022cfc02e802108ca34cc09f81990d82124454c8b5b04160b5c37a813b0ace00545178c2d177a09440bc80891b8d12467d48f29043e124409d8497002a2f54525815902f2044c71544978276005424b8a75157629f44e58aad04a204dc0bc8eaa892f125c51789fb148a27c417c831104a204dc1388769069d125e0898e3d05f236c43d680890e7e30dc41e8b58802b) (ReplayFast.packedGroup 6 0x1c945e5401b8026015403482790d7e02d400d85610192004c36a86bf00aa09e405a835f000a111c3008971119a2134048898302f20d6c09b8eb0816b14345a48e72803701a400980c900261b541af805506964d0413c8483003605ec4f88b7d16b205e423580050b023daa00dc0130daa00142c08601088e006c00580a9016a024489e90c104ca04641d48162819323b401b800480d3004c0028069015743d469580c880d3032c705805504f2004c1a5872501961bd45b88367086e200c3d487b9015601a407880f90b76461c937927308ed03e66318c8b1a1e4432065c055002600142c08447012200142c0844701961bd417440cb8d7e1ba40028581088e002c05490c1016a006c89e826505760982064c5b1016707ec38540ab979239dc25d40558026000401fd30b000a34ac9a089010b6100de2c08446802b106c0594013802a4dd40558029007e00dc00a8279094e000c064810b020e0154104846501960c44009928f01ea0b5a009c0f9002603d463d8e7d037103e66308c6701eb218c33e921a81932f3c59e89fb177a2ed45ea921b07ae21e2055c015007e00dc055827916da03e4064812516b603d46bc41259c160d7436e8803101220043d487910ec6049437a82d1192104962e08417162503265b6928b02f60d7406486dd10061bd43d48c63110a31f207cc10b002902ae13c8bad16da042c09280f901561bd459d40ab86ba1b7440188090f2202ac5e28881174902ae2e0921b01562ea49b28bc8824b2ec45e38ba7179a3f945dc410b8d7e3c6a01bc015007e20c401b40ef8b763fbc393403797d6001435f86e90b02192c1f383c3094e05ac0118317046600dc07782c1050e1fc442d40ef85f60eac3f885b48027327c64080ef002503e637a8bb280ab0154065cb67171627c45ac8b5b1c05015601490b70622015416b85b90dfa358c3d3810b0a42067a02ac311005242dc08580cb06b60152065cc2f142e30dc0b88e3c80ab0c441f088811ac6148c3b285b90b7e1e9c9968055148a31ec64490fd02f2044c31887c5026e1cb439d80f90b46021c0658468821700a46308c49083a4d24128835b0e020d3a083c02918b628fc6498c77170a0944188887906b60fac3d38763069d03d61b380f181ae22e430e40d78dea2d92034c6dd0dea200c5d988811751014e37a8bc8807f08ec00a403785aa0cd41198284805300a45b986c9171500a636586cd18f50056000800501ae1afc01486b50d5e085418c83171216377c00a80bd09ce364414b803700a601a401f8331048a22244de8b6f00822802034c88b0632066409f8159038600141a9832f065a01a42dd80f10452049476c81491ce103c653a8abb0d96053201bc367006d00fe002833b16ae386c01f8039140100de06b86bf002a364405e8005000200a418b86b51bbe242c1858143093e2db421b880310021ea401b82290dea2af45508e17155500de5b681c7004b1bd462c401581e200040028029062e1ad46ef86bf0d5e0854012829701ae0054674890b00a6222c1e8841f0616000c01b85bb08320d445ad80578fea04ea01bc029121603c401280d7083e0c5c14b8001000a1ad46ef86bf0d5e08541e8800300a6049402b40158052242c078802501ae107c0008005062e1ad46ef86bf0d5e085418c830b065e04fc00a888b00ae04d401b81cd0f95015e5518a9706e22afa01bc41f026a042c11487d30faa1ebc3aa8e3d00ad00960788001000a00a418b86b51bbe242c06b86bf0d5e085401280f506320664002832f065a04fc00a81c3020e158416b803704c5041e083822906f5041e44581ff1db2481499b40f18052242c00080d70d7e1ad4357821501e204ac831810719ce1bc2083c317052e2db400080050d6a377c1858353065a049c36e880310021f343d4816103a6041c86686fd0b762ae20e9c229228a450c5208c871c7a31720b0c1c702c22a720e3c327038e13fc37e8e3d13fa28ea0e3c113146105866258c21143a31045d7804d18ad04ae0788001000a00a418b86b51bbe242c0e940f196da00040028029062e1ad46ef890b01ae1afc35782150616176401280f101eb1bc4484839d073e240427983b501ea3a54198826081eb0c6435786b50d7e0cec44489bd16de1c4a078c35301e21bd4105843710061f343d4847705a216e48a28293154103c623186f5186231646418ab5147a2f24044844a81af034407880290d5e000406b832d0de2078c1988319000a0c5c4308cdf0d7e1ad410a890b125a03d41e8800302560d442b08b5b153205541ad825105f2467c7e9412b81ea03c4014890b000a000466f83d10d6a0c6418b8861125a035c7d486af0de235040f18331043e1afc10a80150006222c20c83510b82125c1ad814d167a0be40b040f5800200a400286b506320c5c430892d121603c466f81d281e300a40008319000a0c5c4308e2081af00a418c8005062e000443086b308a5029e728843281072ab40448c2c80af2a8c0e38f7d184d00a602b86bf01ae00140008335220200a405380828053035c02b80050052029e87f8cd28053035c02b8cd301ae00a402b8335008a091410889bd014e001435f85811e7a1ba407a86531caa16bc13681fb0611035e02b8029000a000419a8045046e05ac285812b05b600a43bd80050002015c19a823702d60f4c06880a7021e)) (q (ReplayFast.packedGroup 6 0x38e4a286db0116049c10a82031a02091441680e3061e03fc11392ab22d21d5c2b0876f091a096407b8e4a84b328a46398b6b17ea31a207fc82d138a03fc54340e3905a29ec59b885301c50916122826b04b60964136846301c509b655384c7153909ae36d8003015615844a3932a848b29ec59b824501c6158405542038db6022c09382150006296c57c89d90e0e2b3456e827b0622080c4168b111346058458c420381161b6c001836b040509962b284fd1d750856001839b236e098c4c880c106d60852131c00306d61ff2093c08b024e098611c86f501162ad46188b83147a089c04480e31bf2158405a423f87361bca11cc6db00061bd459141278cba18fc3fb8493047208fc1c7894501160914045825b029e049a12dc9eb16be131c5b54127811609640938a951856038a12cc9c5143a28a42b280e2824f09642638a9d024e315212ccaa7024e31c2122c9f7175e2edc2b2813a847f18fc1c786db000619743fb91c301162c4458385650dba200c3d489471c8508e61cd91c6846f234425b41d5a2ea11ec11c41d39ece4a9c23f41618a1a2fbc0b081d503a508ce35e9296844315b4515421d87ba001a10bc3e10bc505663e682290eb245140ac8dee842b250c1d781f311a1084617883b08417362c6994203825a3ef47468947045226da0ffc6f51a05033e376844f0b61023e067808e83db0f3c31a41e9822e3d6a0f1c5890b5d077e4a7818683b707e446b41d382c235fa0c3c1f9197102961fc83e9030d009e0528026839b0dac7de408b9106467404541c78ac23d02045c08b014a022c08d86db004f07e42d880270b51070e37a8afe83731bd4585408b86ce022a0a6c2511bd104ee08b869712ca1b7209ac4e504a9022e8ce808a815740bc3fb91d708ce00040b1893d09ee16ca045c08b02361bd40558b6515a627bc079c1171192354436e880322261ea40a640ab81161bd478b811b0d7602ac5858c251e36288c6318aa120b60224113875d0e320aac13b827b17662ce48d083b924fa129c97440ab8d8e022c37a811b03862bfc055813515e61b741ed88030f52340c29440ab8d763c6c08d86f503863c5c38381b90d8e15cc36e880310121ea43c880ab1652170498786550fee2c5409d84fd1c860ee48c392308157476c05583d501e5070e37a81b90d8e20943b0880d0ae61b720dcc11b13be220c4e4857301c506de37a836306ba2b4a093c251044e02246f4410795e21d72071c6c712ae416a045c08b07ea1604504408b91060d9c37a811b0d761b6c071897f1c9e06dc2e191d911920dac0838761101a1b7409581df112a1b640454107824e041c113905b065604444f7410793be2bfc5798089020d06de07186db02360b840d8c36b04c1067e97c85b083332c3c0bc89d482e32b5c2b48ada82c707cc4b340e382361b6c1b580e302c505ae1878b3a82c73ef4812826b1af5038e03580e3076905868a08e0e82b3276c0448afa829b12fc192895516c9050e2b090f512261e9209ac56f161503ce57f8b1d026a4754079413b8f722ca458e8b1515a629442e085012392461c570413594c229447d0412b8aea15b45fe412794c227248b78a72824b469c1d2838082371b6c00141198c7e196c7c0410780c2339207cc79b08ba001a06cc291052d03463359312819332ac03440b5a62a3aa42da4047807a430c88f4043800e036485480428007000c05a8d93008d02d600183150d7e49f41cd80c901a202d207ac4cf0de5034637482b322bd02d605a80c9800603d413c8315000a03e418a927d041a1afc06887230772032207ac003062a49f407a8107056a43a2083c0f500060e6c78c81071c4606dc733410780063c6407a83b9062a49f4144828d073643648ac83a3088103d6001831521b249f4083820d01ea01141998dd50a1614cc320838e81eb000c18a810701ea467c96083ab21b2042e80b805e81eb000c083839b076233d40fd839b1b2603d403486f2820f000c18a800501f33c641cd90d9077245640d880bf015a0ec437983090cba43fc14740f5995215ea063c76d018d03c61638f18819730cc642846b192d032618a913504d22612034c66f0cda0312001c069000643d406486731a560012064c06921ea032411d8003000a07e442b84f309c20952034c005000645d40648d7d00061afc37486450efe07e403440c9800602d600280a5a2ea07e442b8d2b09e613c42708255127a457c379866f061102463258cca80d3129c65c87f9057a46943718ccd22bd01763fd800480ab0e7497d4003800a000c02a8421000a15f4023904d0ab901560018831008f00143fb902f0afa0bc41cf87f11a7a16cc02380a4807f11ac07a401b8cd61fda009c46500b9000e00989450026000c87a803e8007024400d80690026015413c834b0e4a1b5406580b5000603c4064820a81e309e46138567185903262dd800506964d0413c8483216e1b5406483712546044c51b40c98daa0d7c06440cb97a62ed45e18bab06e22f2a048c01300aa0d2c9a082790906006c03490b7012202d4002800301e2480c0658c6681e309e46138c2f142e24ec0f440cb8b761b541af90b7240603264af8a2518a6046c695817908d619e47b440b580261b541af805506964d0413c84830e4a01a464b8a3f190a30cc0bc846b0c020fac75b4091a16e2f4c5da8bab2406) (q (ReplayFast.packedGroup 6 0x1b72110c001036e038c383821583fa07a60e181cd8ac2244c70541c38dea10dc5858b1d100613fc3d48d030a4906de0db80e3039a074c0bd81c3138e2a7c8eb813b0aca2aa20e1c6c70eb2200c0e141d38c4e038a0e6c0e30fa2059438341b781c606dc383916b02f61b1c25f8761101a070e81986dc836f038c000816589d63f7465b81f3075226420acc4eb02b2058c2d8415989d6219c3e8864907421a3c21d847111a1050e1468d75254e406447a411b937204ec53440e38bae046c07140f3862a0a3448681d31cc600840ca40e38286038c079815902ca096410f861d061a1bd44138c3882b30d2c079814301c605640b2c3590c39056612c821f0c3a0c3471886f51869050e07181c301e7096436d81590485038e07182590db6090c0ac81b681c7050c0e68259043e1bd436d80f30d7a090c119819b0dd20aec1318161024238c44138c9b01c61b548d44121861e345a079c259043e1bd41218165119207a409080f3061a408c413875d0ec21d4440685e30dba0f84631866b0b0a0852079c0f316c9048662f8b89110e04820f4c6f51c623efc18687d30faa2d943d7876107c207a20e6c259043e1bd41108243039a08cc3838b2f1652098497e41cd8dea059446481cc8443096410f86f50db61b0c7df875110121b74121815904b5050e0a1836502860a1412c821f050e0a3c18686c72046209c3b0880d105a088436e4287843e20b44f486c5050e27b48a18751101215b436e428586ca096410f8291050a0c3481188270eba28843a882168523096410f8285061a38c481186f50eba1d442f183e1043a287c08c8a22850b279c1f0923f0bc6278c3e991d70f5e3e744f44143939a0d744e686c704b2087c142870722861d4437a880913be1b740a1819b8d7a1dfc121414393a6050c70489d703362752142c9cd0d8e0a14147c259050f08cc121428593a6382437a89d52002277a0f6c6b103d909e623282770c7509b61f0852684d7162c85d42618ac21b5441682e90e1d096e2b088a7122634b212cc367004d091643e864b215a460c27289030de508e634884f709ca24f4379421d8bae087211bc3551c8906762e585fe826b1b3414d4053833a33ea016ce831e61009e0168027026a014c11b8301075209143388238848b00b409a839b046e014c1d2839f1062232a11fc00306d508e6793890280a700b401381350736014c11b83a5073e333c6b58186846f00b436d80030b5105c60e080fd257d014e016802700a604d41cf839d073605c40fc91750dda16c435687f10b2e075423d848109420c04011922a82e3191446e86e922aa1a8c4b64135805a1b6c06dc00317b9009e36d802d00a6000c01340b5873e23ec6f240939eea1bb2029c02d22ea07e436d800300a602d43798093073e4d0405540b58cc2024a055c36b11d1024e8ba81f910ae13dc09a40539ec6471c351839f20c608da016c1710116014c049802d04561bd405580db105a02d440184370ac205ac0bd89a518fa0c342b48e31000e111c64d416b845629bc0b5882681c7291c5e89157191502d611587cd2226450c05a40db84561b6c0018203100610dc6a88a6f18c630e49a58bd0815702ac0b88053012600b437a822b0db6000c1198203100610dc10a866b01b640bc071830f22ba38c43af87af05a1085611987f70de60e2c071830f22ba38c43ab875f0ede1ebc22a8b3505a1080e1159113126a457472285a4816b39140bd402d8126014c0b880ab0db6000c045802d0caa1bd44648aff13be2b8405a87070b7607344168161162a4d8c58e41cd8db6000c5858573117102d636d80030466036c585902f1c122c52016c09300a605c405586db0006022c3fb91c30dea2c545698aff13be2b847048b0b04660584383802d1639024e029817101561b6c001839b23ae0ee40d8823f0caa02d436d80030e0e1bd42dd8b15163a2944280861f13124722029c17101561b6c001808b0472073410186550dea014c4c68a3d1706085464a824507160e7c0498c91268224044828122848b4c2c5c186db00064c9c41c8c90842b08cc06d8c59205e131c63a40db873e1914335866d10624c9c48189050dc6036c1644203811605c436d80030dea1bcc4088b830db632446668838839b0e6c8eb83b9047e19540d886f518622e0c63a8c83192a34742e08b39192106c6146867e82e302ac0b2c6db02b321f40018de502c64ad2093c17915c1038e5dd8565176502ae05586db0006038c05ac22b039902ae36d80ab0006038c05a8229039902d637a8a6081571b6c00180e3011602ac34c86c70d86059405a817b104e251456740ab81c602ac11586db0006073205ad1c7096e0e947de40ab928a1b6c00181590e0e049c071808b03622244114875110121b742b080ab016a092c10190ff02e209ec7d740b58ac2000405a86f302c642ac0cf829c84071b6c00187a483631b6c0018a53036202ac4168561117229520d8c6db0006293452783110e0e16ec52b81b102c236fc52c41598db6000c07181270002197431f87f7092625141c781b1238e0e7c25b83a5075223440ac84e5100616cc2b086dc836329345278a5d14ae295418885b904c9049e36d82630736085407f88c505c246bc50391b7000608fc1728e950361038e04580e304c103fe1cd83b92342098c5038195003e003401091a70635) (ReplayFast.packedGroup 6 0x461441080c305de094c4a440b5816a49a45d040b5969a001457986cf06ae0c3c1b680070d7202d43ab8763019230549a0903f05da01ec9b58d60819309443658b13069e0e2c09b902f00f502d61ab922f17e24aac9bd8a8c80f701ec0028ae880f72d0c0648bff016a2a0c03d8b97065e2fe4365830d06620944113905b0b3e1d748b4834f0e7e054c13940c981922ff405a8a83065e2fe47e586550cba2fec2e08cf0819302d45418331065e0d445fc40b581922ffc2308303016a197412240b581922ffc03d8b9706620c841978bf911fe2fec2e082c3016a0cf2161c30d05860e2c2ac8b130caa167c1d0821f004d0b0e18f9042819301ec19c8bf711fe22fc1cf839d01920cec5fe83031f960b0c47d433b865e2fe40648bfb0b8201ec45f838b172e0cc432b85588587193c349897b173d032603d88bf073e0e2c19c8bf70c9e2e5c1868331065e2fe4589876522261dc41918455043e09dc98982c30602032203dc39b067601ec230435185f2094467b905a867b0dac821407b873623fc03d8e231bca423467a80eb11f501ee19c8bf70c8e0cc41978bf91506094482d875d0e7e01ec17992ac867722fc5ff407b873612dc349868d0762468407a866900f50ce62eb8006865f0cbc003433785f20cb2197c337150625145fe833917fe001457482271686416c3ae8719238209dc42e83530da243e417c85c3065e19c43358bfb065a2e5c93e8cff22fa174c89084528673251423043378c9e25145fe85c3065e14dc40d86f517fe1b446e08a5e866b08ac8e0874f0eb61e1c8c6869d0d010cbe4a2832e86630d545a1432f97fa3f2c37a8bfe865b089c38d40678016019a193c50d1d8e12347a387e109490c7e002836a863707040de80fd26610c66644825116f90c5e2dd90a10f761e1c2ed4315822e05e49ab89110e750bfe3268896817302e41669283095d0bb6254825285d316041f842e786fa0c7a16fc8a9041d07760ee88be82bf4c6c2cc41498d0e3f2a02cc0590292057c693405b801a016a134c269032a44d216dcccd264e441a109c25d050602c410942d9a1161bb211ec4cf1f95079680b81e5037908d611a823d125908d632785c9046a10aa11ec6b1047a1ed2169c6f505a50b5660b8c7b18c2478461b42d386c62c8a020c0410c250b461b08b00859323dc25942c7837e100c7e142b798c2045c52242b582e621fa159c36116610a960dc8016854719ac38642a1845608a452c429f9b6237c41518e7a853b0d4c68d429b82f2458a14bc47104110a4e651826c8523158c8fc428f89fa158c863421b81da0314272830880fb11cc10d407980fa01e41624265a5be32fc062426380fa342a0e1d1130ee2070a130c6db0006074e1b381d284b71ab423d4231940e0eca0e9c1d301ae089611687230d460892116d17503f2215c4ba870b05fd08968ba843110ad074e2eb8199004e035c36d81d3071e0aec2d441d381ae175c0cc80270db6074a0f4c0231bb5077e94a88f483a707e41b592b70572452a0e6c069170d070e8b2889b22c506e63fc92b6836f076c0ef911a8333090c01340d786ce035a0b5c47523750566335822c81af1b6c00180d681ff0dbc3c440d781c6035c35e90a301ae06dc30d80e30db60564416819901fe05aa0ccc6c50d8e096c535416b8dea06dc0718159033205aa0acc0d7036e186c07186db02b203fe89780fe82b3038c0db80d7105a175c79e80070dea05648e185bb091206644528a61162a4a444508ae1086e4bf413d8311100608c411287f50fc6140c28285010c421e5c3c441998c9213ac7e785610dba200c7da8e8082b3470c5268ac90ad20a4a06bc0d701c6080c06b839b236e038c08d826101c6035c1cd83b9236e07a408dc2631b21035e08d81b702b2066453780e30fba035c09d86f51aa106660ac811b036e29bc07187dd0dea27ba0acc11b01c619440db85bb02b21f748aa81d303721b1c37a8ae1051e2c520acc0e30fba1bd4569411b80020664130819901c600040db8159038629bc071811b244208bc18791430b4a403208dca6d14ca046c5348ac30ac211120e1ca6f1372122c4f1419981c600040db85bb0c3606640e684370386200c3f189750e16129c104846508e2187c4818834833306dc2dd80e30002074c14891c3053605640cc8a5515b22c0c582831102f2140414e41998b7606641888a4f052e2b6a0ccc26515b6295c587819909fe0a766ac8cda8537470c5268ac715920a5e2b282938dba200c3e688908523470c4e789cd13a62754147c31104c9074e4898b990ac2119c69781c2836f038c0db8651071e06dc0e980e3040744543f641d3836e074c10180e30ca2455437a87dd18c6291c5e884c7027631f42b08912840708540718627108e088470584370406200a0a1c651108e1ba435486a502850a1e10f83e483a7074c3834215873606c20e9c1d301c6211c10a42218e722e620dbc22101c606dc2eb828f050e20b479e800705221bd455e42918eb21bd44018c7d0ad210da147c1b70e0e0a1e35e872301c509e62db827884b708bc34a4221836e44bc07141b7836e038c110828704b60e6c8db8285039a271c09d8a9e84b70a1c0db80e304b61bd442389a4850f08840718707050b1c8c131c6a30fd908860db80010442098612d81cd0dea2a8409d89c884b71d6440188c9039a))))) (q (q (q (ReplayFast.packedGroup 6 0xdb452282b706be05e420986e882c313fc0b08c8882d716ec84387cb12a1058627e817f18f5056e1638c93193a03fc630815b0fca2e2c1888161045602841818b8b062205ac2748e6082d72e2c1ab923282c3324c0508c1707be09bc6f283530caa48cc143922482b70b1c3ad82371715041e07f8c61192632741b68107191206843c38161126213f460b8c7b02fe15f47c88f410b5a040c0b5815a834332743b987e5250219540018b2b01260ad43794107993a13fc0838c3702c21eec2c98179045a29120b0c5bb17160c444d087870f8e24c4014818d182d041e27f83e1062e05cc0bc8a4503f206f40dd8081021e12648ea826c81ff324c64e85bb17160c44050800316562fac61b80ff191220b463d80291a3a140432a8e5707aa0f7437683f7182d03fe1b683770a1a02845f58c370006324c5c5882d0b32123463d90170b02058460b813710ae0f7424e8f0a814f0be482d8227020d02860508a45171626840018b2b014e324c8da81a1193a03fc630904f07be305c91c818d18f503fe0d08c9d0006029c6498abb17162cac18681d118f606a464480ff07722f3a0e8c8951eda12e20d4c6cd0a0210320d0c003014e324c8da8abb17162cac18680a1034230dc0e881a9191220b413241a981422aec522800316562e2c0d08c370112095c5e7817921e1068612b8bcf0006029c64991b517162cac18680a1148a08840d48c8902f20afc19481a10ebe140439884fb18f50afe0888a448353000c59580a115762e2c732826483430ca43ab875f21fa1cc42c981ad0352119404081a08443000c0538c93236a2e2c595830d0142268463082b706521d7c3d781fd0442322416b910c84af000c0538c93236a2e2c5958257186e1c8c121835506d6330a12bc00316560284522811101422aec522800316562e2c18680a7192646d404483290eba1d7c38c873110be06b413b817307360e120e8c48918c20adc73083291ebe1d7c2f081258f5e38ca053c1d1014e322412b8c7b0a022e2c0018b2b061a2aec0508a450c8219343238c9d186e11ac04484a7009a2f3c09291a103ce05cc3db4125a35a46841cd81950762007c18e812484af1aec76f80a1148a2e2c0018b2b014e322455d8c37011243c40bc91d7179d029e0018b2b0142291455d8b8b014e0afc7c88e6504ad0afe05380031656028455d8b8b04cb31ec52288230ebe1ebc43c8c610a1a07f42cc8257986e05cc8a940a780062cac0508a4515762e2c64e83b9179e09ec12b82bf18f6099405388b506ae208c232875d0eae1e743b186231e9a227a132c3b9179e327455d827b04ca0afe5c5800316560c340508a451f2205cc1bc87730eb6208a12bc6bb04ad09966308b8b00062cac91c8c7a84af2aec0508a45186e02245c5800316560c344858b49088631ec1ab90f11fe605cc6b98c6082b7095c79840a1858e0894050815b18f60c846498b8b061a2aec1ab920b0eae1d8c600910a82b70c840508c93236a2aec16282f10eba1d4415f8c37157602846498321236a14ec16282cd18c20bc40ad89a11ec6099448942f1a0b62e2a0adc75d0ebe1d443d785e10d3609b40ad8522859b15dc7a042c587aa12e473040a1986e2e2c18681f9157609cc64e82f118c20d5c16687730f760b145e7837d021e0c943ab8763014220b463d40a197160d5c186910b071602840b9818b06f50df644a81bb109e31ec0b9837ba2e23222178cc3715760b3428f8273193a2aec3b987bb058a2f3c8eb83b9234242dc8c48c88859b2e2c3ad905a81ff2aec13d8b2b061a14342dd91b521c61dcc3f280ff19b50b1e0018b2a802709dc0098592858b0c3c13d8d1306e605cc1c580a0848f07e47338a81048d0ae659580a1a2be21a40fc81bb021e06f406f808125c20d4c17982b9157602841a18c93045e041c19542b9a2be07e40de82b9057a0744649822b198a1ba2132c1f90afa00142bb857f058a099410982c6858b15fc2bb857d037e00142b08b2518b638e43d88761245e2e12132c57f0aee15f40df80050ac209941158af516022cc426c82cd0b760b1438342cd9dee4d943e9810f09350b162bf85b900362caa132c57d000a15dc2bf822b1619084e0dc824283c3251c1308d18822707844e8811315cd07865bf811113fd055e4f8811716cd023e82e907f20b2023c70e409783fa194435386a30b321bb437881e105e209942fe8097101e16c407482c4827f14c494d4033826e10bc0ab821325060a0c1668021027e00ca0abcf1103664ca49978f8f1d32055c6c643459e1a360c0e0429f853e0d121bac00f20710cfe67c833f1e090dc65c881d317050dbe30685b086cb2a0412041678676059c1158a6286c7281c472433b82ce2ada19cc6f5016909160028361243d02d612280b48587001c139c64103a102d605a827314160b0c198c39b063e21a2161c0b5183a2d3436380070d7609cc5058edf0116087c0018af31742071c8b44273816a09cc0018af284e709cc16180b5183a20b41988761101a04ac21b4331816a0b0c60e833104b2087c088832a84e72fc405a8c1d0662096410f82c3022e0cac3af87af1a7201ec09d8561205e185436b838b180e1fb4139433186720d0c607432f84f60bbe6d19164858702d460e8359169909ce8ab8ba0848b2d34002835515e5054e18682510fe6416a064c5c30da2) (ReplayFast.packedGroup 6 0x19404683b90b5e16c400d80971f961fdc37680930de61ab41cf893d0b2e064c099897509e6007c0169013262601442c44097803616c403283b9012e02b44ba80a3069600b42aa40a380360ee404b80ad041202bc03285b109ee19d431484f30b5e0e3c708838c812f0234032893d117e000c04b836b0765025e2d8808d0d0e0b94502401b8b62006c8af86f10de60b940768134803716c4032808d127a13cc076914b00363f2c18f401b812e43d41ce8065073e07c42d8808d127a13cc002897516920ee437580a300360e3c42a86290515006e2d885af1bd616241c6801b1e61028e2d8808d00ca24f407081bd012e1654279800512ea2d240c486b90df6058435b800f05cd025e2d8808d00ca24f427985af21ea0e741cf81f1000a03b48a5818906ee04bc818800f076e394a032c08d0772030c05880c100ca16c426584df099e05ac1044065a682030405880c3011a0ee40fc82970412028c265847d09a613448e58cd50b5a0a543fb80930de6000c356815f202e0e9c1d4801f001a4d440638065012d031e04b8459018d025e30582ca811b0ee487a8883050e06d404680970b2e06e406084cb08fa134c8e581930b621bcc001801f001a03741d490951e560b02063c17f018d06e61dc8287036a02342cb90f5012e0a2494b86a30de21bb44b689010c660c042d880e1040106d614390f510ae061413c839d0fe2096c482914b036a1b3c18f41b5837243d442b8287030a09e41ce83b904b607c4482914b036a1fc400281f9049e0c7a145cd8b0901093e35c86fb054906e687a8857050e061413c839d0772096c0f88905036a1fc400283d903f2062435386ad0a1a144c94b82ed037204bc06782c1001e093a12dc25b1a45025e1dc809721450a261dc8287011a165c240802103264c6c05688670e160952046c6ad0a36023437842878b32166c04986a70a3242942699297090109e68af80f5120909be9ab8b3c84db4de4598426594c62ab41328a74839b073453a4265861a0d5c09b83250eae1d7c3b186ff22161f5c0b64257a61600a211dce0118ed04061fa89990b02011408040318d9e1b5c2c4402d805a00c20f5c1eb0e0d0886186829083fb4aec2f441eb86aa2e3a0abc15715a907562e08fac83a70e641d841d182ce3ef20e6c2291709072e3548386838f119426b87bc820b4ca48f98104838334645cd417f86b63ecc0bf8367258505fe7d9800282b706f497080e102b505ae37681b7026b1ab40ea412799fa0c6a068c05501a1038e09a83670e0e05fc5708127163a05ac56981c113be05e4071877319b6220c53040e381c62c2c4028573086d0706383817f15c2049c0b586bb0dd20d0c327808b14a22984962827b203647ac42b417f82d605fc1398706835343bc045417f8c36049c0b586bb1dbe29440718b0b024e2c7427f91d723922c543dd85650381049e1dc816b1106298409a8707024e022c57092c504f605fc4ef812702d6022c57f8a611f520224706417f82fe049c0b5808b01c607e454081f90b5e16c41a281ca82ff220c0b5413584e605aa093c34302d5038e071882d1a59038e0bf80e3163a2b4c4648327105a2d242c08b1515e60d9c36e880910021e443b187b3024e0e2c88581350616103c42a86d51651049e379930b0caa180c59440e382fe06a44ef882d162a140435e80e31646049c3dd81c1900a0d9c21b412795fe162c0be870714a242848e48126835305ac0fc882d162a14040bf8aff04e6220c3838367086e200c3dc90a1034305cc46b81bd01c216c20bfc8b102d7098459140d18b86190406890810bd105a646a8eb9161201247a84161825e07020a5ced31a9a052c7b7415182a20ed20adc4ab1a8e3c32080c12d02520404212410791be457207fc1d324ad029617c822906b60944796914481430be411481ea80a3008499a8d7f08fd00a60148bcf0736028402880030679006600c80c5032a0a241c2405181fe01440148bcf01424454052834317d6428c3ae8c9302861aa43ce9285193903fe0288029179e028461b80ff193a02943ab90fd0772475c6448c7b08d614048e440a5814a29140018b2b10462e2a07fc83f1085029602880a1014a0bec8af40a581fe01445c5800316560c340148bcf01422684083890f0162073464e86f10d5e1a8c35586c125fe1b5c93e90a3191231ec13b828b186e140423588b70b76324c0528fa31d36494a083d2610d5e1bc207fc051000600a45e780ff03060ae207fc0ff00a22e2c0018b2b061a00a45e780a11342243c05881cd193a1bc435786a30d824bfc36b927d2146322463d82770a0222dc8e485bb0f76324c3d5937b05a903fe0288029179e02844d08465108620a464e8c8908d630dc0b480f5121d0146014839b179d00a6050888301fe2cac083805119120284014864517160e3c63081c708d9041e522810700062cac15b80511912318405080290c8a2e2c649817906aa08ac9ad831504f2234a083c0a1046600a2028c0a100521914028838f18c101460288b2b01ff028411d802880a30c8405080290c8a26840288907201e0dac31640518a3e324c0148b8b03fa39841aa935c8053324c64e80ff18c2041c2328003165605840b5802902fe324c64e80ff18c2056c0018b2b020e11940b0816b00521b040508c8908d630dc32881a100a205a20d0cc891656)) (q (ReplayFast.packedGroup 6 0x8d2083c029170a2b5459e822b020e3d0a074c6d502860eb41d781830d9e05fc0d181f903e606cc4c880e9067e0dc437a8029170a2b544f885b902224d52074c3ad0daa060c1d781f31322220c07490c90611069e17f808a83230dbc379418b96fa0d5458f4189967a0d545714183a36e20c205fcb0500c7018c37a8c5280c7312c115806316ba0c341aa909b1c623132031cb5d17d21ae46258355061a08ac4138065189e1c8c60f405d817e0e640c181d3037606f41c190b50709012e0fc885700ba2f5402580d100c60c4c1c781890182060c0ad418980ba2f5442b917503f204c2025d17503f2001402584f309c223f447a88f90761017602e80630006034202ecf4103f215dc02e8c8101a205fc0bb838b03861d940e5417790ae07e41d880ed062645d438580f5071e151412a413187361bcc3068dc880c7319c08a8c671e821584031886906a605dc5ea8dc3026105de633806306423d042b081f902ee323c5c8886906a63cea0bbc18b0311018e0318c8110ae45d40bb8bd507320e5c2fe87f1187a02d48f087b10ec20d840d341778716018c640819101a201740bf81770f4e1d8c0e5c89f172106461c58063190207e45c8817f040106260c491fe80c73d042b081f900c615f4633800502fe03440c8838b03962f546e1892f1e96323a0e5cf410afa00140688b9103f2018c633817f0ac241b479d8c8e834f12fc5c8419190d23d042be831e82ef32048c58c668263006c647412f8602242200cd1b7003104662de818681e70f8476a91d281e32ce401440bd86d6073a03bd15d12c245ca03acb0113c20224531404586660dd40228883048101ce37a80d11192255c1954071816a1bd40148c1b04ce2bd432b85c1126e187a037c0bd00ea098445e86c700e601c403786dd0ac2244c095407380ea0d7445e4071900603c4097813100ee068c03886bd01e501c63b8872b023201cc038889302ee252c7478837034e227203bc803034601dc10f911300ea098445e8fa7112501de3dc807682ef1e64449407780ea098403a807300ee25cc39d894b225e0962098c07504c2262a097c1a31006444c8ce88a5118e220c82d886e8233098403a40f18dea01d6078807481e7069c37440f1a20a161c00281a71c2101d603a8993017b1aec05e86e880eb02f403a89ab102e1fa40bb838f12b902f60d181a680eb093c19081a7017a21dc374807100ea1afc37386bd0d7622ac4ae899302ee1d4c42f40bd817a212c0388075046619144ae81770eee0464475812f051a03c437486bf039632bc45581910262045c65a40f1927e212c039807700e2260439d87c10e663a3c45580f301e216dc2e2821f13260f847e34119903a04620bbc0bd109601cc03887311d1e046687488aa817b01bc0398077049202f40d188ab023226ac119929712ba1a940bb88eb103a1ddc3df873b003626020bbd2a70c8a0a340ef4119834622ac12481771326205c3f58779103a04620bbc883017b092443b80bd1356093c0388075044e05dc3a582aa82ef01cc3b78d1302330e6c47540bd90ee09cc4c9824900e201d4114811922960d4c0bb89b305f20cd415388ab0e9e017405e878712ba085c49f417780e601d40bb8f631156090c66088d319760dfc475411984e6264c43b822900e201d417982a70e9e1e1c8a283050436046431f891d071e49744ae421b84920b8c0fc806f140e086c2d842498492093e0d188aa849301cc03b801b205e26044b78501049223ac6ee881c84930c840d3886a8127068c0494237920a0ed211ac32301a108260f783b0840f06cc2d74201913e070c3b241f184ee49f20e7c25106aa3f7a0e4c28304ba008c10340bb86aa02ea004c2f90011050e66682e1075904ae13081430dea04aa0a1c1c904c21af40a181cf0dea1dfc0f841cf8286072479e81cf04b107c62b68c74828707240d1856102863d0408041cf8346090a0e4c1c904c2118a0e4d19d1c1504ae095919d060d06e60dc86cf0d460ba40e441b985d23ec40dc81c98e46068c0bf822d06d6078474641b99f62068c0bf836b199d06d61de85b0834747bc00141938e3a05ba0b5c29d1a85027600285c300aa028c229809d07fe44f20b4c5b9046e08ac4714125822e08ac19585df024a1d7a0b0c5c30139057e08f80b482871c5c0454139861a11e209ac35506a104ce1fa8234825f08cc0a140dd80362f5a068c0e316610336217843c819337345f640c7822e05e48d4892e814703241f691210c9e4b5c0b4409d8da2297c22940878cd61b547a280d0810b11ac0bc9117125e45940e4875d0eae1d7c3ce90fd0ede1cc485085911a8a06b434d85070a1209f413f8087010a187c2649136806b08bc2dd830f04f6457446992330eba1d5c01a87190f3a1dbc42f8de10c42189422a80cd0346123c16e84c5039e451a049cd8b082902361aa832c81070be41138275231901961ee822b1dfe08da028c083145d00b65f08b9314fe0cdc572401ba1ea0ee40468065003607e40f9890103f61e4c10480c5117e1bc4379866f05ca0bac00186ad0d46166409c931b003e0034010809d090200b42d680511e7a024c04bc3f3068d024e2b0824903c2241c14f826504c21bd42f540518b12128c208402d80ca006c0fc83b903e6082487a89010de607ec062866f0de21ab42cc931b0042120435192888037) (q (ReplayFast.packedGroup 6 0x1b5c1d580e8808705c40de400f801e215c36d800f008601e40fc9175003604c4072808d1a462422046c00f22ea010c36d8079003607e40988cb90132026c12786a30266009a03cc39f01b5010e0079175034603fc0cc802500860e742fe885680871b6c06d800e804b07e41cf8209033e281a007c26100f2006c00781a301fe023401280430fde098436d86f501c60dc451e8bc91cee2ad48a98c308087006c007807904c2068c07f808d0086009411987ef0472118c4a6818c804b068c21780150db615842c081e1004a44343d7880b086d0236021800f034613c432e886d215a05940cc404384ce006c007842f002a068c0218dcd02560984680808d04b2087c0cd82610db603fc0f086dd1006444c3d4832b221a2c1a046c1a3042d010e1338079001e09840468bed008502360d1826104ce003c79e80ff019204ac049407980f2003c00d81a323ae02348d080c506a6066407391590371039e0d1807923ae02340628353033246841cd81d91fba0d8a062c39b018902368eb839b011a031607487ec811b0d4c03c81a3050a066203cc39b0362006c0d1820304b21fb4357927d00f24362007c0f7001e1fb488a800f003603dc1cd81b10fda1abc86c927d0346096403cc2af04360232007c00f04c203dc03c8beb018a1fdc41740c5834603fc0d180f700f22fac13081a501271bd451e80e30276316203cc00f04c206943fb8043834604ac1698238801f099c0d28043001e096403c81a3143207a421383c701f101e626791be801f010c07b81a30ca2003c1d580ff199e1ba2007c0f70ca2010c03c800f099e03ac88a8908801f03dc133800f09aa3cbc40a8394801f1b6c00381a301fe0c7c00740438b6203dc04981a500860e7c9a291150de1024e17282108087133c0d282670cea20c407b82610c8a0e3c13381a5018a17f4073824f080608e42b0882f0ab6024c021423984b2087c12f41a581ee068c8468e071bca133c0d28e2309ee240a0d2c0f71bca068c703816282370e6c2608dc90436069207bc1a3049e03dc11c811b033108e600080f704ea058c11c83a90de509d607b824f03463f740cc40f7849e068c130800700361b6c37a8371147a320c55a80e3061a09d45e480f718ea1b5c41680c718b109d60d180e3061a475c07b8c74801f003c3a242679672006c13088110cd6099c33086d506be267437a8a3d19062f2464a8f531569099e1308945111a4d0436a86db0247068c059812f0245097e0d186db086e200c37a91130305096e9a086d50cc21f4412d425da6821b54276890884b71bbc1d0890284ab068c091424f834603fa0c1c18301c509361288ad484930c340bf84bf0eae1d8c59686f0848305fc884406fa242182c28e403580de00d2042c06f010908d6037917e832730ec54b827b175504ce37487f9204d004e3b790fd02f2004c6a24117844e4af205fc1171e6a0ca2004c2270011018e74e88a9053100ce0318015085e068c882903f0b0602fc58c8b0f013a2c6c2078033159502fe8828583207e018c0998c4b022a018c634817f220a158400a806116ea0c3409b80be8267441400a842f013a0d24099842f16ba2ddc5b4811500c2103c6c689411d3104ce00a842f069205fc2b086cf0c020b6c0998c3f18d6018408a82511cf225046ae4133861a04dc09981151b961c742434133989a09442078edc817f372c0c940638e0a175c0d18063026602fc0d182a1002a0f7c2f187d50e8208d452c82f902fe1c4211ac015220a15840d182a103bf05fc49c413380c61c1400a81a3163a314455883df1d221f543b0905b16f5018e38280150346018c58e8c51220a2dec2b0822b06aa24e2031c0150e0a175c367842f0346018c58283df159640fc3008667161e100c21a40638bae018c0bf8015045644142b08938802b005409981df191e1df405a4229a33a392a0efc01502664674003877d190a43fc0ef421b99ea37220efc9451b9a42dc01481a3163e38045be41338266467400384f110ae46740d181df04b2085e0dc8f3d0259077e6e68261043e077c8ce81a3177e2c645188c69061e066c62585650d3d066e8ce81a30335077e8ce81a323ae09845ba8b19146231a47d3875f0f5e34e487f8c4a8267068c58e80b5035204cc1cd826116f6320c1a1808b043e40bc7d38761101a04ac6bb41a78736068c44182168267068c58e81a912fa098464181a7026506a61ac8b7a834f069c0c68c6c834f2f040d18b1d043e45743b0880d0ada35da099c6bb0352069c04586b30d5634a490a86ec802b1bd400a40e5815e02c4477408d9e56065200ac01503be039460481331786475c5be830d011904ce07281df18120c3c4c1818d011b023462981a30316086a046c1a30316260c0998581190a111c9848028802b077c07288a3011a005210dcff318dd023637a808c842f09cc8af81f9055e169c1b2408d95660be433b8b7d039600a40438c8d011a2ce45e1401583461bd4559818b190a0be419a82770eb21cf4956824d16fa0c645378c8d0cd600544c341df81ca068c37a8b1e81cb1df40038705207e02746018007168a068c575813511062a12007c06b01ca409405791250076003c7de825f227a3f7a0d9c6d5199a06ca0e9c7070456325a0d9c6cf0dae06ca0e5cc8f16fa04d455941c394fa04d459e41b383460dac07441838242) (ReplayFast.packedGroup 6 0x2240534079803e1fb2039c883000d01c61618c1b06622e8c0028af5023e091405a800711060cdc547405187164b2a018c6430cda01f2010c2fd0c964a6448a401f801e01c4018802100a2006c36a86d70d9e1b040d18029216e2c040118073003e068c5808b2515aa4d3416787d506221d04571804f1b920d4c179824d02ce09c200fc6cf03461b540148b2515aa1b0400f8ae306220b3a039c273004101c601086a30e4500c6007802100621a8c0be403180621b3c36a802900a21b5c0388007081e01cc0df840321be41c43d6908b03921d4483d8fe91cb617dc03c407380621b3c36a802900e2001c01080510dae190c05c858900e501c600d842f002a00c436786d7216e1b54014802100a21b04351817f022a1b7c2b387a70e46015c5c28ca516b1015e3d98763061a216409b834f0bf2151a018c6cf0dae006c85b86d5005208ec5b9402180a2006c03880310d9e003c36a802900ae008436b90b70d821abc04a811518fe31dc04792a3222a30b204ac00f02fe1b7c6e287ad0f4e1e743e4817b17222cf40f891c4811f2dcc63f8c77081a2ab2039c56323e901c60398071011713ac32487d10d16058c7ee4071801e015c00380310d9e1b54014802100361b5c85b80510d8206fc0388079970a088463b407380621b3c00786d50052015c010801b0dae42dc36086a3085e364400a807300f2325c5c28c7701960c3491688b70f7647240eb407980e61b3c007801b0d46015c6c884f100621b5c85b8051034601e40e6817b16b20a4c42b815680f31b54367800f1c0200a2039c6a30efd00c6367800f0daa00a402b80210dae006c85b805103461b0435186af15aa2c5c5928b1f0e0e0a3c57a807301a213c46c887df1602215c0188079215a0c0c32a80ee80f3068c580846b14c601d4576807901e500c6383846b164a2c5c56a80210c9600c2039c6cf001e068c3838057164a1b54014801b163e2b5432b8073222a029453140738fbe06ac58040719ac60c340bd828f16e500c65318aed15c61d0c3d687a7031e1e147d0803080af467436786d50052015c65085c10d9e467400d86d70346034436a8029216e2e443e487571106416c56040578d9e068c038805700e6022c88a8a6281171b3c36b801b216e1b54014808b222a29d2045c5c10d820c343fa87150fb21e7443184651a5244545568205151d01ce3679115157d015e36786d700ae31fc028817b034648e438340578d9e006c36b90b70daa00a40d186c100ae2b5458f803f1601015e2e08073061a015a039c01b16fa01cc5ac407180361b3c36b90b70daa00a48ce81a30d821abc0388ad5163e09b438385c106862c04235934f15da01e60b990d915c501c600d86cf0dae42dc36a80290d8201c40bd8b7d00e60d0c5ac40738cae17041a6846b0fca1fa43e387bf061e472459e40718d9e01be36a8069826a00a2028c00f0daa1b3c0d18029161a2d9c0d980bc803f1aac357801e809f00648d640218b72170464b401f9aea1bac5bc40198fda07e4022800f0036008c1cd91d703f633d40d186ad0d5e49f486c9159032a007c0068021013e12140348d190382014400c888301ea102c0278b0116b230b491c8c2680a3003c0d183fb234e01d40288567247209945ac808913e101a600d8195003e45641c78dff07261bcc3279200808b047445f4023804619ac6aa80b2806328fc4f08a2f12f227c2011c17f04e6008c0188045073633340078029034620cc0834045875a01e4111404184860742018c23f00471b3c3f6802303ba20c40fd806880470474883400f801e220c00783430046003c35d801b0346022c01880410c82171420083cf0416083c06c8b3e80830104416812b001e4674018808b043e01c2020c00f233a00c4045821f0046010469180730b5901060188001001e4674045821f00461aec00d81a300de240402287db05be0d940204045808a003c8ce80310002022c10f891300e71584038c17f04bd011600785c30062022c01186bb00360112020c1a311920102037c00f233a00c4045821f00461aec00d81a30dde40bc03785c3008901be5b6844922be0102022c1a30c160b7c037929e80631fb4011c0230061010609586f501c60484020809503520d6405f8b648083038c09586db00e645a493840238046003c04d808b233a1b5400d8273034e2a042538cb91e1a215a018c00f0136022c0d19121001e026c045919d0daa1b5c35786ad0036068c02090d30062011459f84a7032e050409586ad0116040410f919d0d561b6c0bf8073021e4b6c20885e713ca0312022c00f0136036c0454041801e026c36b817f019100c60d1918124f9008e007809b01161b5436b86c10d5e006c36d81a303f207ec02080e50c82179c095817f0dba200c01184850062040409691a3085e05fc22f85ab08ba10b4379839b074e0ea4125876d011d00c60bf821f233a1b5436b86ad034646ac14180310822043c02280cd00e100c636b81a3025a00c40fb81131d45008e889808b043e4674011802104d20262072c6d703e60504007809b011607e40fd86ab0346182c3f380c481b742041068341073a1bca064c08b043e467436d81a3025607fc03940c58db60dac0bf81fd1dfa35ec09481451d19026e1a1800e81331bd436d8182812b038c1ac89ee812707d4873809519650236070804280f3)))) (q (q (ReplayFast.packedGroup 6 0x31dc00c8bcb03ae0c3c01d8a3f02fe4634024875700521dbc02888b28077026401d40498d921704592830f156e263c19d918d065a075408b875d0eae0bd417b865902ea05e438c879d210e08d415586250a061e54044846e8033026455b81a30736005c4598c33003200745c280291b9228fc4bf82e101120cec121814c8043186c4ca86d708ce246c05780ad0036475c5e580490126007401091390121012651f801b002a05e40d18b25061e006c00a8945205e2e14014838b0d9617048b187730f8e20b427f8c5a808b07e442b86f11a46023449e403b811600764ca81f900c2194c0e2803b003a2f2a01dc39b1322372200ec0610ca6071400d81f9192e2adc4ca836d04f606dc05888e906a6068c592801d02e606f40dd92e11d0a043c7f5919907160bba00ec1a3164a059c46940178116068c5928c99170a2adc59c80688023085455b801107c63262008cb8503462c940378b850736068c59286ef0cd601a2006c00f18cd002e36786f100160efc38f400b8016003488285830b0e3f2c36781a3025a133c2d5801101fa056c0304011834604b4378801b23fa010a006c6cf220a1bc42d5857f264a004402f400b80161b3c3788fcb001a230408d401185024412006c4cf01da24f2005d1050016161c01d85830346002c00685ab00fa4adc00681a30b0604b42bf86cf0de24c942d5805e801b15fc2c3800d06924d0477493070016161c2bf800d06924d040d181e904a50036005807d003615fc36785830136161c00388830f36100c024805b0ca20b22005c00d06024414006800b016e0042005c587000e15fc2c18017001600740338253006610143cd814909f1005e367812e80233f2c36786f100c2161c00889171a8e16c2008cfcb0d9e1bc406083a906dd003600d86cf04c60114160878d0e1e23042c1800d04321fb4031400d84c61b3c4849105001a0114403400d8036161c8928011008a1f3c131878d001a160c28e80af0d9e372400b40458066349488280a5008a16c2052c58701c208f427c40a3800e0b643cd408f8a1e1734047409f80360052038c0710415018e0388062813b01c4109409b80e20b7a00bc071002d0266038877e812b01c426d408f80e21862041c071267501f603887f880f701c494b406180e21ba2029c0fb027a1444208403380e2428a00ac07d000a005402991050afe04142c181f9024e001c0198b5d011e30fa019c03300fa001c1ed8099002a05fc08a91050ac238e43d8857f01061c8403d809500c205bc04d813711062dd204dc015220a15fc4418c6880f701f4003807b090d026603e8005002a014c882857f020a160c0fc8127000e2b2c587808f80c204dc6934083822a089c22d4033802a44142b0807d000a15fc2c1803316a22bdc60f8c29061a04540bf81371b961c74041816e806700cc9138014810701f4030800680fb1df400a407b94da04dc5524033806600560078015010632140d1822b163d005600a807b011e323a03dc07b185e020c64283dd00a6260c33b84d90f1607e404c839b010201f40c88dc8811f01c43bf81a3163e023c5e18083190a2acc117807b185e00541ee923f0346062a04cc07b185e020c64283dd085e260c0298c8f09b21e2c0408118811f01c402981a3163e020c6428ab3045e01ec617801507ba05fc26d8c8f09b23c0c3c5810f01024b52041c0711e3600542178083233a01ec4c180530232023c9a280e1036d023e42b8052810701ec027c23f009d01f60f78dd080f701ec1a180711786068c0bf90a315662c7c1878c8508f248840148159191901ee038805302120d0c642406589b2001a029c01500fa014c03d8c8516fa068c58f8065156605fc186813924164884014875d0eae323436a87510ede19ac74886ef07ba0e2c1cd8c2f17863a240ce406580fa014c03d8c8501062df40d18b1f17d60192041c07d00a601ec6428a3703462c7c629818b024a0f7c00a407b80a6068c03e8b1f16fa0c3451b807b0cee220c559818b0396029c0148089185e25a40038061010501f637a807b80a601ec03e8c8f01ae320a03ec00f00f601f40298c8500a62df40b4802904b60054032c065185d01ee029800f00f501f60d18053001e2c7a029c1a3220a15843be80070b0615fc03e89d715962c14587805310f204dc0bf87b10e42121a03ec08f220a15fc2c1877d000e158403e8b69144e30fc636830d02fe467465683df18d101f603e808f220a1df4003856124722dec8ce8b75012b08ac0ef407da20a160c3be80070ac2068c50d8b5d00a605fc09b882300fa1d7a047c677006501f637f848680f74674647407180e205fc6674073801e3462038c6b90d7e0daa01fc00f02cd001e03880071c2100b62f98143039d001e016864f000d00b6016807102fe00fc003918f0c8202d45a58a8b026a0c3482d8c130eae1d8c81f800500e201ec05181370d9a4da40b0403f805a00143838641000d00b60af807306da186c0028071048a001c441864d005a01f4562801b011e005401f8aee80fb01c40038245066e299c03e8a89011f44142bf8583013901f601f801b002901ce0af800500e2001c441864d00e649a45998ad714ee2e4c03e89f280e701c402286cf0cee186c882857f0b064bac04e80ce80e3001c8ce8339023e02d40028af500e228340398a8f000e0d0c5a78be500fb) (ReplayFast.packedGroup 6 0x7cc0fd870502fe010c08780110036008c064889500da05040aa85ab0a56051c03280690066267c0204069814a04440484047876a018406f82bd02a1008e44a92d503f233f40dd901719e5006e03480118e0a043c0118f130b02006c02180071bfe1ab4088801080470c4c79e810f1332018401186528087043c44a80051e2616041038047008501a6382831e800f027c0198007007100de038937e800f001c0378179014a00ac06880c500f6220c383800f0b7601a441680af26c6140432b8317005200dc10e4069814a01a406584ff062d01662c5848280af162c88d4043821e016201ec17f1c7d009600b80248063030c018403582fe0cda00dc0170ffd005636a82a2800f00cc441800f014a085400e802b01a2031400d801508d62ce401486571c8e21ec03483d507ba0ac4003402b81160264005919d001e0f8c00e802b003600540d180a5014e00d4416809d0a0202ac366840c806b00ac005801f006a1fb402f4035801600ac05681a3014a00d4048801f0036005406a80c6806b002c0158099014e068c052809307c600748ce800f003607e4030817f038a00f465c805f01b2020401a9222807b002c8ce8095001d00ae00d84890056007c831803d0c7e19740f6908f06d202641cd8082807b00ac00f86ed0016006c00a801d0056068c32a846b233a003c94087e50f0e122449391430456032a015c01b002a002c8ce800f00561954330865d0052007423592810fca1e1c46d82288057002c015864b007a418c377893d015208fc674403d8056192c31f919d0452002c36a80290d821abc00d8015003a003c2dd882d0346236c3e587491e9e05fc13b927d019a010c42c8501210e015a015c00b233a003c015801d21fe1dac4a280070d5600a434581c70c6900ae04c801b002a11ac005919d001e00ac36a80291f0201da015c01b002a002c377802b007a265c1d49372807b00a423580c080571bbc244861b003600ac8318015105a002c8ce881f001e001c1ee846b0912068c121803f1f8241ac77487d3011e3f143cf8407241a00f421c8d4e818346740078077800e3d5c3de4043815e02c4021822f00ed0046060870e801f003c0084041801e010206dc00f03850366007819280eb003c03a404b801e012a06bc00f0311035600782d081a7003c15940cf801e09ba014c00f005103360078dd28197003c3ef40c9801e0572062c00f11590306007884c817f003c43940bd801e26d205cc00f135d02de0078c48816b003c64040b1801e2ef2057c00f162d02b60078c268157003c5ac40a7801e2a5a052c00f160102760078c2c8137003c61e4093801e24ea048c00f142d02360078a4a80fb003c4e5406f801e2b8a034c00f1619019e0078b6680c7003c560405f801e2eaa02ec00f14f9016e0078bd480af003c59e4051801e23b2024c00f1721011600789fa8087003c556403b801e298a01cc00f13c100be0078a2e805b003c4f84027801e2892010c00f12b1007600781a30e0e0084524801b002a00b40bf811106561d5c00e882d18fe14040138bd302f2445c8a881e70b5e0e2c5c7856126161b3402b8028804f003c0138883157e008452481a30e0e46841a18b8f02e6454c61d401d801e068c3838021149205fc016811106561d7c3d78c65003a21e45e991d718fd00b600781a30e0e00b41138abe805b220c013c00f0022068c0f581d3001e068c383802717a62e3c0b480f0804f003c00d8015004229240d1870722ba05e43ae91510ea20e2c7a18256803b003c00d801503461c1c0108a49003a3192010c00f034607ac0138343002e006c010802d003e00bc0ed81b703020372017c00f0036009c8ce8ca1002e2afc0d18707004202b40c38081014e2e3a016c027233a05dc0078021105a31fc0fc8bd303461c1c1c58201171d009e00780270042068c00b801b135a07e4030808b038a06dc05880aa804f005c030822d0ca5008600789ad03f20e6c6e4805d032100661ed8006802f220c0fc80190efa005c8d292d50072435c12a401780321df40fc82551e82006417d81f900c20af40de802125aa0aec3be80330afa16040f2802725aa36a40fc88690086034c0bf813f0296005c0b5402780321df411f4021a2ea06143f888568033002c002801906d6452c15e8060803338dc002803322ea07e46d482470b7a0064416813d0e0a0c7c06a4019801600cc002817f03f202740138403037a38dc0df8103005d005e10f8027002208ac3ef40118022005c1128a3e802f005c5e5801b002a006463b882d0041006600b8bcb0036005400c802182fe00ea00cc0111e7a001c00d80150a02005c5e5817903462c94187817f022215ac497832507161d5c378930b0d8200a402b8b84802300b40084017805a2adc00c8c9903462c9400b8c33170a029c04480208077068c5928c5b003b007c0634011807628fc00d81a302fe00740088b85008a31dc082813706d60cec1218ed2808b1b5c022403b9866068c00c8c99164a00b455b8089014e2e12016c1a3164a2e144ca836b005a00a436a86f1073e4d040598236804328fc008801c803300645c28099156e068c592833b048600848008c7680430c340bf918d0eae1d8c31f865d0a761b344a28029029e094412081531f4a0e2c84786ab0c6a0f247cf85410bea1f2200cc099156e068c5928c970042)) (q (ReplayFast.packedGroup 5 0x540318017011a02240bc804d003600140d6801d0cd61ca40098022802f00ac003804a802b00ac003809b013e068c06880b90012001400b804301a6023401b80850039001e0d18045003a005400380250c9e0e3c00c8041003e005c002809f001200a4013802102fe0212014c09f001200a40bf80c68053005c017923900590066021864f071e005c002809f001240bc1c58cb102fe4594497875f02f21ebc048802700324b4a012c009034600540038045003a00f4007401582fe013c02280090346007404f8005002a09ec01a80a5004a00e403a88750e5e1c643ce82a90cf6429a012c01d001209ec04f836d03f2009417c80290fd61d54154808100a900a604f801d034600d4052846b001209ec1b692d9214e00a432a86d5268247c41e0805920120e948014035801209ec002809f06da068c015916505de1d741c5879d25b200a48f88655214e00d200ac005013e00240d1803b014e02fc00a916508d61d743ab80850f3a43f403e861f03f21a6c0d08592809f0114015865300c100de002809f06da068c36a866b268223142e5838b05de09dc01b863c808b09cc1a580228013013c029802b0346016c02f806f0012036c014400980ba068c03782270056016c17c80d700a2027c00280b306561d7438c8009055a0114040802500ab06f46d4805680a7014c02880430daa4d0409140539672010a024c033007d006e00d809f0fee00ac05a80490a021b3402a802919de014a02ac0050056068c8f8808707160074069832e803712241878005013e068c1b6800f004608bc36a91f126820ca41c5875d0eae1e743b7917306e6007413b80371175005632a8015003a195c00d40158912027c32a836d0af2190413580150052195c029c273003900c62eb80d100760db4029803101420072018c82d1e7a190c086803104a6005401140538bae031400f8023008f097402a80b3036a375a01ac0a70136029401a805e8087220c0114041803e068c003809f002e024405680d500f2031c02f4023801e008c01481a302fe00149a980068047068c0bf836b0081006e4088028800f005c003401182fe04b42c486f91d150016002877d003600440d18072800b0044002801b001601ca00dc1f9021e4b5401591a50036042c0dd401ba5aa3d042be857f000a07e41b58046802300ac00d80230b62004427684df0066010c49e82308023008c2d88011268a010e01185b1021e004400d889502823a9467940238e0a010c08780110036008c064889503e601b421480530b5601ac03480650f9e051a035c10f00da10a42d5807f021e01b420886ad085216ac0fd8011112a02cc03580a280db) (q (ReplayFast.packedGroup 3 0x4459c805a802302d406880d31b89002601186d9017a011a000c0070066004c004902f0fee0e7c4ba80010d420d0c01140098022004c04f800902fe007c05880b7018e00ba008c225000d002600380090022139c2d84013800e21ac59c864d00450046004853b03c5002629d800903f2007c0d180730a7a0042004c1e7000e00240bf81a303f201cc00986df0f621c84399876102da04dc01681af0656020402484e7012d004e00f824900cd002629d80070ac21fbc37c40078056001c009902f0716026c04f81a301a2002400280150096018c046829b1c3e21d2009c02b000e026c04f80090346034418780b50a02) (ReplayFast.packedGroup 2 0xb000e0d0c0098005008a00740d18007006600fc00791430faa1d8400086d50782090c7d780cd0176033a000c023000222c400340018346000c33b80090002001c006801300dd00361a18031001d00260198006800700ac0038343000e000c00680230012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33724 : (runProg 6 (evenMask 217) (s33724,get4 s33724 0) p33724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h52 h64 h76 h84 h91 h94 h96 h110 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33724 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z7634,(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4993,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5681,Z1758,Z1758⟩,⟨(R Z2635 u52 52),Z6972,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z247,Z4267,(R Z7820 u111 111),Z247⟩,⟨Z1046,Z5248,Z1046,Z1046⟩,⟨Z1920,Z5814,Z1920,Z1920⟩,⟨(R (R Z2901 u52 52) u54 54),Z7122,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u65 Z422 65),Z4482,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),Z5371,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z6742,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,Z7261,Z3339,Z3339⟩⟩,⟨⟨Z626,Z4643,Z626,Z626⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5495 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u112 Z2279 112),(R (R Z6854 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3611,Z7445,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4059,Z7691,(R u65 Z32 65)⟩,⟨(R u20 Z868 20),Z5017,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1799,Z5711,Z1799,Z1799⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7020 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4301,Z296,Z296⟩,⟨Z1082,Z5274,Z1082,Z1082⟩,⟨Z1954,Z5869,Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7165 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z483,Z4514,Z483,Z483⟩,⟨Z1288,Z5404,Z1288,Z1288⟩,⟨Z2151,Z6759,Z2151,Z2151⟩,⟨Z3439,(R (R (R Z7290 u52 52) u111 111) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨(R u127 Z1594 127),Z5529,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2412,Z6888,Z2412,Z2412⟩,⟨Z3679,Z7495,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4108,Z7737,(R u65 Z67 65)⟩,⟨(R Z911 u84 84),Z5047,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1833,Z5755,Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z7049,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4354 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),Z5310,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z6354,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7191,Z3018,Z3018⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4548,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1349,(R Z5444 u91 91),Z1349,Z1349⟩,⟨Z2204,Z6783,Z2204,Z2204⟩,⟨Z3515,Z7320,Z3515,Z3515⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4927,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1689 65),Z5563,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6911,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3741,Z7540,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4216,(R (R (R Z7766 u52 52) u111 111) u116 116),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z972 20),Z5205,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1869 u116 116),Z5781,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u127 Z2856 127),Z7073,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4403,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z5337,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 Z2061 112),Z6716,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7223,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z562 12),Z4592,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5468 u91 91),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2242,Z6820,Z2242,Z2242⟩,⟨Z3570,Z7364,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),Z4950,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6937,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3801,Z7599,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,Z7646,(R u65 Z19 65)⟩,⟨(R u1 Z830 1),Z4998,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1762,Z5685,Z1762,Z1762⟩,⟨Z2655,Z6977,Z2655,Z2655⟩⟩,⟨⟨Z267,Z4276,(R (R (R Z7830 u52 52) u111 111) u116 116),Z267⟩,⟨Z1051,Z5253,Z1051,Z1051⟩,⟨Z1924,Z5830,Z1924,Z1924⟩,⟨Z2920,Z7132,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z430 65),Z4492,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),Z5378,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2102 57),(R (R Z6746 u52 52) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3380,Z7267,Z3380,Z3380⟩⟩,⟨⟨Z632,Z4680,Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z5500 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2292 u76 76),Z6863,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3644,Z7455,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,(R (R Z7703 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u20 Z877 20),Z5023,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1815,Z5717,Z1815,Z1815⟩,⟨Z2748,(R (R Z7032 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z318 71),Z4306,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5281,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u121 Z2953 121),Z7174,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4530,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5409,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6763,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3451,Z7297,Z3451,Z3451⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4714,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1640 96),Z5539,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6894,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,⟨Z3708,Z7503,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R (R Z7746 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z915,Z5052,Z915,Z915⟩,⟨(R Z1844 u52 52),Z5759,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2812 126),Z7056,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4360 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),(R Z5318 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z6442 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z7198,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4566,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1362,(R Z5449 u91 91),Z1362,Z1362⟩,⟨Z2217,(R (R Z6791 u52 52) u116 116),Z2217,Z2217⟩,⟨Z3524,(R (R Z7330 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),Z4934,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5574,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R (R Z7562 u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4235,Z7783,(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z978 20),(R Z5212 u91 91),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1876,Z5790,Z1876,Z1876⟩,⟨(R u127 Z2860 127),(R (R Z7080 u52 52) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4414,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z5354,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2068,Z6725,Z2068,Z2068⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7232,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z566 12),Z4611,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u96 Z1433 96),(R Z5473 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2250,Z6829,Z2250,Z2250⟩,⟨Z3577,Z7383,Z3577,Z3577⟩⟩,⟨⟨(R u12 Z759 12),(R Z4957 u91 91),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1741,Z5664,Z1741,Z1741⟩,⟨(R Z2607 u116 116),Z6946,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3808,(R (R Z7610 u52 52) u116 116),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R (R Z7665 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z5006,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1777,Z5696,Z1777,Z1777⟩,⟨(R Z2661 u116 116),Z6986,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z271,Z4284,(R (R Z7838 u52 52) u116 116),Z271⟩,⟨Z1070,Z5258,Z1070,Z1070⟩,⟨Z1937,Z5854,Z1937,Z1937⟩,⟨(R (R Z2929 u116 116) u128 128),Z7141,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),Z4499,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u57 Z1248 57),Z5384,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6751,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,(R (R Z7276 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z644,Z4686,Z644,Z644⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5506 u91 91),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6870,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3656,Z7474,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,Z7714,(R u1 Z41 1)⟩,⟨Z883,Z5030,Z883,Z883⟩,⟨Z1819,Z5740,Z1819,Z1819⟩,⟨Z2758,Z7041,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z322 71),(R Z4322 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z5289,Z1105,Z1105⟩,⟨(R Z1972 u110 110),Z6106,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2961 121),Z7178,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z491,Z4536,Z491,Z491⟩,⟨Z1322,Z5415,Z1322,Z1322⟩,⟨Z2177,Z6767,Z2177,Z2177⟩,⟨Z3456,Z7303,Z3456,Z3456⟩⟩,⟨⟨Z679,Z4722,Z679,Z679⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5547,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R Z6899 u52 52) u116 116),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128)⟩,⟨Z3715,Z7512,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4196 u91 91),Z7750,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z926 20),Z5196,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1849,Z5765,Z1849,Z1849⟩,⟨(R u126 Z2818 126),Z7062,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4376,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5323 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6614,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z7204,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z554 12),Z4575,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1366,(R Z5456 u91 91),Z1366,Z1366⟩,⟨Z2225,Z6802,Z2225,Z2225⟩,⟨Z3531,Z7337,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),Z4940,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5581,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),Z6925,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3780,(R (R Z7576 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4244,(R (R Z7801 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u20 Z992 20) u52 52),(R Z5218 u91 91),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1899,Z5802,Z1899,Z1899⟩,⟨(R u127 Z2868 127),(R (R Z7093 u52 52) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z387,Z4470,Z387,Z387⟩,⟨(R u71 Z1175 71),Z5359,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 Z2073 112),Z6732,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7249,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z572 12),Z4616,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1464,(R Z5478 u91 91),Z1464,Z1464⟩,⟨(R u12 Z2257 12),Z6840,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3591,Z7405,Z3591,Z3591⟩⟩,⟨⟨(R u112 Z788 112),(R Z4964 u91 91),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1749,Z5669,Z1749,Z1749⟩,⟨(R Z2612 u116 116),Z6950,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3830,Z7618,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3927,(R Z7675 u111 111),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z5012,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,Z5702,Z1793,Z1793⟩,⟨Z2665,Z6995,Z2665,Z2665⟩⟩,⟨⟨Z290,Z4296,Z290,Z290⟩,⟨Z1075,Z5268,Z1075,Z1075⟩,⟨(R (R Z1949 u46 46) u54 54),Z5860,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R (R Z7156 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z465,Z4504,Z465,Z465⟩,⟨(R u121 Z1271 121),Z5391,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R (R Z7281 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z650,Z4699,Z650,Z650⟩,⟨(R u96 Z1582 96),Z5524,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R Z6879 u52 52) u116 116),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3671,(R (R (R Z7486 u52 52) u111 111) u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4100,(R (R Z7721 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨Z1825,Z5747,Z1825,Z1825⟩,⟨(R Z2769 u125 125),Z7045,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4336 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5303,Z1114,Z1114⟩,⟨Z1977,Z6234,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7183,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,Z4544,Z519,Z519⟩,⟨(R Z1339 u94 94),(R Z5427 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2188 u110 110),Z6773,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3471,Z7309,Z3471,Z3471⟩⟩,⟨⟨(R Z699 u94 94),(R Z4922 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),Z5555,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6905,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,(R (R Z7520 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4208,(R (R Z7757 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z5200,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1859,Z5776,Z1859,Z1859⟩,⟨Z2837,Z7069,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z344 7),Z4388,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5330,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R (R Z6694 u52 52) u116 116),Z2042,Z2042⟩,⟨(R u121 Z3058 121),(R (R Z7213 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z558 12),Z4581,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1398,(R Z5462 u91 91),Z1398,Z1398⟩,⟨(R Z2238 u111 111),Z6812,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3564,Z7356,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),Z4946,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,Z5654,Z1718,Z1718⟩,⟨Z2570,(R (R Z6930 u52 52) u116 116),Z2570,Z2570⟩,⟨Z3786,(R (R Z7586 u52 52) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R (R (R Z7815 u52 52) u111 111) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,Z5225,Z1025,Z1025⟩,⟨Z1905,Z5808,Z1905,Z1905⟩,⟨(R u64 Z2886 64),(R (R Z7105 u52 52) u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z410,Z4475,Z410,Z410⟩,⟨(R u20 Z1195 20),Z5367,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2079,Z6737,Z2079,Z2079⟩,⟨Z3319,Z7253,Z3319,Z3319⟩⟩,⟨⟨Z609,Z4636,Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5484 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2270,Z6844,Z2270,Z2270⟩,⟨Z3596,(R (R Z7421 u52 52) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u112 (R u96 Z800 96) 112),Z4976,(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1754,Z5675,Z1754,Z1754⟩,⟨Z2629,(R (R Z6957 u52 52) u116 116),Z2629,Z2629⟩,⟨Z3839,Z7623,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z7637,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4994,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,Z5682,Z1759,Z1759⟩,⟨(R Z2638 u52 52),Z6974,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z261,Z4268,(R (R Z7821 u52 52) u116 116),Z261⟩,⟨Z1047,Z5249,Z1047,Z1047⟩,⟨Z1921,Z5825,Z1921,Z1921⟩,⟨Z2907,(R Z7125 u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z424 65),Z4484,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),Z5373,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u57 Z2097 57),Z6743,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3372,(R Z7262 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z628,Z4644,Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5496 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u112 Z2280 112),Z6857,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3612,Z7447,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4060,Z7693,(R u65 Z33 65)⟩,⟨Z869,Z5018,Z869,Z869⟩,⟨Z1802,Z5713,Z1802,Z1802⟩,⟨(R (R Z2743 u54 54) u61 61),Z7022,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z297,Z4302,Z297,Z297⟩,⟨Z1088,Z5275,Z1088,Z1088⟩,⟨Z1956,Z5958,Z1956,Z1956⟩,⟨(R u121 Z2949 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,Z4518,Z484,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),Z5405,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6760,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3443,Z7294,Z3443,Z3443⟩⟩,⟨⟨Z657,Z4711,Z657,Z657⟩,⟨(R u127 Z1595 127),Z5530,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2414,Z6889,Z2414,Z2414⟩,⟨Z3689,(R (R Z7499 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4110,(R (R Z7739 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R Z912 u84 84),Z5048,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1836,Z5756,Z1836,Z1836⟩,⟨(R u126 Z2806 126),(R Z7050 u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4356 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1124 u94 94),(R Z5313 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z6362,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z7192,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z547 12),Z4554,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1355,(R Z5445 u91 91),Z1355,Z1355⟩,⟨Z2207,Z6785,Z2207,Z2207⟩,⟨Z3519,Z7324,Z3519,Z3519⟩⟩,⟨⟨Z705,Z4928,Z705,Z705⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6912,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3750,(R (R Z7544 u52 52) u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4220,Z7770,(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z973 20),Z5206,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1870 u116 116),Z5783,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2857,Z7075,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z365 71),Z4408,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z5338,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2062,Z6719,Z2062,Z2062⟩,⟨(R Z3120 u128 128),(R (R Z7225 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z563 12),Z4598,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u20 Z1409 20),(R Z5469 u91 91),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2244,Z6823,Z2244,Z2244⟩,⟨Z3572,(R Z7367 u111 111),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R Z4952 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1731,Z5660,Z1731,Z1731⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6939,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3803,Z7601,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R (R Z7650 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4999,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5693,Z1763,Z1763⟩,⟨Z2656,Z6978,Z2656,Z2656⟩⟩,⟨⟨Z268,Z4279,Z7833,Z268⟩,⟨Z1054,Z5254,Z1054,Z1054⟩,⟨Z1925,Z5832,Z1925,Z1925⟩,⟨(R (R Z2925 u116 116) u128 128),Z7133,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z6747,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,(R (R Z7270 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z635,Z4683,Z635,Z635⟩,⟨Z1553,(R Z5501 u91 91),Z1553,Z1553⟩,⟨Z2295,(R Z6866 u111 111),Z2295,Z2295⟩,⟨Z3645,(R (R Z7466 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,Z7705,(R u1 Z37 1)⟩,⟨(R u20 Z879 20),Z5025,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1816,Z5719,Z1816,Z1816⟩,⟨Z2749,Z7037,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),Z4307,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5282,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R (R Z6022 u52 52) u116 116),Z1966,Z1966⟩,⟨(R u121 Z2955 121),Z7175,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4531,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5410,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2164,Z6764,Z2164,Z2164⟩,⟨Z3452,Z7298,Z3452,Z3452⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4715,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1649 96),Z5540,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2498 112),Z6895,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3710,Z7506,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z88,Z4115,Z7747,Z88⟩,⟨(R Z916 u84 84),Z5054,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1845,Z5762,Z1845,Z1845⟩,⟨(R u126 Z2813 126),Z7058,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4362 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5319 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6506,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R (R Z7200 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4567,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1363,(R Z5450 u91 91),Z1363,Z1363⟩,⟨Z2219,Z6794,Z2219,Z2219⟩,⟨Z3527,Z7332,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),Z4935,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5575,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z6921,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3775,Z7567,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4239,(R Z7784 u111 111),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z982 20),(R Z5213 u91 91),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1879,Z5791,Z1879,Z1879⟩,⟨(R u127 Z2862 127),Z7083,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4415,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z5355,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 Z2070 112),Z6726,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u127 Z3255 127),Z7242,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z567 12),Z4612,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5475 u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2251 12),Z6833,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3578,Z7384,Z3578,Z3578⟩⟩,⟨⟨(R u12 Z769 12),(R Z4960 u91 91),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1743,Z5666,Z1743,Z1743⟩,⟨(R Z2608 u116 116),Z6947,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3809,Z7612,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7667,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5008,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨(R Z2662 u116 116),Z6988,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z287,Z4291,(R (R Z7844 u52 52) u116 116),Z287⟩,⟨Z1072,Z5260,Z1072,Z1072⟩,⟨(R (R Z1945 u46 46) u54 54),Z5855,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7146,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4500,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u57 Z1251 57),Z5386,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),Z6752,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,Z7278,Z3388,Z3388⟩⟩,⟨⟨Z646,Z4687,Z646,Z646⟩,⟨(R (R Z1578 u32 32) u63 63),Z5521,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6871 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3658,(R Z7476 u111 111),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R (R Z7716 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z895,Z5032,Z895,Z895⟩,⟨Z1820,Z5741,Z1820,Z1820⟩,⟨Z2761,Z7042,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),(R Z4324 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1106,Z5290,Z1106,Z1106⟩,⟨(R Z1974 u110 110),Z6114,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),Z7179,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4539,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1328,(R Z5419 u91 91),Z1328,Z1328⟩,⟨(R Z2183 u110 110),Z6769,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3458,(R (R Z7305 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z680,Z4723,Z680,Z680⟩,⟨(R (R u96 Z1657 96) u128 128),Z5548,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R u112 (R Z2505 u111 111) 112) u128 128),Z6901,(R (R u112 (R Z2505 u111 111) 112) u128 128),(R (R u112 (R Z2505 u111 111) 112) u128 128)⟩,⟨Z3716,Z7513,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4200,(R (R Z7752 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5197,Z943,Z943⟩,⟨Z1853,Z5766,Z1853,Z1853⟩,⟨Z2821,Z7064,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z340 7),Z4379,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z5324 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R (R Z6622 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z7205,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4578,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1394,(R Z5459 u91 91),Z1394,Z1394⟩,⟨Z2235,(R (R Z6804 u52 52) u116 116),Z2235,Z2235⟩,⟨Z3533,(R (R Z7341 u52 52) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),Z4942,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5582,Z1706,Z1706⟩,⟨(R u121 Z2551 121),Z6926,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3782,Z7578,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4245,(R (R Z7806 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 Z994 20) u52 52),(R Z5219 u91 91),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1900,Z5803,Z1900,Z1900⟩,⟨(R u127 Z2869 127),Z7095,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4472,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5360,Z1182,Z1182⟩,⟨(R u112 Z2074 112),Z6733,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7250,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,Z4627,Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5479 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2258 12),Z6841,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3593,Z7407,Z3593,Z3593⟩⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z4967,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨Z1750,Z5670,Z1750,Z1750⟩,⟨Z2613,Z6952,Z2613,Z2613⟩,⟨Z3833,Z7619,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3955,(R (R Z7676 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5703,Z1794,Z1794⟩,⟨Z2719,Z6996,Z2719,Z2719⟩⟩,⟨⟨Z293,Z4298,Z293,Z293⟩,⟨Z1076,Z5269,Z1076,Z1076⟩,⟨(R (R Z1950 u46 46) u54 54),Z5863,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z7158,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4506,Z472,Z472⟩,⟨(R u121 Z1279 121),Z5392,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6756,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7282,Z3428,Z3428⟩⟩,⟨⟨Z651,Z4700,Z651,Z651⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5526,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z6881 u52 52) u111 111) u116 116),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3674,Z7489,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R (R Z7725 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z908,Z5043,Z908,Z908⟩,⟨Z1827,Z5748,Z1827,Z1827⟩,⟨(R Z2770 u125 125),Z7046,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4340 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1115,Z5305,Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z6238,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7185 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4545,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1340 u94 94),(R Z5428 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2189,Z6775,Z2189,Z2189⟩,⟨Z3501,Z7311,Z3501,Z3501⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4923,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5556,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,Z7525,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4211,Z7759,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),Z5202,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1862,Z5777,Z1862,Z1862⟩,⟨Z2852,Z7070,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z361 71),Z4392,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5331,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2052 u48 48),(R (R (R Z6702 u52 52) u111 111) u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3071,Z7217,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z559 12),Z4582,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5464 u91 91),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2239,Z6814,Z2239,Z2239⟩,⟨Z3566,Z7357,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z736 71),Z4947,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,Z5655,Z1723,Z1723⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6931,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3787,Z7591,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4256 u91 91),(R (R Z7817 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5229,Z1032,Z1032⟩,⟨Z1908,Z5809,Z1908,Z1908⟩,⟨(R u64 Z2887 64),Z7107,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4476,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1210 96),Z5368,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,Z6738,Z2083,Z2083⟩,⟨Z3321,(R Z7254 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z620,Z4639,Z620,Z620⟩,⟨Z1484,(R Z5485 u91 91),Z1484,Z1484⟩,⟨Z2271,(R (R Z6846 u52 52) u116 116),Z2271,Z2271⟩,⟨Z3608,Z7428,Z3608,Z3608⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4977,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1755,Z5676,Z1755,Z1755⟩,⟨Z2630,Z6958,Z2630,Z2630⟩,⟨Z3840,(R (R Z7625 u52 52) u116 116),Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z7639,(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4996,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,Z5683,Z1760,Z1760⟩,⟨Z2651,Z6975,Z2651,Z2651⟩⟩,⟨⟨Z262,Z4271,(R (R Z7825 u52 52) u116 116),Z262⟩,⟨Z1049,Z5250,Z1049,Z1049⟩,⟨Z1922,Z5826,Z1922,Z1922⟩,⟨Z2908,(R (R Z7126 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5374,Z1224,Z1224⟩,⟨(R u57 Z2099 57),Z6744,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3373,(R (R Z7263 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z629,Z4675,Z629,Z629⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5497 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2282,Z6858,Z2282,Z2282⟩,⟨Z3613,Z7449,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u91 91),(R (R Z7695 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z871,Z5019,Z871,Z871⟩,⟨Z1813,Z5714,Z1813,Z1813⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7025 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4303,Z298,Z298⟩,⟨(R (R Z1098 u30 30) u54 54),Z5277,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,Z5970,Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R (R (R Z7170 u52 52) u111 111) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z485,Z4520,Z485,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),Z5406,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6761 u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3446,Z7295,Z3446,Z3446⟩⟩,⟨⟨Z663,Z4712,Z663,Z663⟩,⟨(R u96 Z1637 96),Z5537,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2423 u48 48),Z6892,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3696,Z7500,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4111,Z7742,(R u65 Z69 65)⟩,⟨(R Z913 u84 84),Z5049,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1839 u52 52),Z5757,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2807 126),(R (R Z7051 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4358 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u94 94),(R Z5315 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z6394 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z7194,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z548 12),Z4556,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1358,(R Z5446 u91 91),Z1358,Z1358⟩,⟨Z2212,Z6787,Z2212,Z2212⟩,⟨Z3521,Z7326,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),Z4931,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5572,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z6918,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3754,Z7546,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4224,Z7776,(R Z189 u76 76)⟩,⟨(R u20 Z975 20),(R Z5208 u91 91),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1871,Z5784,Z1871,Z1871⟩,⟨Z2858,Z7076,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z366 71),Z4411,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z5352,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2064 112),Z6721,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7227,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z564 12),Z4603,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u12 Z1410 12),(R Z5470 u91 91),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2245,(R Z6826 u111 111),Z2245,Z2245⟩,⟨Z3574,(R (R Z7375 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R Z754 u111 111),(R Z4954 u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1732,Z5661,Z1732,Z1732⟩,⟨Z2592,Z6940,Z2592,Z2592⟩,⟨Z3805,(R (R Z7603 u52 52) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7654,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z5000,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5694,Z1764,Z1764⟩,⟨Z2657,(R (R Z6980 u52 52) u116 116),Z2657,Z2657⟩⟩,⟨⟨Z269,Z4280,(R Z7834 u111 111),Z269⟩,⟨Z1058,Z5255,Z1058,Z1058⟩,⟨Z1928,Z5833,Z1928,Z1928⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7135 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z4495,Z436,Z436⟩,⟨(R u57 Z1239 57),Z5380,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z6748,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z7272,Z3384,Z3384⟩⟩,⟨⟨Z637,Z4684,Z637,Z637⟩,⟨Z1564,(R Z5503 u91 91),Z1564,Z1564⟩,⟨Z2310,(R (R Z6867 u52 52) u116 116),Z2310,Z2310⟩,⟨Z3651,Z7468,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,Z7708,(R u1 Z39 1)⟩,⟨(R u20 Z880 20),Z5026,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1817,Z5723,Z1817,Z1817⟩,⟨Z2755,Z7038,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z320 71),Z4308,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5283,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,Z6038,Z1969,Z1969⟩,⟨(R u121 Z2956 121),Z7176,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4532,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1316,Z5412,Z1316,Z1316⟩,⟨Z2166,Z6765,Z2166,Z2166⟩,⟨Z3454,Z7300,Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4716,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5542,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),Z6896,(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u110 110) u111 111) 112) u128 128)⟩,⟨Z3712,Z7508,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,Z7748,(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,(R Z5193 u91 91),Z917,Z917⟩,⟨Z1846,Z5763,Z1846,Z1846⟩,⟨(R u126 Z2815 126),Z7059,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4364 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5321 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z6510,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3034 57),Z7202,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z552 12),Z4568,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1364,(R Z5451 u91 91),Z1364,Z1364⟩,⟨Z2223,Z6796,Z2223,Z2223⟩,⟨Z3528,Z7333,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R Z4937 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5577,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),Z6922,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,Z7569,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4240,(R (R Z7785 u52 52) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z984 20),(R Z5214 u91 91),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1885,Z5793,Z1885,Z1885⟩,⟨(R u127 Z2865 127),Z7084,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4416,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z5357,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2071 112),(R (R Z6729 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7244,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4614,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1447,(R Z5476 u91 91),Z1447,Z1447⟩,⟨(R u12 Z2252 12),Z6835,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3579,(R (R Z7386 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z4962 u91 91),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1744,Z5667,Z1744,Z1744⟩,⟨(R Z2610 u116 116),Z6948,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3823,Z7614,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,Z7673,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5009,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨(R Z2663 u116 116),(R (R Z6990 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z288,Z4292,(R (R (R Z7846 u52 52) u111 111) u116 116),Z288⟩,⟨Z1073,Z5262,Z1073,Z1073⟩,⟨(R Z1946 u46 46),Z5857,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4502,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 Z1268 121),Z5387,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),Z6753,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3401,Z7279,Z3401,Z3401⟩⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨(R Z1579 u63 63),Z5522,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2339,(R (R Z6872 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3663,(R (R Z7477 u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,Z7719,(R u1 Z44 1)⟩,⟨Z897,Z5033,Z897,Z897⟩,⟨Z1822,Z5744,Z1822,Z1822⟩,⟨(R Z2766 u125 125),Z7043,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4328 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1109,Z5300,Z1109,Z1109⟩,⟨(R Z1975 u110 110),Z6122,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),Z7180,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4540,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1336 u94 94),(R Z5421 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2185 u110 110),Z6770,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3469,Z7307,Z3469,Z3469⟩⟩,⟨⟨Z683,Z4724,Z683,Z683⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5549,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R u112 (R Z2506 u110 110) 112) u128 128),Z6903,(R (R u112 (R Z2506 u110 110) 112) u128 128),(R (R u112 (R Z2506 u110 110) 112) u128 128)⟩,⟨Z3722,Z7516,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4206,Z7753,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z964 u84 84) u91 91),Z5198,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1855,Z5774,Z1855,Z1855⟩,⟨Z2825,(R Z7065 u111 111),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),Z4380,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R Z5325 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z6646 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7209,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z556 12),Z4579,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u20 Z1396 20),(R Z5460 u91 91),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2236 u111 111),Z6806,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3534,Z7347,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),Z4943,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5584,Z1712,Z1712⟩,⟨Z2556,Z6928,Z2556,Z2556⟩,⟨Z3783,Z7582,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,(R (R Z7810 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z5220 u91 91),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1902,Z5804,Z1902,Z1902⟩,⟨Z2874,Z7101,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z392 1),Z4473,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1183 20),Z5361,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2075,Z6735,Z2075,Z2075⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7251,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z602,Z4628,Z602,Z602⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5482 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),Z6842,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3594,Z7417,Z3594,Z3594⟩⟩,⟨⟨(R u96 Z798 96),Z4971,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1752,Z5672,Z1752,Z1752⟩,⟨Z2625,Z6953,Z2625,Z2625⟩,⟨Z3835,(R Z7620 u111 111),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4055,(R (R Z7680 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z859,Z5015,Z859,Z859⟩,⟨Z1796,Z5705,Z1796,Z1796⟩,⟨Z2735,(R (R Z6999 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z294,Z4299,Z294,Z294⟩,⟨Z1077,Z5271,Z1077,Z1077⟩,⟨Z1951,Z5864,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z7160 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4507,Z473,Z473⟩,⟨(R u121 Z1280 121),Z5394,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2131,Z6757,Z2131,Z2131⟩,⟨Z3433,(R (R Z7285 u52 52) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z652,Z4702,Z652,Z652⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5527,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6883 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3675,Z7491,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R (R Z7728 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z909,Z5044,Z909,Z909⟩,⟨Z1829,Z5750,Z1829,Z1829⟩,⟨(R Z2771 u125 125),Z7047,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4347 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,Z5307,Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R (R Z6286 u52 52) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7186 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),Z4546,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1346,(R Z5429 u91 91),Z1346,Z1346⟩,⟨Z2194,(R Z6776 u111 111),Z2194,Z2194⟩,⟨Z3509,Z7314,Z3509,Z3509⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4925,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1674 1),Z5557,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2515 57),Z6907,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3738,(R (R Z7529 u52 52) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z4212,(R (R Z7761 u52 52) u116 116),(R u20 (R u12 Z158 12) 20)⟩,⟨(R Z969 u91 91),Z5203,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1867 u116 116),Z5779,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 Z2853 127),Z7071,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4399,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5334,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u48 48),Z6713,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7220,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u12 Z560 12),Z4583,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u20 Z1403 20),(R Z5465 u91 91),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2240 u111 111),(R (R Z6816 u52 52) u116 116),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3568,Z7358,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z739 71),Z4948,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,Z5657,Z1724,Z1724⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6933,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3789,Z7593,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4260,Z7818,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5233,Z1038,Z1038⟩,⟨Z1911,Z5811,Z1911,Z1911⟩,⟨Z2888,Z7109,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),Z4478,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,Z5369,Z1212,Z1212⟩,⟨(R u57 Z2086 57),Z6739,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3327,(R (R Z7255 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z621,Z4640,Z621,Z621⟩,⟨Z1485,(R Z5486 u91 91),Z1485,Z1485⟩,⟨(R u112 Z2273 112),Z6847,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3609,Z7438,Z3609,Z3609⟩⟩,⟨⟨Z811,Z4991,Z811,Z811⟩,⟨Z1756,Z5677,Z1756,Z1756⟩,⟨Z2632,Z6965,Z2632,Z2632⟩,⟨Z3841,(R (R Z7628 u52 52) u116 116),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7641 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z4997,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1761,Z5684,Z1761,Z1761⟩,⟨Z2652,Z6976,Z2652,Z2652⟩⟩,⟨⟨Z265,Z4275,(R (R Z7828 u52 52) u116 116),Z265⟩,⟨Z1050,Z5252,Z1050,Z1050⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨Z2914,Z7131,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z428 65),Z4491,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),Z5376,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2100 57),(R Z6745 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z7266,Z3378,Z3378⟩⟩,⟨⟨Z631,Z4679,Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5499 u91 91),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u112 Z2285 112),(R (R Z6861 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3620,(R (R Z7451 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z4068,Z7699,Z35⟩,⟨(R u20 Z875 20),Z5021,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1814,Z5715,Z1814,Z1814⟩,⟨Z2746,(R (R Z7029 u52 52) u116 116),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z317 7),Z4304,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1099 u54 54),Z5279,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1962,Z5990,Z1962,Z1962⟩,⟨(R u121 Z2952 121),Z7173,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z486,Z4524,Z486,Z486⟩,⟨(R Z1312 u58 58),Z5408,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6762 u52 52) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3447,Z7296,Z3447,Z3447⟩⟩,⟨⟨(R Z674 u46 46),Z4713,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1638 96),Z5538,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6893,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,⟨Z3707,Z7501,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,Z7743,(R u65 Z70 65)⟩,⟨(R Z914 u84 84),Z5051,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1842 u52 52),Z5758,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2809 126),Z7055,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z334,(R Z4359 u91 91),Z334,Z334⟩,⟨(R Z1127 u94 94),(R Z5317 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),Z6426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z7196,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z549 12),Z4560,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1361,(R Z5448 u91 91),Z1361,Z1361⟩,⟨Z2213,Z6789,Z2213,Z2213⟩,⟨Z3522,(R Z7329 u111 111),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),Z4933,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5573,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6919,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R (R Z7550 u52 52) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4231,Z7782,(R Z190 u84 84)⟩,⟨(R u20 Z976 20),(R Z5210 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨(R u127 Z2859 127),Z7078,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4412,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5353,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u112 Z2067 112),Z6723,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u126 Z3204 126),Z7228,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z565 12),Z4610,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5471 u91 91),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u12 Z2246 12),(R (R Z6827 u52 52) u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3575,(R (R Z7381 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z758,(R Z4956 u91 91),Z758,Z758⟩,⟨Z1740,Z5663,Z1740,Z1740⟩,⟨Z2605,Z6942,Z2605,Z2605⟩,⟨Z3806,Z7608,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z7661,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z5004,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5695,Z1773,Z1773⟩,⟨(R Z2660 u116 116),Z6983,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z270,Z4283,(R Z7837 u111 111),Z270⟩,⟨Z1060,Z5256,Z1060,Z1060⟩,⟨Z1931,Z5835,Z1931,Z1931⟩,⟨(R Z2928 u128 128),Z7139,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z440,Z4498,Z440,Z440⟩,⟨(R u57 Z1242 57),Z5382,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,Z7274,Z3385,Z3385⟩⟩,⟨⟨Z641,Z4685,Z641,Z641⟩,⟨(R Z1574 u32 32),(R Z5504 u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2313,Z6869,Z2313,Z2313⟩,⟨Z3653,(R (R Z7472 u52 52) u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,Z7712,(R u1 Z40 1)⟩,⟨Z882,Z5027,Z882,Z882⟩,⟨Z1818,Z5730,Z1818,Z1818⟩,⟨Z2757,Z7040,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z321 71),(R Z4316 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨(R Z1971 u110 110),Z6054,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2957 121),Z7177,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4535,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,Z5413,Z1317,Z1317⟩,⟨Z2171,Z6766,Z2171,Z2171⟩,⟨Z3455,Z7301,Z3455,Z3455⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4721,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5545,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),Z6897,(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩,⟨Z3713,(R (R Z7510 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4191,Z7749,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z922 20),Z5194,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1848,Z5764,Z1848,Z1848⟩,⟨(R u126 Z2816 126),Z7061,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4374,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z5322 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R (R Z6562 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7203,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z553 12),Z4571,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1365,(R Z5452 u91 91),Z1365,Z1365⟩,⟨Z2224,Z6800,Z2224,Z2224⟩,⟨Z3530,Z7334,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),Z4938,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5579,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6923,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,Z7572,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z194,Z4243,(R (R Z7792 u52 52) u116 116),Z194⟩,⟨(R u20 Z987 20),(R Z5216 u91 91),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1893,Z5794,Z1893,Z1893⟩,⟨(R u127 Z2866 127),Z7089,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z386,Z4469,Z386,Z386⟩,⟨(R u71 Z1174 71),Z5358,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z6731,Z2072,Z2072⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7246 u52 52) u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z570 12),Z4615,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1461,(R Z5477 u91 91),Z1461,Z1461⟩,⟨Z2256,(R (R Z6837 u52 52) u116 116),Z2256,Z2256⟩,⟨Z3589,Z7401,Z3589,Z3589⟩⟩,⟨⟨(R u96 Z787 96),(R Z4963 u91 91),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1746,Z5668,Z1746,Z1746⟩,⟨Z2611,Z6949,Z2611,Z2611⟩,⟨Z3827,(R (R Z7616 u52 52) u116 116),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3892,Z7674,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5010,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z5700,Z1791,Z1791⟩,⟨(R Z2664 u116 116),Z6993,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z289,Z4295,Z289,Z289⟩,⟨Z1074,Z5266,Z1074,Z1074⟩,⟨(R (R Z1948 u46 46) u54 54),Z5858,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R (R Z7150 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4503,Z459,Z459⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z6754,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3415,(R Z7280 u111 111),Z3415,Z3415⟩⟩,⟨⟨Z649,Z4695,Z649,Z649⟩,⟨(R u96 Z1581 96),Z5523,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R Z6876 u52 52) u116 116),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3665,(R (R Z7484 u52 52) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R Z7720 u111 111),(R u65 Z62 65)⟩,⟨Z899,Z5034,Z899,Z899⟩,⟨Z1823,Z5745,Z1823,Z1823⟩,⟨(R Z2767 u125 125),Z7044,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4332 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,Z5301,Z1112,Z1112⟩,⟨(R Z1976 u110 110),Z6146,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7182,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 Z503 12),Z4543,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1337 u94 94),(R Z5425 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2187 u110 110),Z6772,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3470,Z7308,Z3470,Z3470⟩⟩,⟨⟨Z689,Z4921,Z689,Z689⟩,⟨Z1659,Z5553,Z1659,Z1659⟩,⟨Z2507,Z6904,Z2507,Z2507⟩,⟨Z3733,Z7518,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4207,Z7754,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),Z5199,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,Z5775,Z1857,Z1857⟩,⟨Z2826,(R (R Z7066 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),Z4384,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z5328,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R (R Z6666 u52 52) u116 116),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7211,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4580,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u12 Z1397 12),(R Z5461 u91 91),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2237 u111 111),Z6808,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3563,Z7354,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),Z4944,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1715,Z5653,Z1715,Z1715⟩,⟨Z2560,(R Z6929 u111 111),Z2560,Z2560⟩,⟨Z3784,Z7584,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R (R Z7813 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5223,Z1023,Z1023⟩,⟨Z1903,Z5805,Z1903,Z1903⟩,⟨Z2878,Z7103,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),Z4474,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1194 20),Z5365,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u112 Z2076 112),Z6736,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),Z7252,(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u63 63) 64)⟩⟩,⟨⟨Z605,Z4631,Z605,Z605⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5483 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u112 Z2269 112),Z6843,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3595,Z7419,Z3595,Z3595⟩⟩,⟨⟨(R u112 Z799 112),Z4973,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1753,Z5674,Z1753,Z1753⟩,⟨Z2626,Z6955,Z2626,Z2626⟩,⟨Z3837,(R (R Z7621 u52 52) u116 116),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R (R Z7683 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z864,Z5016,Z864,Z864⟩,⟨Z1797,Z5709,Z1797,Z1797⟩,⟨(R (R Z2740 u54 54) u61 61),Z7003,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4300,Z295,Z295⟩,⟨Z1079,Z5273,Z1079,Z1079⟩,⟨Z1953,Z5866,Z1953,Z1953⟩,⟨(R u57 Z2947 57),(R (R Z7161 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,Z4508,Z476,Z476⟩,⟨(R Z1282 u91 91),Z5395,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2136,Z6758,Z2136,Z2136⟩,⟨Z3437,(R (R Z7288 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z653,Z4703,Z653,Z653⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5528,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6884,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3677,Z7494,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4107,Z7735,(R u65 Z66 65)⟩,⟨Z910,Z5045,Z910,Z910⟩,⟨Z1831,Z5753,Z1831,Z1831⟩,⟨(R u126 Z2800 126),Z7048,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4348 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1121,Z5308,Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R (R Z6342 u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7189,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4547,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1347,(R Z5443 u91 91),Z1347,Z1347⟩,⟨Z2200,(R (R Z6777 u52 52) u116 116),Z2200,Z2200⟩,⟨Z3512,(R (R Z7318 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4926,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),Z5560,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2516 57),Z6909,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3739,Z7533,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4215,(R (R Z7764 u52 52) u116 116),(R u12 Z159 12)⟩,⟨(R u20 Z971 20),Z5204,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1868 u116 116),Z5780,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2855,Z7072,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z363 71),Z4400,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5336,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2058 112),Z6715,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7221,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4584,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1404 12),(R Z5467 u91 91),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2241 u111 111),Z6818,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3569,(R Z7359 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),Z4949,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,Z5658,Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),Z6934,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3792,(R (R Z7595 u52 52) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4266,Z7819,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,Z5247,Z1041,Z1041⟩,⟨Z1919,Z5812,Z1919,Z1919⟩,⟨(R u64 Z2898 64),(R (R Z7116 u52 52) u116 116),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4480,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1217 96),Z5370,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2089 57),Z6741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3337,Z7259,Z3337,Z3337⟩⟩,⟨⟨Z625,Z4642,Z625,Z625⟩,⟨Z1487,(R Z5494 u91 91),Z1487,Z1487⟩,⟨(R u112 Z2274 112),Z6850,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3610,(R (R Z7442 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),Z4992,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5678,Z1757,Z1757⟩,⟨(R Z2634 u52 52),(R (R Z6969 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3854,(R (R Z7632 u52 52) u116 116),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33724 ok33724)
