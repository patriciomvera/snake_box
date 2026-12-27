import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s41526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 8191237155624174780436) (lf 57349)) (node (lf 14966579355) (lf 1035926877187244043) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 864791188308672556) (lf 12819292319) (lf 12819292319)) (node (lf 52232909938767) (lf 8412724220483030745172) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1122437) (lf 3375425) (lf 891813892429758502) (lf 1122437)) (node (lf 30239724199971) (lf 1026930675263766600) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 1144042956669141036) (lf 1630279) (lf 1630279)) (node (lf 13134550210374361710628) (lf 134702523547656) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 11879456905) (lf 3162479) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1026943869403299936) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 8265006136212335362102) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538449985582) (lf 7305604282303086018568) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805764233) (lf 1053928081825431559) (lf 10805764233) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 8412535038512355262492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 8265123235300205346880) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 6272568601973985820684) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335429) (lf 3162395) (lf 101165136740374) (lf 1335429)) (node (lf 10805829789) (lf 963870384875814966) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171377) (lf 1026926274868150316) (lf 106115557171377) (lf 106115557171377)) (node (lf 122610245099679) (lf 8486484176279750525014) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9887580933094851559428) (lf 3457353) (lf 891806191687614506) (lf 9887580933094851559428)) (node (lf 12416508069) (lf 981901273039798283) (lf 12416508069) (lf 12416508069)) (node (lf 7896134315035445444742) (lf 8412580087702768582708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214755541699262988326) (lf 1103503965234642976) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (node (lf 1450129) (lf 1053967664244621323) (lf 1450129) (lf 1450129)) (node (lf 12396644407632502259728) (lf 8412670160794827784246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372022478413690945710) (lf 7305676339897124077576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671595675) (lf 105562176487468) (lf 10671595675) (lf 10671595675)) (node (lf 12953526453) (lf 8486403079600620503068) (lf 12953526453) (lf 12953526453)) (node (lf 16711950549) (lf 9371999937318829768768) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 747674509326467084) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 828755800259641370) (lf 2483101701)) (node (lf 2617548835) (lf 900825483422728203) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 1008922871206674476) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 193520556703776) (lf 8412724223781565628506) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 647215) (lf 3424597) (lf 999906881764573252) (lf 647215)) (node (lf 10994466657705893576714) (lf 1144030862645379156) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101532526851584983048) (lf 8634031088580233429044) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500755017) (lf 134703328591940) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108525670547) (lf 109960223064075) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 1117021359509012586) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 8634085132875273601078) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 855758702970912776) (lf 2007251) (lf 2007251))) (node (node (lf 1279038238836817932) (lf 125353654517804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819259547) (lf 9371909845535072895004) (lf 12819259547) (lf 12819259547)) (node (lf 12765570287405265141786) (lf 8265123239698251857992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153061708313116862) (lf 891789697402585100) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 891800694129475616) (lf 13221798021)) (node (lf 29140078338083) (lf 1035933474257109003) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940559313576148996) (lf 1053962166686400556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772459235) (lf 9371972933313251541088) (lf 15772459235) (lf 15772459235))) (node (node (lf 7600842271574581133446) (lf 3408225) (lf 891820483728162884) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1144031961552699403) (lf 1433647) (lf 1433647)) (node (lf 15772246211) (lf 8486511179185817124916) (lf 15772246211) (lf 15772246211)) (node (lf 130857656139946) (lf 828743704423596040) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10256632915856606773254) (lf 900805692213133323) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 1035913683047645212) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 9150485886046581620800) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 5534689831825006821388) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846487) (lf 900818886352863239) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211743) (lf 9371981903129110954012) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 9150639012831959007304) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 7231844334202947633172) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3293455) (lf 999880487445594132) (lf 548869)) (node (lf 8191210140627843104918) (lf 1053941278180196404) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833775) (lf 981884780365135916) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418591) (lf 9371954912317672259668) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1646729) (lf 3522881) (lf 101166210678822) (lf 1646729)) (node (lf 10847144907794593103878) (lf 1035937872303685643) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 7896026217641687826484) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099004218327990436) (lf 1103503963624030216) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1543675923) (lf 3342703) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 1035951066443415563) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 7822320307239519846454) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 6125039683181291503624) (lf 16040943823) (lf 16040943823))) (node (node (lf 1515671) (lf 1116978478555529244) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651826838) (lf 7379562406379015110684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 9150566950839874437184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716307161192) (lf 828747003226963980) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1335431) (lf 3326235) (lf 8191210135125922136086) (lf 1335431)) (node (lf 10805813393) (lf 1008906381149601846) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933595545760) (lf 1144019866924613676) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9371954918371161194702) (lf 8412724221582542372950) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10537279629) (lf 3244363) (lf 999900284157935664) (lf 10537279629)) (node (lf 12416508041) (lf 1026937272333533268) (lf 12416508041) (lf 12416508041)) (node (lf 8486466157489704943750) (lf 7822320306140008218676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941383) (lf 134702523793446) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 1117018061242564708) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 9371900852629469298742) (lf 1728595) (lf 1728595)) (node (lf 1949872) (lf 792708306576998408) (lf 1949872) (lf 1949872))) (node (node (lf 10671579283) (lf 109960491499564) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 8043735265026314502172) (lf 16711622837) (lf 16711622837)) (node (lf 2040021) (lf 8412670170690432434248) (lf 2040021) (lf 2040021)) (node (lf 1720444884563509310) (lf 7305676342096147333132) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 828753601639006240) (lf 4630618117)) (node (lf 6644097059) (lf 963875882433953856) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 1117009263874179116) (lf 15235326147) (lf 15235326147)) (node (lf 15101304993) (lf 8486529214475047567450) (lf 15101304993) (lf 15101304993))) (node (node (lf 1302673) (lf 3359063) (lf 108864000032838) (lf 1302673)) (node (lf 15772016811) (lf 981902372551442443) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 8265105214304626065460) (lf 13490495625) (lf 13490495625)) (node (lf 1621361843598295112) (lf 134705073422430) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 14295474325) (lf 126452897726475) (lf 14295474325) (lf 14295474325)) (node (lf 1387137825643986964) (lf 1144042957541720170) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 9150611981338590085174) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 7453376393276635529224) (lf 2023603) (lf 2023603))) (node (node (lf 86322065875085) (lf 128649974349835) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466222563482) (lf 9150566931048665137180) (lf 104466222563482) (lf 104466222563482)) (node (lf 122610245066907) (lf 9150566955237920948296) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067201) (lf 76972793921548) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 319495) (lf 3424565) (lf 999887085186564128) (lf 319495)) (node (lf 55528894275589) (lf 1116998268757737483) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543875) (lf 1035951066443415596) (lf 15369543875) (lf 15369543875)) (node (lf 15504007363) (lf 9371999954911015813216) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288473613) (lf 3539297) (lf 909835983359918150) (lf 3288473613)) (node (lf 7449485359) (lf 1026940568519524363) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 8486529193584326639668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 876645) (lf 666607517010395144) (lf 876645) (lf 876645))) (node (node (lf 10671546515) (lf 963856091224653852) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091763) (lf 6715425576528734748700) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672326) (lf 8265096213702441074752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523800631) (lf 6124985642184786214924) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112411) (lf 954862082686615563) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 819754091852234796) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832803997) (lf 8265105231896812109908) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 6125039690877872898070) (lf 548875)) (node (lf 53330676293661) (lf 1144013270459334708) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 1053942375476805676) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 9371972926716181774420) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 352267) (lf 3195205) (lf 8191246172719034187814) (lf 352267)) (node (lf 12282290339) (lf 1117002667811340360) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 8486322028001467220020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 1103490769752735756) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5570224147) (lf 3424627) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 1117015860944044043) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 8412616117599299239990) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 8191075019440519381000) (lf 16040911023) (lf 16040911023))) (node (node (lf 1319049) (lf 1144000075715018763) (lf 1319049) (lf 1319049)) (node (lf 12416639157) (lf 8412580074508629049372) (lf 12416639157) (lf 12416639157)) (node (lf 1761493) (lf 9150593972437638709312) (lf 1761493) (lf 1761493)) (node (lf 1153058410315284664) (lf 7231844329804901122060) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1597579) (lf 3490077) (lf 82470352060438) (lf 1597579)) (node (lf 123705863938193) (lf 1053942375476805643) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 1008916274136809516) (lf 1597507) (lf 1597507)) (node (lf 9371954918370892693662) (lf 8634103164865969160278) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 253969) (lf 3178833) (lf 882809992917844030) (lf 253969)) (node (lf 12416589961) (lf 1035944469373550603) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 8412616116499787612212) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 134703463465030) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 1144039659006836836) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 8634040096878999814198) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 891813890416492552) (lf 974931) (lf 974931))) (node (node (lf 8043492070650799079562) (lf 119855827861548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2039993) (lf 8634031075386093895708) (lf 2039993) (lf 2039993)) (node (lf 2040009) (lf 9371900862525073948744) (lf 2040009) (lf 2040009)) (node (lf 141304358887615) (lf 855785093665898508) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 882806692772347936) (lf 9463472261)) (node (lf 15235063971) (lf 981890277923356683) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1026938369496236076) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 9150621008329054142554) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433739) (lf 3359067) (lf 122058139484240) (lf 1433739)) (node (lf 26941055131661) (lf 1026938369496236043) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328513094792527882) (lf 9150548929844295155764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7181459531) (lf 5903588682303826657288) (lf 7181459531) (lf 7181459531))) (node (node (lf 99516339626117) (lf 85764859985931) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 819740897712635932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531270608053633044) (lf 9150639002936354357302) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 8781541966586139164680) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 103914654638221) (lf 136348770959404) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581245) (lf 9150593952646429409308) (lf 1581245) (lf 1581245)) (node (lf 999920078253867162) (lf 9150593976835685220424) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105537) (lf 7305586274501646270484) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1368199) (lf 3359031) (lf 101166076264484) (lf 1368199)) (node (lf 15369281699) (lf 954873081225707592) (lf 15369281699) (lf 15369281699)) (node (lf 13490495621) (lf 1035953265466703916) (lf 13490495621) (lf 13490495621)) (node (lf 8634112179769926238370) (lf 9371981942711529554020) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5435957257) (lf 3359079) (lf 8781650087062056714310) (lf 5435957257)) (node (lf 4228243495) (lf 1035947770391609434) (lf 4228243495) (lf 4228243495)) (node (lf 14765605060) (lf 8634112153373526245428) (lf 14765605060) (lf 14765605060)) (node (lf 69826438324327) (lf 6124994647185017716744) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429708439) (lf 1008892087766876188) (lf 14429708439) (lf 14429708439)) (node (lf 135802505339063) (lf 8412526031313100505116) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038163) (lf 9150539929242110165056) (lf 14967038163) (lf 14967038163)) (node (lf 17114800375) (lf 7010429357724455305228) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375858207) (lf 981883680853491723) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 963869282075574316) (lf 12953575607) (lf 12953575607)) (node (lf 53332690034767) (lf 9150548947436481200212) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 855785094202769428) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 828753600967917590) (lf 77978150488493595035746308)) (node (lf 10625756967207516225564) (lf 864791188308672523) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 175926222913568) (lf 954868679756480556) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202833862863) (lf 9150639019429028773972) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1400971) (lf 3227975) (lf 999890383721447462) (lf 1400971)) (node (lf 127005875298467) (lf 1144024264971190283) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 7379562419573154644020) (lf 127008023060679) (lf 127008023060679)) (node (lf 56631493189671) (lf 1103503964563554326) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 1450159) (lf 1035953265466703883) (lf 1450159) (lf 1450159)) (node (lf 16040714439) (lf 9371846809433940754486) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 7305658325498614562824) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 98959536521227) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 7896107269240841109532) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711868617) (lf 9371972915721065496640) (lf 16711868617) (lf 16711868617)) (node (lf 2007261) (lf 7453223273088327909388) (lf 2007261) (lf 2007261)))) (node (node (node (lf 7158066364012550996100) (lf 3211553) (lf 7453223280784909303834) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 1116992772475125814) (lf 15101075617) (lf 15101075617)) (node (lf 6644342851) (lf 1117002666804314156) (lf 6644342851) (lf 6644342851)) (node (lf 193520556818512) (lf 9371981935014948159574) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 385035) (lf 3293521) (lf 999903583229689918) (lf 385035)) (node (lf 101166211170440) (lf 1117009264881107028) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874309) (lf 9371846808334429126708) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720617126) (lf 134706147819630) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10537312403) (lf 85770966892555) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1117019159478976523) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 9150566945342316298294) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 1071957875511640072) (lf 679987) (lf 679987))) (node (node (lf 15944730714125) (lf 123151745122315) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685041835) (lf 8265105201110486532124) (lf 12685041835) (lf 12685041835)) (node (lf 1558297154224275530) (lf 8486466154184659615816) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140203773386943) (lf 999900281742016524) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 999900283084193824) (lf 11074117765)) (node (lf 12013887651) (lf 1026926277217255488) (lf 12013887651) (lf 12013887651)) (node (lf 46734143692867) (lf 1144031961552699436) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181459523) (lf 9372063002007264231514) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695879) (lf 3539291) (lf 130854232637544) (lf 1695879)) (node (lf 3288703013) (lf 1117010364392734806) (lf 3288703013) (lf 3288703013)) (node (lf 13893198019) (lf 8634058110177997701172) (lf 13893198019) (lf 13893198019)) (node (lf 131407411962027) (lf 5534689829625983565832) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7822230220957683957892) (lf 819740903148535836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307680295) (lf 963856087935975452) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295802005) (lf 7896107289032050409536) (lf 14295802005) (lf 14295802005)) (node (lf 2007221) (lf 999873890375827464) (lf 2007221) (lf 2007221))) (node (node (lf 8117414155484147122316) (lf 139647305891884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 9150611967044938924060) (lf 12953559197) (lf 12953559197)) (node (lf 15101305051) (lf 9150611991234194735176) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 828747003763834900) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3162431) (lf 828755801064947750) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 981894675969933323) (lf 15369281669) (lf 15369281669)) (node (lf 14295801989) (lf 1053968763756265516) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 9150639029324633423974) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731940489) (lf 3228009) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 1117012562409111563) (lf 11879702695) (lf 11879702695)) (node (lf 14765555852) (lf 9371999930721760002100) (lf 14765555852) (lf 14765555852)) (node (lf 69826438291535) (lf 8191029983444245594120) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782210711) (lf 1026906486276390940) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 7379517370382741323804) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967038103) (lf 8486466149786613104704) (lf 14967038103) (lf 14967038103)) (node (lf 17114783975) (lf 666609716033650700) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819112095) (lf 1026919677798285319) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 1035926877187244076) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701911) (lf 8486484175180238897236) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 999900282278887444) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 891794095449096212) (lf 90117)) (node (lf 12819095703) (lf 1053941275965161479) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 900819985864507436) (lf 17114325175) (lf 17114325175)) (node (lf 69825364451415) (lf 8486511196778003169364) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1187977) (lf 3408193) (lf 909828290939273254) (lf 1187977)) (node (lf 56628540137507) (lf 1026930672914726923) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 1144050653250650156) (lf 47833655337027) (lf 47833655337027)) (node (lf 125909316706469) (lf 1103489669972656136) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879587985) (lf 3244399) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 1026943867054456843) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 8412580088802280210486) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 7453178234893030866952) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12416458903) (lf 1053928083772227612) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 8486322014807327686684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 8412697187890150195264) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 828744804203675660) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597573) (lf 3195163) (lf 999900282413105174) (lf 1597573)) (node (lf 123705863954589) (lf 963870381587218443) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695665) (lf 1035933474257109036) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202699612367) (lf 8634058128869695373398) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 9887652990688889487364) (lf 3490121) (lf 909820588586516522) (lf 9887652990688889487364)) (node (lf 11208532105) (lf 1008922873824018516) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 8486367063997741006900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 134702523777060) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1053967666459263076) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252492816) (lf 8486457137089800208438) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17248936113) (lf 7453250292487068925960) (lf 17248936113) (lf 17248936113))) (node (node (lf 10537361555) (lf 105557411594251) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184565) (lf 8633977032190565351452) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843413) (lf 9372062987713613070400) (lf 1843413) (lf 1843413)) (node (lf 69826438225983) (lf 6494019602851450667020) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 7453250302382673575962) (lf 4630585349)) (node (lf 2885984291) (lf 954868683179196480) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 1026937269984591916) (lf 13356277955) (lf 13356277955)) (node (lf 15101321437) (lf 8486511200076538052698) (lf 15101321437) (lf 15101321437))) (node (node (lf 81605370723245044590002182) (lf 3473749) (lf 107764488405060) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 1144030862041055243) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512069) (lf 9150539922645040398388) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 134703462613062) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136283283) (lf 117656804573195) (lf 117110136283283) (lf 117110136283283)) (node (lf 29140480991253) (lf 1117021359777448042) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 9150593966940080570422) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 7305793433487435923464) (lf 2007219) (lf 2007219))) (node (node (lf 1279039888305586188) (lf 126450682658827) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819194011) (lf 8265123215508996046876) (lf 12819194011) (lf 12819194011)) (node (lf 122610379350171) (lf 8412697192288196706376) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249067257) (lf 8191246158425383026700) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1105927) (lf 3326257) (lf 909815092638990368) (lf 1105927)) (node (lf 55528894275619) (lf 1053947874981527616) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 1117012562409111596) (lf 13490495683) (lf 13490495683)) (node (lf 15369789635) (lf 9150621011627589025888) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187857) (lf 3440993) (lf 8191246189211708604484) (lf 1187857)) (node (lf 3288719403) (lf 1008926172358901850) (lf 3288719403) (lf 3288719403)) (node (lf 15772377291) (lf 8634085131775761973300) (lf 15772377291) (lf 15772377291)) (node (lf 130857655943338) (lf 7231790284410349322248) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10256777031044682629126) (lf 954848891969896476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 1053928081825562652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 9371846814931498893376) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 5682263784414951669772) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128799) (lf 900818890580885556) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 9150638988642703196188) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843421) (lf 9371999941716876279880) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 7305631310497920057364) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 81370840432660) (lf 548871)) (node (lf 1318945) (lf 1116991672695062580) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 1008906378532012076) (lf 140200551833759) (lf 140200551833759)) (node (lf 105784551419033653416149022) (lf 8486529211176512684116) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1138699) (lf 3547567) (lf 1071957877524906022) (lf 1138699)) (node (lf 10847144912192639614982) (lf 1035937874786959432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687883331) (lf 8043600170231632674868) (lf 56630687883331) (lf 56630687883331)) (node (lf 134155788124324) (lf 134699302060040) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1053965467167572064) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 7896107283534492270646) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 828750301493461000) (lf 16040943791) (lf 16040943791))) (node (node (lf 1319061) (lf 1116978477548142603) (lf 1319061) (lf 1319061)) (node (lf 9076653868811560468630) (lf 7822284264148849655836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255893) (lf 8412724209487914467392) (lf 15101255893) (lf 15101255893)) (node (lf 25233924214) (lf 7231817308207136849932) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1597575) (lf 3375389) (lf 891795194960723990) (lf 1597575)) (node (lf 12953329821) (lf 1008906378532012043) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595480224) (lf 954873077803057196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8265145767599913156766) (lf 8486511197877514797142) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10537246853) (lf 3260747) (lf 8191246178216592326704) (lf 10537246853)) (node (lf 12416589989) (lf 1026937269984591883) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 7896107282434980642868) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 1103503965637296166) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 1144039658134208519) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 17181819056) (lf 792708308187611144) (lf 17181819056) (lf 17181819056))) (node (node (lf 120407194820755) (lf 116557292929068) (lf 120407194820755) (lf 120407194820755)) (node (lf 1581241) (lf 8265096193911231774748) (lf 1581241) (lf 1581241)) (node (lf 16711950537) (lf 8486457146985404858440) (lf 16711950537) (lf 16711950537)) (node (lf 1720444884026638398) (lf 7453250294686092181516) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2483200005) (lf 3260711) (lf 747685504442744864) (lf 2483200005)) (node (lf 11208532131) (lf 963875879145439243) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1144030862041055276) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214564941984) (lf 8634103167064992415834) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1433745) (lf 3408215) (lf 1071965575314260038) (lf 1433745)) (node (lf 15771984035) (lf 1008923973335646294) (lf 15771984035) (lf 15771984035)) (node (lf 110514207752328) (lf 8412679166894570913844) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 134706147213416) (lf 1925227) (lf 1925227))) (node (node (lf 12147925125) (lf 136348502523915) (lf 12147925125) (lf 12147925125)) (node (lf 169328347742228) (lf 1144050653854679160) (lf 169328347742228) (lf 169328347742228)) (node (lf 1744981) (lf 9371972910223507357750) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 891787498379329544) (lf 1859795) (lf 1859795))) (node (node (lf 121506572230805) (lf 128652189450284) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466222497946) (lf 9371927859933582409756) (lf 104466222497946) (lf 104466222497946)) (node (lf 122610245001371) (lf 9371927884122838220872) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105593) (lf 1071933684510752780) (lf 2105593) (lf 2105593)))) (node (node (node (lf 581639) (lf 3473717) (lf 8781650066171335786528) (lf 581639)) (node (lf 10773348923200854310916) (lf 1116998270033264704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1053965465221333036) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 9372063005305799114848) (lf 15504007331) (lf 15504007331))) (node (node (lf 5435957261) (lf 3228003) (lf 999907975236288582) (lf 5435957261)) (node (lf 3154468903) (lf 1026940571136852058) (lf 3154468903) (lf 3154468903)) (node (lf 13624713357) (lf 8634103146174271488052) (lf 13624713357) (lf 13624713357)) (node (lf 876589) (lf 8191020976244990836744) (lf 876589) (lf 876589))) (node (node (lf 12282159251) (lf 963856087935844363) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 7379508363183486566428) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 8412670166292385923136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798679) (lf 6272559594774731063308) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596059) (lf 963869285364187188) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672799) (lf 864790088797028396) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810589) (lf 8412679184486756958292) (lf 1810589) (lf 1810589)) (node (lf 3383707) (lf 8191102047635353419796) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 828750302432985110) (lf 286739)) (node (lf 53330676293649) (lf 1144013269854748683) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 1116992771199516716) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862875) (lf 8634112170965712289876) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 614411) (lf 3227973) (lf 909818389563260966) (lf 614411)) (node (lf 15503515811) (lf 1117002668079775816) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 8633895980591412068404) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 134699570298892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (node (lf 1369121227842879504) (lf 1117015862219309152) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14966972619) (lf 8486403093894271664182) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 720650714149552136) (lf 17114718415) (lf 17114718415))) (node (node (lf 1515681) (lf 1144000076588236828) (lf 1515681) (lf 1515681)) (node (lf 136901614297269) (lf 8486367050803601473564) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101255881) (lf 8486529200181396406336) (lf 15101255881) (lf 15101255881)) (node (lf 2105589) (lf 7305631306099873546252) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335443) (lf 3522845) (lf 6272613645666841002010) (lf 1335443)) (node (lf 123708011454621) (lf 1053942377691824182) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 1026930672914726956) (lf 4765294659) (lf 4765294659)) (node (lf 9371950412022486253726) (lf 9150611998930776129622) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 385041) (lf 3211601) (lf 891817192172601406) (lf 385041)) (node (lf 828759099600830600) (lf 1035944471856726100) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874311) (lf 8486403092794760036404) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846502) (lf 16443179088) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801122309) (lf 3441023) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 1053968763756265483) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 9371909859828724056118) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 101164197216264) (lf 974899) (lf 974899))) (node (node (lf 1286173) (lf 119852807585803) (lf 1286173) (lf 1286173)) (node (lf 12819341491) (lf 9150539909450900865052) (lf 12819341491) (lf 12819341491)) (node (lf 1117015867253227720) (lf 8043744296414825070664) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304358756543) (lf 891813890684928012) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11074084997) (lf 3195179) (lf 891813892027105312) (lf 11074084997)) (node (lf 11476983971) (lf 1008911878707740736) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1035945568885194796) (lf 15235375299) (lf 15235375299)) (node (lf 6778806307) (lf 9371981937213971415130) (lf 6778806307) (lf 6778806307))) (node (node (lf 1695883) (lf 3391835) (lf 12348883024) (lf 1695883)) (node (lf 24741897609229) (lf 1035945571099918422) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328519692063694858) (lf 9371909858729212428340) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076604459) (lf 7305541231908302716936) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108525670533) (lf 85771235459100) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 864776894657429532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 186922681532436) (lf 9371999931821271629878) (lf 186922681532436) (lf 186922681532436)) (node (lf 2040053) (lf 909801896888844296) (lf 2040053) (lf 2040053))) (node (node (lf 103914386137229) (lf 139646432804871) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548469) (lf 9371954881531346681884) (lf 1548469) (lf 1548469)) (node (lf 999920078253801626) (lf 9371954905720602493000) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 675621313334919188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3408183) (lf 101166076461092) (lf 1630343)) (node (lf 125906229436579) (lf 963880277192015879) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 1053967664244621356) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 9150639028225121796196) (lf 1876069) (lf 1876069))) (node (node (lf 3288604689) (lf 3424615) (lf 1071965570348154950) (lf 3288604689)) (node (lf 7449468967) (lf 1053962166686400523) (lf 7449468967) (lf 7449468967)) (node (lf 13557596300) (lf 9150620987438333214772) (lf 13557596300) (lf 13557596300)) (node (lf 61030076833871) (lf 828744803935240200) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14429905047) (lf 1026906483658555399) (lf 14429905047) (lf 14429905047)) (node (lf 101717107859607) (lf 8633886960198017777692) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134471) (lf 9371900858127027437632) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 86441664369572614550798358) (lf 981883684142137396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 981883680853491756) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701915) (lf 9371909876321398472788) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 891813891221798932) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 8191102048734865047574) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 900819990092513334) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421881) (lf 963875879145439276) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862815) (lf 9371999948313946046548) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1663115) (lf 3260743) (lf 101166478917674) (lf 1663115)) (node (lf 127005875364007) (lf 963886877550231636) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007486173379) (lf 7822284277342989189172) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808136231) (lf 134702523695130) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 1035953267949748324) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 7896161326730020814902) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 747672310303211528) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404098780955983101962) (lf 98965375057964) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1515703) (lf 8043681221830785957916) (lf 1515703) (lf 1515703)) (node (lf 1761481) (lf 8634112159970596012096) (lf 1761481) (lf 1761481)) (node (lf 2007229) (lf 738667310071709708) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1089541) (lf 3244321) (lf 6272640667264605274138) (lf 1089541)) (node (lf 123708011454609) (lf 1144014369970962486) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 1144024264971190316) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818464) (lf 9150639020528540401750) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 647179) (lf 3342673) (lf 104465953521726) (lf 647179)) (node (lf 101166882275464) (lf 1117009263874179083) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120437257) (lf 8043735278220454035508) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 1103503967247908926) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147925139) (lf 98965106622475) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 1117019160754192486) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 9371927874227233570870) (lf 14698586323) (lf 14698586323)) (node (lf 1666396739890462770) (lf 7305766411889671651336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888187405) (lf 125351036813319) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685041819) (lf 8412679153700431380508) (lf 12685041819) (lf 12685041819)) (node (lf 1558297154224275482) (lf 8634040106774604464200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1153061708850118878) (lf 101164465848332) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 101165808025632) (lf 13221601413)) (node (lf 15235113123) (lf 1026926274868150283) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 1008926169741606956) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459491) (lf 8486529217773582450784) (lf 7181459491) (lf 7181459491))) (node (node (lf 1433759) (lf 3318163) (lf 8191246185913173721150) (lf 1433759)) (node (lf 3288702989) (lf 1117010363385823243) (lf 3288702989) (lf 3288702989)) (node (lf 14698537163) (lf 9150566944242804670516) (lf 14698537163) (lf 14698537163)) (node (lf 131407411765419) (lf 5682263782215928414216) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1237015) (lf 819740897712504843) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 981870486713892892) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002017000365523092) (lf 8043681241621995257920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 74773770665992) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615890572) (lf 819754097288069172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 9371972895929856196636) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 9371972920119112007752) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 3309887) (lf 828759099599880230) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 1008916276754251848) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369543813) (lf 1117019159478976556) (lf 15369543813) (lf 15369543813)) (node (lf 7047258149) (lf 9371999958209550696550) (lf 7047258149) (lf 7047258149))) (node (node (lf 10805715085) (lf 3309929) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 1117012563684425818) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 9372062981116543303732) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 675614717875765256) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7896026205551422750854) (lf 1035913685262712860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 7822239228152575868956) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577650887) (lf 8634040102376557953088) (lf 16577650887) (lf 16577650887)) (node (lf 17114783959) (lf 8191020978444014092300) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966595743) (lf 1026919677798285323) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117039) (lf 1053941275965161516) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690001951) (lf 8634058127770183745620) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 101165002719252) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 8191246162823429537812) (lf 155653)) (node (lf 14966579351) (lf 1053941277911760948) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 954863182198259756) (lf 17114325167) (lf 17114325167)) (node (lf 69825364451407) (lf 8634085149367948017748) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13490069641) (lf 3440961) (lf 101166210482214) (lf 13490069641)) (node (lf 56628540203047) (lf 1026930675532202056) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 7084369478396991160372) (lf 56629748359235) (lf 56629748359235)) (node (lf 134155788370116) (lf 1103490769484300296) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 792721505079361672) (lf 3285391) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819226791) (lf 1026943869671735392) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 8633941017687197483062) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 693629114774667272) (lf 16040943847) (lf 16040943847))) (node (node (lf 1319063) (lf 1053928081825431563) (lf 1319063) (lf 1319063)) (node (lf 9076653869361651925142) (lf 8633895967397272535068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 8486484164185122619456) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 6051225687487578062860) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1138823) (lf 3244315) (lf 101165136936982) (lf 1138823)) (node (lf 12953329823) (lf 981884783385329718) (lf 12953329823) (lf 12953329823)) (node (lf 7121298999747529801888) (lf 1053947873035026476) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202699579599) (lf 9150566962934502342742) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 9887652997286160605194) (lf 3162443) (lf 909828291610361904) (lf 9887652997286160605194)) (node (lf 12416589991) (lf 1008922874092453972) (lf 12416589991) (lf 12416589991)) (node (lf 8486466154191170060422) (lf 8633941016587685855284) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526567) (lf 1103503965503078436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1117018060974129252) (lf 1466419) (lf 1466419)) (node (lf 1513262256791076880) (lf 8634031089679745056822) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2097390) (lf 765686708812726280) (lf 2097390) (lf 2097390))) (node (node (lf 120407060603027) (lf 109955994976263) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 9150485866255372320796) (lf 1515701) (lf 1515701)) (node (lf 16711852233) (lf 7896161336625625464904) (lf 16711852233) (lf 16711852233)) (node (lf 1720444884563640414) (lf 828755799320117260) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 909828290133966874) (lf 1409392645)) (node (lf 2886000675) (lf 954868679756480523) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1035944469373550636) (lf 13624713411) (lf 13624713411)) (node (lf 17248821471) (lf 8634085152666482901082) (lf 17248821471) (lf 17248821471))) (node (node (lf 1187979) (lf 3490133) (lf 108863999836230) (lf 1187979)) (node (lf 10994736874783047434250) (lf 1144030862913814612) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 9371900851529957670964) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598311524) (lf 134703462809670) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10537312389) (lf 119855827861515) (lf 10537312389) (lf 10537312389)) (node (lf 169328347856932) (lf 1144042956669140999) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134419) (lf 8486529194683838267446) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 882780299124572168) (lf 2023651) (lf 2023651))) (node (node (lf 88521223397525) (lf 126453166161964) (lf 88521223397525) (lf 88521223397525)) (node (lf 12013887643) (lf 8412697168098940895260) (lf 12013887643) (lf 12013887643)) (node (lf 121510733373595) (lf 8486484168583169130568) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105599) (lf 891789699013197836) (lf 2105599) (lf 2105599)))) (node (node (node (lf 73735) (lf 3375413) (lf 999887084515360800) (lf 73735)) (node (lf 29140078338053) (lf 1053947873035026443) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571876035) (lf 1144034160575987756) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 9371981940512506298464) (lf 15369789603) (lf 15369789603))) (node (node (lf 1140957193) (lf 3490145) (lf 891820485338775620) (lf 1140957193)) (node (lf 3288719399) (lf 1008926169741606923) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 9150593965840568942644) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 7305577260705321746440) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10256777044239291965446) (lf 954848888546885643) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578646) (lf 1116978477548273692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65427317907479) (lf 7896161332227578953792) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800679) (lf 5903624713299868942348) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375612447) (lf 900818886352863243) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956079) (lf 9371999917527620468764) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101304989) (lf 9372062992111659581512) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 8191075026037589147668) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 6272586621870053474326) (lf 155659)) (node (lf 53330676293663) (lf 1116991671687872523) (lf 53330676293663) (lf 53330676293663)) (node (lf 9371810785588483047582) (lf 1026920777309929516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 105785658223678075989245982) (lf 8634103163766457532500) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 106507) (lf 3457347) (lf 8191210143922015158310) (lf 106507)) (node (lf 10847144912193109417990) (lf 1053952273028038728) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687948871) (lf 8264961099116549947444) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1103463281961631756) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 3359091) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 1053965465221333003) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 8043681236124437119030) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 7305631303900850290696) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220745) (lf 1116978478823964700) (lf 1220745) (lf 1220745)) (node (lf 106115288719541) (lf 7896071240443822080028) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150857) (lf 8486511185782886891584) (lf 14430150857) (lf 14430150857)) (node (lf 25233924200) (lf 7305604284502109274124) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1204363) (lf 3391773) (lf 8191246163922941165590) (lf 1204363)) (node (lf 15100813469) (lf 1026920777309929483) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933327044768) (lf 963880277192015916) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9371954918371161194654) (lf 9150593984532266614870) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 702640716170477700) (lf 3293515) (lf 909823888732012592) (lf 702640716170477700)) (node (lf 11879620745) (lf 1026937272601968724) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 8043681235024925491252) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143297191) (lf 134701583761450) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691405347) (lf 1144039658738401380) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 8412679167994082541622) (lf 6107603027) (lf 6107603027)) (node (lf 2097328) (lf 855785093397463048) (lf 2097328) (lf 2097328))) (node (node (lf 14698143899) (lf 116553870049291) (lf 14698143899) (lf 14698143899)) (node (lf 16711688377) (lf 8412670146501176623132) (lf 16711688377) (lf 16711688377)) (node (lf 1843401) (lf 8634031099575349706824) (lf 1843401) (lf 1843401)) (node (lf 141304358953183) (lf 8191120057635816423436) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 8191102054232423186464) (lf 4630683653)) (node (lf 11476967587) (lf 963875882702389312) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 981902372551442476) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 9150612001129799385178) (lf 1859683) (lf 1859683))) (node (node (lf 1695889) (lf 3424599) (lf 111063023091786) (lf 1695889)) (node (lf 1053937981793255562) (lf 1008923970718318603) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1663051) (lf 8486466143189543338036) (lf 1663051) (lf 1663051)) (node (lf 7449960547) (lf 5460866824533992112136) (lf 7449960547) (lf 7449960547))) (node (node (lf 14295408773) (lf 85764859985927) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759972) (lf 1144050653250650123) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 186922681647172) (lf 8634112154473037873206) (lf 186922681647172) (lf 186922681647172)) (node (lf 1859763) (lf 8191246156226359771144) (lf 1859763) (lf 1859763))) (node (node (lf 103914386186381) (lf 136348502523948) (lf 103914386186381) (lf 103914386186381)) (node (lf 103366039781530) (lf 8412724189696705167388) (lf 103366039781530) (lf 103366039781530)) (node (lf 120410684874907) (lf 8412724213885960978504) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 5903633724897170210836) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1122439) (lf 3506485) (lf 828753601907441700) (lf 1122439)) (node (lf 10773348927598900822020) (lf 1144019867529101376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295834821) (lf 1117015860944044076) (lf 14295834821) (lf 14295834821)) (node (lf 15772442819) (lf 8634112179761805312100) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731785) (lf 3391845) (lf 108858631127110) (lf 2214731785)) (node (lf 4228243499) (lf 1035947770123173978) (lf 4228243499) (lf 4228243499)) (node (lf 14832722061) (lf 9150611980239078457396) (lf 14832722061) (lf 14832722061)) (node (lf 827437) (lf 666607518621007880) (lf 827437) (lf 827437))) (node (node (lf 14429642899) (lf 981870486713761803) (lf 14429642899) (lf 14429642899)) (node (lf 105015777091751) (lf 7822230220953321111580) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 8486457142587358347328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798647) (lf 6493920523659648335884) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228112407) (lf 963869282075574283) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719620923834398) (lf 900818886352863276) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1826911) (lf 8486466160781729382484) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 7453250299084138692628) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 8191075027137100775446) (lf 548883)) (node (lf 10625612834976808796176) (lf 1144013270727770164) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926223028256) (lf 1144014369366392876) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195679) (lf 9150621005030519259220) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1155211) (lf 3162439) (lf 999890383050244134) (lf 1155211)) (node (lf 15503581351) (lf 1144024264971190279) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 9150404814656219037748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 134699570495500) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 1144037459715145824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714443) (lf 8633977046484216512566) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 738665111048454152) (lf 17114718383) (lf 17114718383))) (node (node (lf 1515657) (lf 98959536521223) (lf 1515657) (lf 1515657)) (node (lf 12953526455) (lf 8633941003393546321948) (lf 12953526455) (lf 12953526455)) (node (lf 16711950551) (lf 8634103152771341254720) (lf 16711950551) (lf 16711950551)) (node (lf 2105565) (lf 6272631652368769122316) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597587) (lf 3490079) (lf 7231844337501482516506) (lf 1597587)) (node (lf 12953329809) (lf 1116992772206690358) (lf 12953329809) (lf 12953329809)) (node (lf 5033730115) (lf 1035937872303685676) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 9371972927815693402198) (lf 1843297) (lf 1843297))) (node (node (lf 647185) (lf 3244369) (lf 909831590682116158) (lf 647185)) (node (lf 101166882275492) (lf 1053958870097805396) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535120453641) (lf 8633977045384704884788) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071983720075411622) (lf 134705074077790) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182836931262867980292) (lf 3506559) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 1053968765970890854) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 8412697182392592056374) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 999900281473581064) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 119856096297004) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819341483) (lf 9371900838335818137628) (lf 12819341483) (lf 12819341483)) (node (lf 1794139) (lf 8265105225299742343240) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 909828289194442764) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 909828290536620064) (lf 13221568645)) (node (lf 12013854883) (lf 1008911876090232843) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1053959967663112236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 9150639022727563657306) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302663) (lf 3440987) (lf 130854232637520) (lf 1302663)) (node (lf 3020251149) (lf 1035945568885194763) (lf 3020251149) (lf 3020251149)) (node (lf 12175328519691862294538) (lf 8265123228703135580212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13355938164155175485482) (lf 630578719991365640) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117110136348821) (lf 810733703893778460) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 900805692213264412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916741) (lf 9372062982216054931510) (lf 14295916741) (lf 14295916741)) (node (lf 2007269) (lf 8191264170624869285896) (lf 2007269) (lf 2007269))) (node (node (lf 8117414157133615939732) (lf 139647037456428) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548445) (lf 8486529180390187106332) (lf 1548445) (lf 1548445)) (node (lf 990912328639266970) (lf 8486529204579442917448) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3187075) (lf 675621314945531924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3424567) (lf 8191246171619522560036) (lf 1122313)) (node (lf 12148056197) (lf 963880280480464968) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 1117018059967332396) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258211) (lf 9371999957110039068772) (lf 7047258211) (lf 7047258211))) (node (node (lf 5436088337) (lf 3457383) (lf 111057654382666) (lf 5436088337)) (node (lf 7449600047) (lf 1053962168901124186) (lf 7449600047) (lf 7449600047)) (node (lf 14765605004) (lf 9371981916323250487348) (lf 14765605004) (lf 14765605004)) (node (lf 69826438324303) (lf 7305586267904576503816) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 100615985488019) (lf 1026906486007955484) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 9150395794262824747036) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 8043744292016778559552) (lf 14967038151) (lf 14967038151)) (node (lf 16712130775) (lf 7305577262904345001996) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805829787) (lf 1008905281637974068) (lf 10805829787) (lf 10805829787)) (node (lf 17114341567) (lf 1008905279020367916) (lf 17114341567) (lf 17114341567)) (node (lf 53332690034719) (lf 8265123246295321624660) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293449) (lf 909828289731313684) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 7453250300183650320406) (lf 1138821)) (node (lf 10625756967207516225552) (lf 954863185621057590) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691389105) (lf 981890277923356716) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245099727) (lf 9372062998708729348180) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1155085) (lf 3293511) (lf 101166479114282) (lf 1155085)) (node (lf 8486322024707295297670) (lf 963886874261880843) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 7896071253637961613364) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 1103503964831989786) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 1053967664244621319) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 8043735279319965663286) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 8191102041038283653128) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 85232590831888008332066826) (lf 100059182366731) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 8265042150715703230492) (lf 16711622839) (lf 16711622839)) (node (lf 2040023) (lf 9150620994035402981440) (lf 2040023) (lf 2040023)) (node (lf 1810621) (lf 8781388846397831544844) (lf 1810621) (lf 1810621)))) (node (node (node (lf 872488965) (lf 3277089) (lf 828753601236353050) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1144014369366392843) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5570617411) (lf 963886874261880876) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457250336) (lf 9371999949413457674326) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385055) (lf 3375445) (lf 891820490707484740) (lf 385055)) (node (lf 101166882259080) (lf 1117009265149542484) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259970569) (lf 8265096207105371308084) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 1103490773510832196) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14295408787) (lf 100064618266635) (lf 14295408787) (lf 14295408787)) (node (lf 1466531) (lf 1144040758250029158) (lf 1466531) (lf 1466531)) (node (lf 14295916739) (lf 8412724203990356328502) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 855758701360300040) (lf 2023669) (lf 2023669))) (node (node (lf 1279039888305635348) (lf 125353386082348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684976283) (lf 8486466129995403804700) (lf 12684976283) (lf 12684976283)) (node (lf 1558297154224209946) (lf 9150548940839411433544) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1153061708850118846) (lf 1071957875780075532) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 891800692518862880) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1026926277485690944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021381) (lf 1026940568519524396) (lf 55531042021381) (lf 55531042021381)) (node (lf 106993846205060452603936802) (lf 8634103170363527299168) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 1695903) (lf 3342687) (lf 909831585313407038) (lf 1695903)) (node (lf 3020201997) (lf 1117010364661170262) (lf 3020201997) (lf 3020201997)) (node (lf 15772278987) (lf 9371927873127721943092) (lf 15772278987) (lf 15772278987)) (node (lf 129207851638955) (lf 5903624711100845686792) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47832446984211) (lf 864776894657298443) (lf 47832446984211) (lf 47832446984211)) (node (lf 30239992635415) (lf 1008892084880769052) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 8412616123096857378880) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 999873891047030792) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 864790093561856052) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8634112140179386712092) (lf 1564735) (lf 1564735)) (node (lf 1810651) (lf 8634112164368642523208) (lf 1810651) (lf 1810651)) (node (lf 3260675) (lf 7305604288900155785236) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188989884648439812) (lf 3326271) (lf 855785095410728998) (lf 1188989884648439812)) (node (lf 1026919682161262724) (lf 1008916274136809483) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182341) (lf 1144040757645852716) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 9372063010803357253738) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456909) (lf 3391851) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1144034161180262490) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 7822284278442500816950) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538450182190) (lf 5903651732698609958920) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10805764245) (lf 1035913683047514123) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322663) (lf 7896026204447548293148) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430036119) (lf 9150548936441364922432) (lf 14430036119) (lf 14430036119)) (node (lf 17114783927) (lf 666609717644263436) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579287) (lf 1026919680415924276) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117023) (lf 1116991671687872556) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701903) (lf 9150566961834990714964) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 1071957876316946452) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 891794097059708948) (lf 286725)) (node (lf 14966841503) (lf 1053941275965161483) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 963870381587218476) (lf 17114325151) (lf 17114325151)) (node (lf 69825364418639) (lf 9150593983432754987092) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13490069641) (lf 3506497) (lf 999900283486847014) (lf 13490069641)) (node (lf 10846928735012479320070) (lf 1035937874518523976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 7379517383576880857140) (lf 47834058006599) (lf 47834058006599)) (node (lf 134155788370084) (lf 134699301863432) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1204243) (lf 3309935) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 1035951068658057312) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 9150449851752004452406) (lf 6375989323) (lf 6375989323)) (node (lf 17114718443) (lf 693629116385280008) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237129) (lf 1053928084040663068) (lf 1237129) (lf 1237129)) (node (lf 9076626847213796245654) (lf 9150404801462079504412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068439) (lf 8634058116775067467840) (lf 135804653068439) (lf 135804653068439)) (node (lf 206716307161192) (lf 6272586616372495335436) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1204359) (lf 3277083) (lf 7305766419586253045782) (lf 1204359)) (node (lf 15100813471) (lf 981884780365135883) (lf 15100813471) (lf 15100813471)) (node (lf 9445602264933595545776) (lf 1116998268757737516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202699579551) (lf 9371927891819419615318) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9731940485) (lf 3195211) (lf 101166881570864) (lf 9731940485)) (node (lf 11879637129) (lf 1026937269984591879) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489772093574) (lf 9150449850652492824628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 127008828350631) (lf 134701181108260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1117018059967332363) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 9150539923744552026166) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17181819056) (lf 765686710423339016) (lf 17181819056) (lf 17181819056))) (node (node (lf 14698127515) (lf 109960223064108) (lf 14698127515) (lf 14698127515)) (node (lf 16711622837) (lf 9371846795140289593372) (lf 16711622837) (lf 16711622837)) (node (lf 1745097) (lf 8265096218100487585864) (lf 1745097) (lf 1745097)) (node (lf 1720444884563640382) (lf 7010528436916257636364) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 8191246166121964421146) (lf 2483134469)) (node (lf 3422871587) (lf 954868683447631936) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1053958868151468076) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 9150593986731289870426) (lf 15101321377) (lf 15101321377))) (node (node (lf 1187975) (lf 3539285) (lf 999907981276201030) (lf 1187975)) (node (lf 11745452195) (lf 981902375571374166) (lf 11745452195) (lf 11745452195)) (node (lf 13490512009) (lf 8043744285419708792884) (lf 13490512009) (lf 13490512009)) (node (lf 1621353597059760200) (lf 16442523728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12147990677) (lf 123154362793995) (lf 12147990677) (lf 12147990677)) (node (lf 169328347856916) (lf 1144042956669141003) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 8634103147273783115830) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 882780300735184904) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397517) (lf 128649974349831) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222563498) (lf 8634058096983858167836) (lf 104466222563498) (lf 104466222563498)) (node (lf 122610245066955) (lf 8634058121173113978952) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067233) (lf 999876089399083020) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 188423) (lf 3391797) (lf 87967910199328) (lf 188423)) (node (lf 55528894341157) (lf 1116998269764829248) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295802051) (lf 1026943867054456876) (lf 14295802051) (lf 14295802051)) (node (lf 15772475619) (lf 9150639026026098540640) (lf 15772475619) (lf 15772475619))) (node (node (lf 2214731789) (lf 3514795) (lf 107759119499332) (lf 2214731789)) (node (lf 4228259887) (lf 1026940570868416602) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 9371954894725486215220) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 7453151213295266594824) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 84023517546408279781031942) (lf 954848892238331932) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 1144000075715149852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 65426780905495) (lf 8043735284817523802176) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 6051198665889813790732) (lf 8523800663) (lf 8523800663))) (node (node (lf 2080595991) (lf 954862086109429812) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956063) (lf 9372062967922403770396) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 8043744303011894837332) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 828747003898052630) (lf 286731)) (node (lf 53328528777233) (lf 1116991672963498036) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 1035927976698888236) (lf 1581121) (lf 1581121)) (node (lf 123710025195735) (lf 9150611997831264501844) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 221195) (lf 3178821) (lf 882796791798988838) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1053952273296474184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8412535051706494795828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 1103489670241091596) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812127763) (lf 3391859) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 1117015861950873696) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 8265042165009354391606) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 720650712538939400) (lf 16040911055) (lf 16040911055))) (node (node (lf 1515669) (lf 1144000076319801372) (lf 1515669) (lf 1515669)) (node (lf 12416639157) (lf 8043645193033766928412) (lf 12416639157) (lf 12416639157)) (node (lf 16711868629) (lf 8634085138372831739968) (lf 16711868629) (lf 16711868629)) (node (lf 16712130745) (lf 6272613637970259607564) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1335435) (lf 3440925) (lf 891795196571336726) (lf 1335435)) (node (lf 106113677893777) (lf 1035927978913873974) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602263833815416992) (lf 981894675969933356) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9371954918371161129118) (lf 8486529212276024311894) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 139275) (lf 3342667) (lf 96764003221552) (lf 139275)) (node (lf 12416491657) (lf 1035944471588290644) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 8265042163909842763828) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 134702926594110) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46731190509573) (lf 3383707) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 1144039658134208523) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 8486466144289054965814) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 882806691161735176) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 116557561364524) (lf 14698111123) (lf 14698111123)) (node (lf 16711688377) (lf 8486457122796149047324) (lf 16711688377) (lf 16711688377)) (node (lf 2040033) (lf 9150539933640156676168) (lf 2040033) (lf 2040033)) (node (lf 141304358887647) (lf 765688909446594572) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 7453250305681208459296) (lf 4630814725)) (node (lf 12013838499) (lf 981890280943468608) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1008923970718318636) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 9371972930014716657754) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302667) (lf 3490135) (lf 111063023288394) (lf 1302667)) (node (lf 26941055131685) (lf 1026938371845161046) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175256455500754599946) (lf 8634040095779488186420) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 5682227753418909384712) (lf 7449960523) (lf 7449960523))) (node (node (lf 14295670933) (lf 85770967023644) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 810733698323677212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681647124) (lf 9371981917422762115126) (lf 186922681647124) (lf 186922681647124)) (node (lf 1728691) (lf 891787499989942280) (lf 1728691) (lf 1728691))) (node (node (lf 88521223348365) (lf 136347495268363) (lf 88521223348365) (lf 88521223348365)) (node (lf 104465551409306) (lf 8634085118581622439964) (lf 104465551409306) (lf 104465551409306)) (node (lf 999920078253867210) (lf 8486511190180933402696) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105569) (lf 6124994653782087483412) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1237127) (lf 3522869) (lf 7453250307880231714852) (lf 1237127)) (node (lf 12148056227) (lf 1144019866924613643) (lf 12148056227) (lf 12148056227)) (node (lf 15369576645) (lf 1144037459110920236) (lf 15369576645) (lf 15369576645)) (node (lf 15772442787) (lf 9150621013826612281444) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473609) (lf 3457381) (lf 999907975907491910) (lf 3288473609)) (node (lf 7449468971) (lf 1035947767908483083) (lf 7449468971) (lf 7449468971)) (node (lf 14832672909) (lf 9371972909123995729972) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 5903633718300100444168) (lf 1957999) (lf 1957999))) (node (node (lf 12282224791) (lf 1008892084880637963) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 8043591149838238384156) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248573974) (lf 8634031095177303195712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 828743704692031500) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596055) (lf 981883683873701940) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 954862082686615596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690034775) (lf 8634040113371674230868) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 8191120062033862934548) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3211543) (lf 720658410730946582) (lf 548899)) (node (lf 10625756950164884652048) (lf 864791193073483830) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1441187619047604256) (lf 900825483422728236) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202833862871) (lf 9371981933915436531796) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1269899) (lf 3211591) (lf 91266445082662) (lf 1269899)) (node (lf 15503646887) (lf 1144024265575612488) (lf 15503646887) (lf 15503646887)) (node (lf 127007083520195) (lf 9371765743541136310324) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808365607) (lf 134702523662358) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430800) (lf 1144037459110920203) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966972615) (lf 9150485880549023481910) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 828753600028393480) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 828750302433935496) (lf 98965106622508) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 9150449837458353291292) (lf 12953526455) (lf 12953526455)) (node (lf 1843415) (lf 9150611986836148224064) (lf 1843415) (lf 1843415)) (node (lf 2105533) (lf 7010501415318493364236) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1597603) (lf 3178785) (lf 7305631313796454940698) (lf 1597603)) (node (lf 15100813457) (lf 1116992771199516683) (lf 15100813457) (lf 15100813457)) (node (lf 5570601027) (lf 1053952271081603116) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 8634112172065223917654) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 253963) (lf 3260753) (lf 104465953325118) (lf 253963)) (node (lf 96768164659336) (lf 1053958870366240852) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259986953) (lf 9150485879449511854132) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108012517094375590) (lf 16443179112) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499315) (lf 1117019160485757030) (lf 1499315) (lf 1499315)) (node (lf 6107586627) (lf 8634058111277509328950) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 101164197412872) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 123154362794028) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819341467) (lf 8043744272225569259548) (lf 12819341467) (lf 12819341467)) (node (lf 52232909840411) (lf 8412679177889687191624) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 101164465651724) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 101165807829024) (lf 10000375941)) (node (lf 15235080355) (lf 1026926274868150279) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1117010363385823276) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 9371999951612480929882) (lf 6913024035) (lf 6913024035))) (node (node (lf 1433735) (lf 3490139) (lf 122058139566174) (lf 1433735)) (node (lf 26941055082509) (lf 1053959969609433174) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291233317385788735498) (lf 8412697181293080428596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 630578721601978376) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136283269) (lf 810733698323546123) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 954848888547016732) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 7822320312737077985344) (lf 14832804037) (lf 14832804037)) (node (lf 2007253) (lf 909801898499457032) (lf 2007253) (lf 2007253))) (node (node (lf 8117414157133615939724) (lf 139646432804875) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559221) (lf 8634103132980131954716) (lf 12953559221) (lf 12953559221)) (node (lf 999919527894007962) (lf 8634103157169387765832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 8781325800401094754324) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188959098322862084) (lf 3522871) (lf 90166933454884) (lf 1188959098322862084)) (node (lf 15369412773) (lf 981894678989979720) (lf 15369412773) (lf 15369412773)) (node (lf 15369674949) (lf 1144039658134208556) (lf 15369674949) (lf 15369674949)) (node (lf 6778806309) (lf 9372063007504822370404) (lf 6778806309) (lf 6778806309))) (node (node (lf 5436219409) (lf 3178857) (lf 122052770775120) (lf 5436219409)) (node (lf 11879702699) (lf 1117012563415990362) (lf 11879702699) (lf 11879702699)) (node (lf 120959836651660) (lf 9150639001836842729524) (lf 120959836651660) (lf 120959836651660)) (node (lf 69826438324271) (lf 675614716265152520) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118208171532435) (lf 1026906483658555403) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642841255) (lf 9371756723147742019612) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716439) (lf 8412679173491640680512) (lf 16577716439) (lf 16577716439)) (node (lf 16712130743) (lf 7453151215494289850380) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805829783) (lf 1008905281906409524) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 1026919677798285356) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001999) (lf 8412697198885266473044) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 101165002522644) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 882806692101259286) (lf 1204357)) (node (lf 10625756967207516209168) (lf 954863182198259723) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691323553) (lf 1008911876090232876) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612375) (lf 8412697199984778100822) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 80999653353768227677749252) (lf 3342663) (lf 7453376411968333201450) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 981901276059746388) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 8043645206227906461748) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 134702523744288) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 1581233) (lf 1053967666190827620) (lf 1581233) (lf 1581233)) (node (lf 53331750363153) (lf 8265096208204882935862) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 747672311913824264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10404368998033136959498) (lf 100064886702124) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 8412616103305648078876) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 9150639008433912496192) (lf 15101239497) (lf 15101239497)) (node (lf 140753864720572) (lf 828753600296828940) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1409359877) (lf 3326241) (lf 6494019610548032061466) (lf 1409359877)) (node (lf 1335331) (lf 900825487650652224) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 981901273039798316) (lf 6644359235) (lf 6644359235)) (node (lf 1585320401457250336) (lf 9372062999808240975958) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647199) (lf 3391829) (lf 107764488208452) (lf 647199)) (node (lf 1400875) (lf 1144030862041055239) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 8412670159695316156468) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 134703328395332) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516339626131) (lf 105562176487435) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466515) (lf 1144040757645852683) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 8486511180285328752694) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8191210127429340741640) (lf 2007267) (lf 2007267))) (node (node (lf 1279039888305635340) (lf 125351036813323) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819259563) (lf 8634040082585348653084) (lf 12819259563) (lf 12819259563)) (node (lf 1558295504352788506) (lf 9371909869724328706120) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1153061708849987774) (lf 855760900383555596) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 8191246169420499304480) (lf 13221666949)) (node (lf 1351717) (lf 1035933476472012864) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 1035947767908483116) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695919) (lf 3375457) (lf 8781650082664010203198) (lf 1695919)) (node (lf 11068262641749675245580) (lf 1144031962157006934) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698504387) (lf 8412724202890844700724) (lf 14698504387) (lf 14698504387)) (node (lf 130857656139978) (lf 6051198663690790535176) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 47832447049751) (lf 900805696441352220) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 1026906483658686492) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470535) (lf 8486403099391829803072) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147495) (lf 8781650052977196253192) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846491) (lf 864790088797028363) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 9150620974244193681436) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853149) (lf 9371981927318366765128) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 7453178241490100633620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989885118226438) (lf 3350935) (lf 882806693175001126) (lf 1188989885118226438)) (node (lf 1368103) (lf 1026930672914726919) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1117021358502264876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1103458883646619656) (lf 6778560549) (lf 6778560549))) (node (node (lf 10805715081) (lf 3441003) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 1144034160575987723) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 8043645207327418089526) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 6272586614173472079880) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237141) (lf 1035913685531148316) (lf 1237141) (lf 1237141)) (node (lf 135801968320663) (lf 8043600157037493141532) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 9371909865326282195008) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095707) (lf 1035926879402246196) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 1144013269854748716) (lf 12819292335) (lf 12819292335)) (node (lf 69825498701855) (lf 9371927890719907987540) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p41526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49e609a8813920a204a93bc4b50a4549d62088214a4e702448fe52718642499a937c8950fd949b618c80e0a4d7208c44b526387360e0a8f2d13b0d75135e21d84d69c47395c72285f91c45477e8ef80c2a3830bac8e048a79252229a400c09905ee038203dc0650186200449387ed00f6001c9224899818647940b14805818620044028927122e1fb444c9263091d49a607e926689d3026c274519d81864674400526780e20be407052658976148292dc1e9011e496a931c00900f5498631a8526a4bf10445c4525d86be473292dc10f06be47f2928d25109d1496601e80a29013030c40488db120e1c0a92bc0ef0a0a1f6a929c4fd00ca10ec929525580ca494e25a8490a4a300ac070480b9016030a927c7a307dd4936032816289af1b4c26b524b8c6e446a924d1ff11691f6e25b80650fb5491e40080c2a48b470c144490f9256243c39d523f80ca48fa921c0ed00ff019403f5241831e075291fc04100ed48f607682e5239948ee03291d8a473104418b51eb8c6e149a8e6c06523d6236c42682870026001c8e651eb80ca1fd440e91eaa3bf477c1465237903220928e8c019018647443eb485591b6215291ac2fd0e41224e48b8892913f21fc44f47e18fc2030a401c8030185474e06191d30335446e061852722362002919c2fd0e4948c69118418a45f119488c522da4020852915d1ff0ff948a629885ef0b75489e2f78e60858302441605225917621fc3ff51f1812a03f48f85223923a22123efc8db0fbd46fe06191bf00f11f9e3f388c4a443452431d521f8eba1e2290ec93111a724ac469491d923e247290dc8090185486646788e7126922fe49588bea42f0c0c3935215a3460d12909c7670bf21ea2908c86f1116483e4929102a41b1d74903520b863e109a904c345240f21bc44589250f1548163768d94839f03ec0e7492d925e24b48d352038a3618ba028c0f900a146f606480cf2379214649388509093245c4245201907647fe48b87f0a3f301a48fc51fd80ce030c8f28166a3f70d1442ed1a30f11214e429885d062547e601f8076a34b46943c447fb92521fea8f8c0590159478e4948852a3bf478c424484580d247c23f0c801124e1fe2028c09500a202b23eac845109a1f543f087ed113a477a8fbc80501851f6e0618801100a1f543ed87ed1132477e8ef807aa3eb245c44c51f3909a236c44e51f1848a0a228f7c43b0ac612528f6c0c310021f5442d8312a3d701dc0028160a3d3027c18887fb10bb24a442e51e7a3ca030a8f0d1e10185206648b8818a3cb20648f1c91710094786403913102c121863f08860a3bf002424851dd8de22fe20e7c095039e46f240ac9271029476e033804101da476603b80c3237f46fc3f64827920a209a8e4d1c91089475e0f38160a3ab249c42248239252208a44ac9271129474e41191d19252200a455c827120a22aa8e7c837042d206e40d8905109547360b08077239720548e4c9270fd9203e494880ea38f0c7c217512b813644aa8e2c7e1109923f649588fca387213406187e1101147061228286a37f249c40051bd80ae02b28ddd10b0f0d44e613b9138a21f1d7488748778f8a1c343de47e98fd221da8dcc25504ae1d428a9c3d90bd6454a8dbc54f236b23143c587e78fce248a8d9c75d234e1fae3f5892ca3630c7c3e8872ca35f1ce42dd51ad82e60e1a8d5c0a909f146a63af86c10f0d469e3ae87a8a34b0d1c8d1c91b10cf24ac43351a192361e2a8cac75923291f9648e87e5110a104a464c8c90fd71fac48c878aa33f0c2c209519d8faa22c4291519b8a56153a8ccc3db0f3d465e3b584890ad14656197834ea327049c1a351918ea61f2c3c8518f8e720d1a8c6c75d0f15462e1278038a313084431d51878c7614ac47191859182153a8c1c63b11ca1f9c4438414a30314b42dd517f8ed21ea28bec41506ca45ee4408871925e21c28bcc8bf125623828bbc211082945d60a481d4a2e714c42dd516f87a645ba434c869082a1f944425171925a24bc432516f874a45aa8b6c327068d45ae3ab8331029e0d3a488c9110e7545a641788c1923e23028b3c7710f79459609181210ea1458e45e88d1925e23428b0c8d1125e24628afc569117a457649788c8a2b70f241e5833d05990c8e48f886886370c8c18d80e0a2b300cc01a8670a2af17ac054823103ad455612d83030599454e11780a903ad454617f82cca29f179c23b84f0a29b177427184f0a29718e48a4c91d123e238a342c7550d09451e3e18790a28b1da41f18362a28714ac2a6514187920f3404c824d06020b3289ec517227944fe1fa83c8a27b15d4891513b8136144422584e8a2731d641cf83d7069944de422892710b521e64938878a26b01cc251877f094144ce44d9131920a206a897c3d306620d32128c0d301b200e2127c24f04a21d42896c0730a221282895c51309d144a6392872d05fa449e28d80e0a24b178c27a512383f618aa890c4fd0a4918f62f9863ca23f178c27c511d818e035411e511b924e22c2316c75904ee1a2a314c62d01ba18a288cc27b04e600e288bc5eb0f3d23b649588eca22b178c3cf51138d5a43f2888c11902460752887c789221b1e9c885c919221324bc49651078ec21e2a882c1230361440e3b1878aa20314f429f8038a1ff1e2c3998344a1fb094c17f829ca1f717bc87cc5310b71) (q (ReplayFast.packedGroup 6 0x2cfa8e3c7d1238d4dce230888d11654dc63e8879ea6df238447188bf123a153c398878aa6c71f149b1536d868e28029b5c1530ab54da6332866300714d9e2a6845709f14d963aa879ea6c71c94383936196661bac4e1535f8b7e2bba9aec1a70ba14d6e38a871326a2192a9acc71501c14d5e9a685d0a6ab1d843c59353a44610529a8c231044603829a7c13103814d361db879ea697023c04985d90bc22bbc9998ab0a6930f7420a53478dda270a9a2c6610d0d4d0e12682cca6831edc1e4533f811e023499ec211037d4cee9149339a66a235299bc20b08514cd648e878aa66714b42df489d80d222748fa91c5266347dc0078288a65f024c28488e6a65b025407d80e0a6571e7427853298bba1752993c44309861282992c4e9088a447a991c43b096e4c52990c51703ea15fc88285c9046218aa98fc8150ff14c7602180ef097a01e298dc6670dbd4c662f281daa62f010c2589315892249be9378078a6271874988c5410b9d44162e49104a61f1d4412780390cc609f2916c41103c648b2986c1ed06be0582307c5410bb2183c2e7530b8fbe0a22984c03d036e0282435c66f10d54c1e01a8117023212a4982c6a30d521d42981c7590f3d4c062f4879ea5ff19bc37252fd889e11343a851d381220bb48e952fb87b60d3297cc5e309e14bde8e48288a5eb18643e392f38e261eea978c52d0b714bbe2f78216a5db090491f91c9050d4bae197834ca5d3145c25452e78a02239a972c06f04060382210c4210f3d185e3bd87c70c2e1efa971c03d09764b8603c92dfa456028296ec6610d094b6e38386e2a59b10341ea92cca5b3140c8ce527f80de49fa96bc5b5033d4b563e487bca5a7043c0cd52d18bce1e7a967c40d259b0cdc1e65127840e449a965c433091d4b2638480e0a58f085c05087fb10714b1691c847ea5870b9434886fea24f0c2489352c18cc21b92408c8110ff94afe9008216a57b0d14433888308254aee0b192b9a2621f7295bc57509414ad63cb872ca567158c0b351cf91ce473a958c13f04de00e2957c163246e0672956c8db0e014aae37286610cde09f2954c44309514a9e2ae868d09514a963dc8632a547093c13e52a1a3fe01e294fc519253b110c251529b8fc6219294cc8e725154a5e2198490a52b1dec3dd529386124a0628c80e0a4ef0164932c0fb03a202b292dc7b90612103292cc033023a0d3c13e51dba3b622ca92bc56924ab233c41a524da3fe01fa923d1ff00ed4916221847ea47b472c03b52398892111c3a851f383d6239a8f7c0772396475a8f5c5030a451ec618487b10819214e438886485870b8c167824310a60b0a8f4c8e50c7124be074804705ae24ba1c4c57d09410e061c087490711477e8f98490a3b7478c162492f811a47a23f0c08d0fc124ae0349244925301a48ef492781ee49da48fc09324ad1f5603587d4922f07848ed491581e24992489c50123d52446173923889af024c26b490d85e2496a485c50723dd24260f09280920f0784926490583c248f2480c4ff24a923ee046925880ef019403b407d80ca01f203cc06500f1066e047819a850f01a414340a3811a028a161c09105850676047819c833f023c0cf449180d6124204fc08d013d134604984d0891f01ac247449580d61252249c06b09250a2e034828a851f01a4147428d80d20a320b3c06702cd058e033816282cb019c0b2416180ce0582267c093099d134e04984d289ab024c26a40a1811a0282052c08d01490b1604882c491f3247c48848f3923e23ca466c91f119921d648f887490af24ac42b482d925620b232ec9170cb91f6648b87d891eb245c47c4811922e2042473c927248d1f4e49387d2914b249c480488b924e2292444c88b111121be445886e9067222c41941f391ce07ca472c8e711c9235e47388d6919f239c46748c591ce2312451c8e7114520c647388308883242c22048f1921623d2450c90b114123be48588ee8fc724bc3f148eb925e23c243fc87f1211237643f88dc917721fc45d48db91b6241a448c8db11f520f6482883c8faf24a43eb488d92522242421c92910851cee48a873a906b244c39d47e3921a1cea32ec8eb0cb91106446844083e720d40f940198fc600623eec7dd00311f663ec80188faf1f5c00c47d38fa60062916c0ed00ca48b28e0c0692381475e087806723ad4a3e0ef928ea2d70f4c8b55155813245528a8c09922a1451e3a99146a27b191c89e46878eaa1a1a1a8c75906a10d4e3ac8352a22701c4889429d80e20a72166c0990599128e03984a282f701bc0bd40ad812a02b2345c7550d151a263aa86888ab71d5c2ad434f8eb20d3a1aac75906a90d363ac834c8f231d4c3c85105812e44120d8c0970361129603984a4894f01cc25344a180e61282897c759225d44b6225912ca1fb01c487e52918f8e1e7a916d22d00ed4a3e047810b036a066a435c66d00711fc63f8891710be0c5a42cc86b121621628fcc0ef23f14a363e7872c862b0b9c079841106294a2e4588524a51310b41f744a980e612a2943c62f0c624a162a085d4a5071c1c43dc7c50f8110b646d887a884b10b43cb8424a38717e462648af90fe22ba410c927104121368e1828e8fbf00643ef884ca50304240b0527f83ee038293ec16b024949ee16791ec851301a4144480796a61bac5ca40c3900e030a3f0c7e10145) (ReplayFast.packedGroup 6 0x50e63ab9370a86f481c1a3543187b2025404b9430a42348441a354358136025427a54338136025c30985d2a863179411981d6a85f14b42a754278136025c2ed9426a85b153ca15c347285321bc46354278a761752991c5052645509632f8750a8471bac4c392c10dda25e24cdc99b0dd6282259acb350dd62712a10c09b01324b6aa0fc763283d506ea0d8364a83f0d94a0ec78b28371fa449254198be616eaa0bc09b012e4a12915c03d00f248ac47d5415845610a2a09c095012e179411681d6a82323e4499540f8e0e1caaa06d1cb02c1502e39787350ad10b7643382dd0695502612c825b0ea1501e3cb8793067a50163a8825b0799500e87d85ef2803234c470863aa7ff0244171921aa7fb191c31853fb80d209043e953f98d36124a9fbc10f11314fd6049850711cd4fce17881f123ed4fc60a58354a7df1d943d353ed82064fae0fc80e0a7d3040c9f3c1fb01c14f9628c84a6a7c7105487fc883110a219c48e90fea7c31f3c39353df8dda31ea496c92d12314d762a0935ca7bb4f24070809707994f6e9a99102a4df49bc24753d9a43a16ea9ebc0fb1ef14f5627f84b524de124a161c6d305854f4e2db84cea7a31ab414e52d383ce4b4a9e7c079279b492429153cb8da61c029e4c099060203829e3c109021e3d8a9e2c7d70fdd4f0e01f80769133019c44c53c183ce066c91b8162a77f018401c53bd8f8e1eea9ddc6690f021d429dcc50d0d1e12429dbc57d276b07f408d817aa76715d49d8c517094d4e5e2889396a3cf07848f38164a75f0cbc1ed834ea6c70c8c442533787e22cfe19b83c687530ea41a74b39a2121e92584c3dd266d2a262958a8895df17e49098ad58c762ac647289349513484c2a78a61918224ca500c147069d270e3e6879e92fb17843cf43a38a8217420dfc1bf11ca233c46289c316724d8c59f93b1161216a42ce8a89156106fe9d98ab1126a270c59c93af15de25f44e18b3926c62cfc047808d276a4cfc0e081bf14c204c410587cd14020e8c1eb859d08522b541ee9212a76b270c59c9363167e20bc41988c1119a23a42ce8a8995aa17e42959143151218e29d9c9c30b522ce29d6c82d11c14ea634284570a992bbe9d493ad15dd2a264e18b3926c62cfc3b38569095a16c454453b1938616bc59c53ad93862ce49d693af8b5e2c229d6d363167e270c59c808f012617cc9be88d511a6230446688e10c7216a42d8859d15622a2456a852d22861d9c2568568a7570c0420653a987aa177c4e18b3926eb1d4c9ba53978896128a9bac7cb0f3d4db64639347864e21bc1a24b198be618ea307c4e30c1d270e4e1934716314d7e19883cca697180c2e04b33917e15324e1d35f16121f3c9ba891b11a64d7c584934b0eaa1e7c9ba891b11a64d7c584934b123244244169363167e1d740478093011a0f544e1897d0dd606fc599820b0c9617b43d285bd0dde2bbc2719396a6c314ec2ad535fa6be115c4e186eb25ba2cca9afc09326ea246c469808f26da4d7c558933315de246488488bf26c62cfc2a6852926c24e6e2ee875d0cc2138c2e7939b0dbd4e9e37787a4a6bf4d8c59f808f01264d7c9be8aef0bb64e9623b855aa74705cc3c18588a7431e0c1c2539f8bf218ea9cdc6ef0bda1e929ccc32707c60d929c6c27100714de623b8688a6db049c047808d26f22c249c68aef26da07044be9399140217941ea939b15621d5c9c7539ba6c62cfc3ae808f01264ccc29688d506462474460834b0f12154412f867b08ae1a2c58c536da71a2bbc093808f012620bc415832311a216fc39c939b26d94e763c1817307094e6e415808f271a2bbc04988d126662ac43ab937916124d2c1e9938ea7334e34577812702aa4e04558538da6f22c242ec8127011e02349c685290e8214ec558854f118e20cc0e0897d27270f549c7c7cf0f3d4e369bc8b090bb2049c9c6938f0b9d4e369b18b3f0bda1d749c689310f4a1bbc2ec93930b96270c9cbc6ed0dd62c6459993958cc21b7a9c9c5d5271f270c37584e316654e363088615011e02344168867038225f40d3894901160f549c683c9079a0c048ab80e0a71b0c94198936ca6f70f741e45379a71a2ac4093936f024e4dec9c68ab1271e4e0457786390bda4dd448d882d26f14e462ee84e30b9d4de6047808d26f14e3e9c08aef26c62cfc29485410a9e2b5445f85f9271d4e369bd9363167e4e3429d935f15de234c2f9938f91c218e29c6c127011e02349c6897d038220bc48e9374a71b4dec9b18b3f0eba17a43c5892311ca18e42f685f326ba2bba8a4d1490f154e2e33084730d094e263328038a6f74dec5589363167e1d743c5891b105a4e240a4897ca713049c047808d03814e1e3cb8724a70b1f44392537d8be616f29afc08f012614a429d935ea6f7049c9c08aef26f6238445f855308ae45349b0537b824e4e045779363167e1d74047808d26f64df44be93850a9e154c2958ad5270e1e1c48d882d03814e1e25c859b15114e169b18b3f27071d748da5381811e024c999937f8a5a46168c288d4a6fb177c31b820b26c62cfc3ae83d5034e075c02b878b024e4d8c59f875d1292022c48d8919117e44242a787a90a520f742ea83c9022e0cf426f8038a6f7049c9b18b3f011e023431d85ed0be617e45778ad50a824dd448d882d26f307044be93778bbe4d729bad363231a))) (q (ReplayFast.packedGroup 6 0x2c2a855c89b23ea44c48fb800d02c53d162578f44a123197c34348a39146248a83ac9890422299a823c18f1e6540de178925ca01712dc80546b990ce0d2a35ac6b90e8a1ad27e8c4b1217d3f0e25b90d29f27004424a494980e64312408c07300da25244088f579e623b4625f90c890232524039806f031e20447e88f93205920464a48ed1031e12fc03990071eae12ac1d4851f12923b442d9854b032612ec06a8073004e00fc0848f9320be438c2aa855710223f0c81b81b3036a411c27585cf036140de0388073212200fc09b88130fe648fc8fc9075055642aa408c1bb10213e4e7ab84ab075225240c785b30eae064c06c80d50c5618c42ed923d0a76176c2ad80c7003611dc1ea80ad00e613d42e584e3255e3e367c6903703723e4a7c6c1bb036a3e32957c9750dd2260a92ac7e7228548f63e2879ea3cf1f149b24f579da2252428f818f0aba12fc039806f205e401c0c9803f0212418491e89069ea31d743d24f4989c61b7a790c35f05e2479a768c94900da01cc7a68ed100e23c640378ef50a3a147c25583a901b20354031818f03263b94786810903c23c842ae85b30c5618c42da853b0bb61e842ad8f5723c247dc401880b06ba0d7c453887f1e761ee47a887010e06195414192550a661f6426780451e9213ac7694f5780e201cc0368f1905e60bc47a887b91e753c86036807300de3bd40f0810900e23c6406c80d511320bcc17582f11ea23c8479d87b90c5e16d41e192af1e013b4603680731d0a036406a8093011e3d2478085cb0c5e1f147684f07848252324a4c4b50966147428f83a901b20354038806d298e3cdc74594c51e3e25242ae8f570c5e1f143928ed10f723c1c4868f409eaf12cc25a806d031e3bb4a6294c71eae064ca5f4f5783c216d408492af02c63c1c40b85cb114e3b747ab494980da12cc03884b51e3e531425580d901aa18c42d987c5031e064c77694bf021207849fb89491e821ee4392494980c60d7c17891e129b212244a453f78ef252aa77ed2210f193b7621d84ce9db7079c9fb4ed181aa009c88b81b09d9f3b3c76e8ecd036e3b6a767cecf1da206e477e4ecf837606d476754678fa2519a408c0a1102204daa6cc8990b22250aa6bd4cb1e6153569e28078a9a701cc0368f3109663cdaa68c07300da3bb42598ee4a62b005c0039314a98b01cc037806d1df612cc77a54bf80e601b478984b31e190ea61d883a90f9653121d4c3a901b2035c06a83b1228e52ec20685b1152e534c51f83e30b3a18c485c54b18416065aa4bc62b28930f54a5843a9875a1f341d487910ee6525ca6394d1289252faa69c5b1143551260389449210d53462d88a86a99f010c03c8461111a1fbaa66c52b232d532e25a84bb217953263f68895091d512634990d687331ddc1cc9448a98f01cc0368f5d21de12fc7a654c5875201b43c89497297e3d7625a84b31eb9530e3bb83932941530619392bca62f10cc98b549781b203543ba9496a97b0f8c84654978ee218c284cc28f1036059a1d4c3b10b3a16a42d894bb13fe0ea4a4b8a2e8753527c4ff94bb01aa03642ce86310b62035ca5f83a9081a42e459e94bd0eda122484c54bd952e0f8c51f4b3d94be0f8c59e49ff8ee646421d4c0d5293e03642ce8631297e16a42d887cd28921d243ad8773297a4264a608489160e2abc31c83d111c210a445f822b0316466c4bd83a9026227faa60c7cd0b5216c45388a7b0c720f444708429117e08ac0c5919b12be0ea409889e2a133035406c863100e22b7c5658ad30c72237c88487a50d361a3c84c54bd87ba5304a61848915be52f456554c3967a52f458354c1952e52f453d54bf80e6431aa5ec75b23d31ea48f48934a97701c4037877729730cdc1c354b787c645fca5ac4132967222449b54b18bbe069c0ea54af90ce0d1aa56d3fb293a239aa55c07300e21c3435c54a987a61e7aa53c5df0f3d5296038806f0806528e19b838aa94301c4037832f070d527e1d89146a93b0f7c1b15497943628a451094971439526e03980712933197c35b51478ee2451a92ac76b24aa465aa4bc52b232e18e4a4ad15d11bd524e36982c4a9231fcc44d84b5091e002403c548fa3960592a46c2e512551f563ea8288a2fb079c0f4917ca9170904a44c2f30511521e29092a1a54222d2a42c8931151520e28c84a2a5e71f149795481819a032c3dc8720a8ff1df43de48ad89a21bfc46d88aca8fb02b488bc3d5222d51ee2db819e9e0b0f0c782524f83e20bd4927547980ce07bc90d547781f6071c05654758a8651ce2298750a8e30bac147546f85f2094c1664581823e16040bd53138bba136c98952af83ce043c0da92aea8db0174344546ba6a61e32a34c8c1110908ee11d864aa6a34d44a2e533787a24cdaa33c3d10f3d519638687790f75518e3af8786a8c314e4a2fc7830ea1516e0b987830b36516aa16c7310e6650b2a2ec5e50c954ebe1c893aea8b715042e793970b1151660fc93c8a8af0eb4a24545589c613daa29c65f0d0951463ca84dd09e9513e2f985b888eb119423a8038a89b0f8c20a544ba0f2420c369908aa8931f343c852f7a5ee01e2a23d15d0ad521de3bc8876a88b1bb4594544388764742a20d2b9121150fe2f19434906b20d4462854ca87317a41ec9438a87b17ac27a542381360264a11543b863e1cb2a19c5d92865) (q (ReplayFast.packedGroup 6 0x3b547a98f0f012610ec78080b301e63ca41558f5b1e2a1a4c025824126153c060f0843b0a0a024c084806d1e023ca41558f5b1e2a1a4c025824127f624ac40682f105d604dc79e8f051e493c060f0843b0a0a024c06c80d500da018c1728fc51f42158c4538f591e02133a76ac07100da3c6a073c19300e201b40318ed51e363c3c022808d02120784073908f0ac93c062da862a9dab12ac0c9810900e201b47a98f1b1e1e3b54282843b03c23c040b1881f113e12543498f5a9e0301b42ae85631eb23c041d484770b653c062778f570c8a3c043cf4f3ba9ea1e7a76bcf9b090a3b440c9894902121084038806d00c613ac7e58ed720ee3c6c78781e10376039c79d908f8ffa1fec40c8fa102c6030424194fea0ef252402284851da2064c07594bf03c220449634ed7890a10840368ed69f9701b40468ed79daa12cc76b4fc98b9606c27e3c5890b653f160f080f311313cae038806d1e560b9478f4fa1902e3e844014f0580da06d47824fbf907620dc40c88e71f43121c0b14f9ba9ce12162108949007e3b440c992bf2a0e03b42428f9b00ee12d42588071211e042406c80d50fda205444590e5120e42542ae8483090e13ac31590930b6a133a7cdcf9b01da12dc25a84b1007e042403190e720ee01dc12087ed0fde2054275890721ea120c04987d69f37018c7cd84b5096e0aac8574f9b83c203b408491f905ca1fb48ff881523aa241c24484872661121625a84b7090a3f2425b84b500e2425c12f80ed007e12ac7e2448581da12dc25a803f021201c40318f9b212e121483b4f9b81da12d406c80d500e23e847cd923f0fda20548ea90e5120e4c347e3855d09123efc318948b0f723f2a95ec54b0b653f1603b81bb011a0784076803f0212018c3f687ef0fe63f1440a880f107a0b941788909026a08541ae92bc890b02342425507896a12dc83344858482121491f848327891216120808d01ca48fc3f6881523aa4fec0b18485017a0a22a6cc78d0a5a536295fc635032612d425b80c70036419c95f81b3037602b47e452bf83c203b401f92beaa0b0e6c51a5503873628a2a80c7f9014153fe022808d021207842b280e70ffa1fe440c87d911ce0a040b050e583de3f062b18162884310840398fc1219212fc8624fc183263f02870d0e1097612f487650e1a1c212fc87254fb85561a1aa7bc4bd1d7940be0f690369f8310847e0807320ba01cc25f9060a0570f540ea4fc1a056204421084bf1f822524076803f29f640ba408c635102140be039806f205d40ae7e08421129201cc862806f00e640ac0f0810901da00fc2558077257e1fb43f78635102a203c48381370aba152c1d885b29f8b078408480ed007e018c3f687ef0fe62054473880f107a241c09b82170aba152c31a85f7075216ca7e0c949018e01cc00d81b303763f140568fc09f8b25240d98421097e06ec03994f71f8953f62ee84f4a9f7078495f48c98ec223242b452d390424b4aa7cc06f00da065aa7ac0c7003607340564f018f361e5c063801b28f93b4e038806d056d1086039806d12923cc421081931e1a53d47a5863500da01cc0378ef503c204240b188191076207c46e8e8501aa009c07a82171da606cc0da8f010362178c2da879f0c8a3d34280860aa9eb01b4039806f1dea2524798842103263c340f0810902c6206441d8f4b01ea53d4408c637102153de063801b015915960dd85649e7701142b2c0e7014110864a4806d00e63cc42b2819308413b4e036807300de3bd40f0810900e23c647698217107620e440c8823261a3cec1db928f1e013b4e039806d1da5108603680731e963c3407a806f1dea078431a8e850f9e178c32587250e5a1084a7b8819107653d610b8ed3837653d476954f780da01cc0378ef5021201c478c80d500c62424986835724b63ceaa7ac0c7003653ce0d980aca58f06ec96354f18e96156aa77c5e708ee156ca76c74b0d09159603680731e620ec403680731e963cc40378ef503263c34a7686370aca2c3ca77845729cd53be038807300da3c640378ef51e62035c06a88a30d822c1c1cd83ab27ee1034514835f1e7553b6039806d0aba252409384ab01b203547a683a9102218c431585b3161e14ec2ed87610ab6115c45186c127ee2c1a451c78711461302a75c69305ca03cc44e84950022005ca4654e98bce14e42ad54e780e601b4a738f431e9612e47a754e79e8a3d1c2568f5a9e8b12cc7a254e586be241295fd2bf00ed538e3f68076a9c30b5c05144238f9e192a210c4230841537e45d8524a9bb1f9c3c654db80e601bc3a587450b11534e1ea81b09f87231c437834a9da301b476894d31f863ccaa69ced1096a534a768c073218a01b40398ed11e6153663f3854ca9a3084432054c78a16018c0f785631286497607782e511ce22643f6800500ed411e122892a908b0bac422492d925a487a801c76310ba45b27abc02b00361d5c3aa847e9293400c92e8949208e3d5aa55c1a7066e0f22823c06d0966411aa05d40b0d3952963be94a4a4bb400c039818f1da23f0c8624ed180e612d47685065a0ca12d482f4f5780da063c79b4949a0062524039806d031e3d5a4a4d003031e2522805c91b200f219c8b65003a01601cc0368ee5200612fc803500ba4ba12d480542498492091c3f152af8f0e1f8c48c525d80da534477450e38dd2) (ReplayFast.packedGroup 6 0x5652ad0c5430071567e1858418a46348c43c555978a5a565aacec76907c61e9aacdc22101c1566611481d6ab2f1e2c48d88bf11a6153c999812703320762acac0d909d14d9e2f5891b117e4d9aac9c7cf0e494abe32a875f255d56463bc86baab1f114c2228684ab1b096c1268686a6731d7499c956ea5370c9c94d916cab170f943f0558987c645b48b887a6ab0f11bca2955858a5a1e2c48d8925117e234c444854f266606d420a5583870a56060fe811b036155fe1f18c92aafb1e2ca88c91b10ce22fca88557ba852153a8b1d0fb22c6466aabccbe3172a2f1c1ee8403170a0c9c3b19103283e54ac48d855d11a64f049995577a42a1e32ab8c86922d954aea95878b12362494469888922ee55c2abac21103854dfe9bf956ea1e3180c878557388020e12878c48921e155c65e390fb177d379e2f985f91bcd1ae635c891aaadf14b4a2751618a5a513c3ae9160a6c704c49b1556d8a9a15a42568638aa3317cc3789518aad700e419f95698a8a1d42ab3c77125e53f0e7e18550aacb14b4a2791630a99558e46388890825551e97987c52a8d55863018e2aaabf0f744965065a0ca3c42aaec5f312594d8e108916d26c61062aadc5f3296d55662039548aaaf4424a7a555581ee4672aa9c7930e59554620c92230f1154c62959530aa9f1f2c396554d91a2237aaa5c211280545868b08788aa931f143df95478e7a1e7aaa2c5151e49550e1809350aa8314ac8db553fa36a154a4e1c753138554f6244869caa77195437886d48d9b44243f186cd0f4954e61268688aa6f04c48cd553588b6450aa99c0d7007154c609891b78ec246daa97c06109f154b623884f8aa57367c5f18e3b042204c420a9469a8d2466a805d00b22054846193813124212cb6039806d152e2cb4a94c46f09953fe67f88ffd0f463fe2a93c1f501c1549623d84f8aa471a4c79349e38032278aa90c3030e51547e00c895eaa3b3f0c2a94a71803229c2a8dc131037a45a42a941bd842206f2a8cc21120d5545e3748dbaa75b084432093ad037954563b887beaa27337c3748ce2aa23463c2a7550f923a20baa86c6e91941521e0789486915b142445652b184ea4ac28e9c1e923a549660899258a92303c4a4853f380d24fca9eac0f127a94c1e28c9306924f140c4934f558ec23d52a70c04729c13d1625b8f44a8f707aca3d54558bba5152a30c75728c14fe628693f8aa1703ac05053ed85f64fb29fec1fb27f94f0608793c0a69714c49a552e381d64b8a489c0f512252446079891089af141426b490b80d6242aa44c5df29114b562ed92d49e4313f47904f0584023c12a84c2011f9128061ed8a00aa0f03f44a44565808a15929e8c30727a153d61f1917ea4b7081c92d535d8bbe4d72484c067121123ee07288faa27f0f4489f51bb866246eaa6fc147275d51963e29464a98b080488251558db245528b3c7c322cd52fe34d87d4a913069c2e95471834e17443a783cca663146c18180e0a62b145c2ba932695e74df4579530b8e920f1a3f3c7e7220d4b560d38f2aa58f1e4435986b10a2e15d499382a10d114afe19b8382a46f1d9c3d251f98ee6515a8ddc3d3078d45463bd92d4a1eb4c5414550af8f020e1c84bc74d0d6d424e1a287390a99423e07787d4a0ef1d3c1c35031a39601e27e5c33107a60f2218ac2cf06291f5698a87d49f7f0914a384fa18c3e0e8a7cdc7c70f7d3d5e02e81589eab14ac2b64f53896a43827a0ccb11b5204c45cf4f3d9036059279dc24105e20a1a795c53b0ba13ca633580389e4f1d748dd87a49e4b1f443954f21886a133a78fc40d07a20f3278dc25322a13c5602784b90cfa1182782c5130b9618ba781c66d09c21b7a780c20308193bde125829c9daf08ac1ec87c908513b5627f86930cf6090436388f711ea475445a82890166148a768d237033d252602d80ac908f193c35e92ae90231a6ca4445678bd6076a210c1e31259006600c842100de01b4a628ef68843108400c806f096a12dc81845578bce156a242c7410e7a1622140c52d0a9904be3f587a481cf211c14340198842252476884851f363b5c07384b300e201b478f894908423b442428f9b1dae039c0c994bf09563e6c2ab894908423b442428ed701ce178c27a85af0b2e18d425984ff1eae042403685670ac600640978093011e3d5478186451e7504be07a81e109fe018c94c4019884225240848ed1090a3e6c76b80e709fe12cc2ab85970b5e168c2b3848301ea078431a80630172204440f883f1212085c1408019025e04b41d289e69023108407a863509fe537a2b3c0f503c218d4031894315b2159c0b145578842252476884851f363b5c07384b309fe064c08480630aae15742ce94bf03c203d44088163128e2c3c2b3c8191e42226441d82e5043a1f943c645578842252476884851f363b5c0738193297e25242108ed1090a3e6c76b80e70956204456585630ace15841d485b30842252476884851f363b5c07384b310220ea45878787124a222448d88d30aaa155c4a380f503c213fc0318ed51e564a6276ac94908423b442428f9b1dae039c408894701ea078425984ff0212018c1858ed51e02085ca6f883e9e030bac178806d036a16ec57185d51e820f0c7934ed581ea078427f8fbf23c208741af841281cf12ac0c9810900da018c015801b01ce11fc2a585a30b22)))) (q (q (ReplayFast.packedGroup 6 0x1bac5e78ba32ada2efc2e6965d970a0f8cb0182d90825596e3ae878b124a222449188e5123245744389109123622fc4338b6312a22d745aa956d16b217341b2cb51064e0f8c1b295a88b9b1734a2d556d8a5617e4ab6565996ce1bac5f25657abd61b34a38964d969e1bac5b9547187aa177426d81a728e217443a5874f22820f24344830109d60b340eb959900525162b24c5dd08de5934342868b07aa069ca8dc74d22811b362ee86cd08461f3caf5875528ce06cc26d965501365764b2685af044e06140c9820b2c9204c4a8d96570dd655f46cf5657aafa309aa8dc1312afa595cab896590dd62a34a8d8d50acb32734a8d8c12acaf39f4b25c6eb190559262ee95eb0eaa519cb2585dd0d9a136c21185af2c92593ab2ac1030e5959263e7820b0136064c11b8185044e592467b96538dd62ff2b24d5a90e5a1c9493382fd0e4203844ed9627866e56263c08386aa3703841ff8381060e499c39546cd8bba57ac3aa94672a361b34b2c8c1e8d9b1774af5875528ce594cb2b951b2caa1b34ac485dd0eaa519c2ce81312c56589c375957b1af5589e3758d04ab131bac6cf46cd826217743aa9467184a309c2ce8c1b2c5614ac3b385f92336300445e83270d99546eb2b81312ca657acb24951b2c4e596c3e595890f961bac1ce8d40ab131da41f1916d2b12219c3778883233e1c9ab2dc6eb1ccd589e636859d026258ac6278c0b2af714acabd916caa3704c42ee809b2bb206ccb2682112ae2546cb138131042255c437591870b3a58ac69856278dd659446a8551b8bba596c10881310bba461cb2e83a30332546c22b868b04be589ab2ed62b180d596eb288c12ac935924b2e86eb1cfa16743e582110262596c71e565d990659742ce8c58acbb1f2c10881312cb7466c463959f8e5a2224acf56578bba57ac3aa94672c96594cb27965b2cae08443758cf72c5655fc577859d199d596e5fe8bf5042258ac5f483e315de16745f856598dd6363ab2acda10dd630a2b29d5e101361774aec95eb036659343aa94672c96593cb2996552caf1bac671565581361774aec81b32c9a594c3c282112b521bacb288c92aca71e142ee8bf5042256a45f49651866e5092b27cbff0dd633e2b26c46f09f21a14028874d2a5201ccb21564b97d61bac65256499cd21bac63745cd866e1d5432f90910f0245042e68750a84b1d542d9854128b61e0ca1256438eaa11bc27c86850d161d2c3a28059261d58feafd86e92c7d57eeafe8bd6abd757acafd85dd2c865914b1f83d526ea591e3768c7eac8b39cc5eb83d526e9590eaf595fb0bba1ba4afe83d526ea58921b2d59d06ca0d1c20992132c5f1bdc37a81091f8957aeafd85dd09b65874b1795eb0f9e57dcb1ecb630dda2f5aaf5c5dd2c7a57acb1f564184ce485690a9102ac7f1bb45b1563d9cea2f5c72e875d07aa069c9ae878b0ba238c448c874f0bf244241e483dd234d48261939208ac770c8407056398dd63082b17d61d2bf658bab1bd5f72c6b1ba4afe562f89b61ba42ee95fd2bd7069ca3885d10e9e0f541e48301059a00a4acc94592bd60752afec6eb16bd57de1ea81a72bed56660549598abf75874afe85dd2bc258bcafd81310bba58d43768c8118fe30443e59571041608443258c6aac6b39d47398d470f9655c4b18c20b0422192c72e55fbac621bb4afd56338fa21f2c6cf55fb98fe57ec61256319ce657ec6ca562fac5a1bb4b158c7eac5b39ccb15c7cb073958a678d9620ac4f04c41a5951d10da115c41884f9013a070aafed61d2c461ba4b1481310bba589c3758c77181a57f4ab8820b0422192c63356298dd2589c375839d18e9589e3e596258dd631d2b11d5e12c3958861ca92beac3f1bac633561dac2e586e5fd86ed19d558661058418a4db0c84936439d8eee0e728eed1dd17fd0e761ce8790ac2f1ba4b0ac6eb17ed584e3b887baac232fbc3758cc0ac1f1bbc392560da2da30322e2c3d10b89582e5d886eb16ad5826377872aac0f0c2c394560584ce580e1938344a8e3177c1ea9470a8e71144a3956018f961c92affd0910d6a0a7c39455fd984231d4afdc3d1138557e63c882a50e4d57de2e895f58e821e7aaf9c3dd22b557c63758c42abdf0c2c39655ed87a20cdc1f883c8abd7049cabe55e98f96579e28a8724abcb3974af1c6ed18d5518e35e9462abc304c4abed42d2af955c61f195708ce3114c3385007826257842098d41200e220aaf0c131285a5772aefc131285a5712aeec2112461576e28a872aabb315240d785d0a27f0c9ca1b45c58fa20fd4aa487bf0b8a1d2489f55d788061df43df518fa31e1542aeac211230f17e48c355d38efe1ac2abfd57f19f1574628a8720a59f06c4967530ba6161efa68ecd1d07c637faae7c75d0eca39baae6c01914f548561939214a70304c49c055cb88a2048c12884e8ab770324add5169a2d2466aae4c77b0ea1571e0a4855aab8b1ae43c555c3828200e2ae0c09b088a156401c81a303b143c637890f0a347468c3c655bf81ba1032adec7310f5156ee0d880cd006a13a2adcc63b2b6f17e470f55b584225002ad9ce4b17ae3654aa58e30a6d7179c23c936aab631d7499a55af8f865452ad6c019152128fe00c8a3eab570844ad4c3e327b52a3600c8a8cab4f049c0de55a588f213e2ad1c0df09d14d9e9b3878c96672ccc44155958056) (q (ReplayFast.packedGroup 6 0x107c11d958f09d214549c2958f09d21454b00913b2bfe037406681b3099a579c3e7823d156a41a409895e11caa4dfc733506999b232946718cf1042217cc82f90690d1e41aa55accf92bc239f211dc41f06ca08ec55a52cf806e0b3211dd61b026206cc26695d104764b3a55ac41f06ca586cae896730f0a04c42668ab52c5a1bb40989636ac5b3654b168e5d1a8e59d61089570ace75784b24cc7f0dda39ca967d2cf0dda58de630937f18d5574673a95198dda3202967ce4b26fe397294dc2bf259d2ad62f1929b0845107e55a813103660d94266951904765784ae8958f09d21454b00964b0dd631b49bf8c6284770f443e8809b0bc608eca33842301be0374aa28743083e456c1e381b100660b32ae8c4cd2cde1bac09886e92ba154660d9836522765924b1b958f09d2033406e85152bd2579caff87cf047a592c3758c7b18da318ca8c8c26ac6f592455a83652cde58dc2f184232ce24a6e2f195e926ea13a494d9324ac6f04c437484cd2c6d59c63749624acdf1ba4b34c6eb18ed595607d80acac93578455a56378dd6574662e937f18cd08ee27480230bc64c9411d80aca85748ccae8529b8046499255ac36525362ad2967c199064a0f3294dc7d11c77585c6f7d58f2bce13a24c1c1b113052ad61b281b322761bacb0b8bff17d62fccac784e9019a037428a95e72bfe1f3c8ee8bf5047a08442f9906a93074b3c1e5494f8ac63dea2e2d42b0aa50ede2fc87a486cb026c26f84db0bba57641b287c528ca575c2e295f726ae1bbc4a7898325361d54b24879f1f420edc55a8d6f1c2634946d68def0eda0c9c71d96371c3138ee36096692c610edeb2f87c528ca575c71d939701361bac1db5637aa2a4e2439683dd04be0c2ca6043b794e21f143aa879f28ca2d5c6228c3d185619543b684892c623124a8a93890e5a0edc9f68f5723e2192c7c68fe304223102b18c4890d8258c294dc94f100d38ee3758c04930758444a7c3650bba4d5c37787c52bee575ca3295d909be026c94d87552c921e7c7d0894f2caa38ec5df898317ba2e145d184892c6e59bc5f15637864e1b04b1b9669aaee193412f86869c771f143aa879f1f42575cb3481312bc23544abd8e3aacab1f14aeb9465196a333c5028c9319e214ac24496552cdf451cb369388acab33dc8d496371236193445f93a8932f115c342494f932e17743e287550f3e3e84afb95d728ca576426f809b2caa1bac4a7566d85561cb2b18d6310f1559ae4758918929f253c5b08b5116b219543b683270a561f8c432960304be4e22b2ac5dd0f8a1d543cf8fa12bae59a43759654acd304c43e287550f3e54541db85d10e961a1c342825f08ae5472b2ac1312caa45b4436886f118a24948cd910318ad5956098957d1825265e2ee87c50eaa1e7c7d093570e2a1bbc26d809b0dd61f14aeb9465132e2fe45f48bed17e21954244963717fa545420395eb01c158de3b691030d8258c649088f10d393e863bd8fa1076e1efa94dc5dd06ca1f14afb929b2c7a17743e29636a693082c9a4529b86ca58742e296550bba1f14aeb96312cd254549ba83b70ba214a409894650dda31e4608864f0eda4a6ab34c1310dda55f463f5631826217743e295d72bc236546a38e7322da545443383dd110658c420a56558bba1f14b2a951526ea0edc2e885292cd158e63749638acd31f14aeb946502621ba4375960dac1a31c460688650caa5996193876d0fc559563749650a6af1f1443d87bb0e8e1cf49ab5651abc25892b05c6ed17f557ae190872c86cb0d94b2895eb28e2582ab28c3650bba576426d809b2bd65924b2887cf08465954113809b14e248cc070553d8caa1bc4a9e565186ca1774af5875528ce026caec96492ca25984b0884df01365994702821114e24e2412f87cb0e5a0c2c20c888310ce580cb158d24accb58443759664accf1bac70d56658136137c620821113564e2412f87cb0e5a0c2c20c888310ce580cb158c04aca31774af5875528ce0d94b2896619ade597e3758c18aca31774af5836501365764b24965f2cc25944b31c6eb1c3159462ee809b2bb25924b3086eb1c0a0844ad496511a494e26345868708f64e228cfc3dd233d59866248c41042256a4b288c04acbf386cb2ec6eb1895596e6b596598dda3062af5c365100f201caf586ed1c1957ae375880798861b363748c4686cb57aca38809b0bba5764b2486cd0eaa519c26d83650f9e108c10596550b2e16bc0c98185044e59644035233a4661cb2b2cc09b2cb21cb4392965b05fa0384ad695a912b1596e396872524ce0bf4b138720acb32f9c5e096578ec2567e3c5959f12490d96af594710bba1b343aa9467100e57aca3886cd06ca595cb2c5235a46a1cb2b2bc5dd28e2026caec96490b3a58acb2b8b5d0dd62f3ab2bc5cd2cae1bac5df9425170955b647288cf118a1d9cab6565796b22d44a12c7670bf253d44988933126a22fc46688e52ad917365aa86eb17450d96b2b95eb28e2026c2ee95d92c921b34b2c85dd06ca2f8c1ddc6eb16c90d963ae878b12362464491892510ce22fc8ae88e5111217341b286eb179e2e8cab68bbf07460eeca12965c86cb1d743c589251112248c472891922ba21c4884891b117e219c5b1895116ba2d54ab68b5907460eeca1283648b9b1d743c589251112248c472891922ba246c45f88672cb6) (ReplayFast.packedGroup 6 0x176c96a85d10b4e546423b94530ab6049c0cc8757132a073c7d091dd1c362d845aa8b670caa1d7c37896310b222d628eec7c5269a1efa7d0c7450eb64de435cc78b04be1ae20e7c423039e447a70dc6eb1c361d743c5891b105a219c0de916d068e31a46188c0b0e6e1bc4a2d9631189d386e61d8c6f18fa06f4a8791a8932b1bac11d847728a614ec2ed855b024e4b542e885a703321d5c5fc8b4f17da19543af91a90d82265449087c526ae23c43cf86ef0d3a3e842448bf0932b1bac5ff899517f247748d4891b1c3620b45fa81c1013a447a70dc75d0422246c48c8923105a4424472933d037a3d443d38641008a386aa8cc6e92a325892aa3c77f0ea1546611d96172a3208ec96a9634aa8b0a4c335825caa33169cb1c853b0bb617440cc87570dd21bac4dd8c332a3231dc86f85a318cd54663e2946526ae1e7c63886ef1f4219543af963118a1437e108875d0f16246c4918925105a239444481bd267a18ec3209177025a386e28085ff01d6562a43dc30b24611fae108944c86cb176c29d806100ba156a11dc36504761fac43d8e1b2bd2386270dc36510f6563c274951904761fac1b2887b2616384c3af958f09d2145406e80df1bf644ec2668d6f1bde1e5c3e787c51c0a386c2f995451a4a10341f1892d21b61a3c86f5545866e54e699a952b8be62354499937d26f7469c0cc937a90f708ec3f58e0d0dda311a3f5c3650fd657a443d5519863e5512a7fd5390599507e2988c3c8fd71fac3e283651bde21ea932c7c52bce49923f2c7e50f111fae1b2887b0fd61f3c6f747eb86ca08ec43d930b0fd61bac624530ba276197caff86850a2a11a427447eba61608ec1b286eb0eba31046228c3f0be61facb16530b84765972967c6ef240b0c2c395487b8dd221ea8d5d14b243d401e19b83ce9cf70f8ca604c5f8136037c06e84d90072103419f83c690f757c411dc36504761f146f7823b0f8a0d94aca809b10f65454ab38405080e53fc070487b84761f141b28c5f047646ac73d887b1c8b4814612487b86ca08ec8d5961b2a32591c1b2823b1cf646ac3e295d72c3644ec967879d0f3217ac43d877b0f7e4bcc1ee84e908a251d42c4832502b655f4a0f8131170921ee3e295d728ca133443d84e924ca00dc38a82cd26160f74aac952b1c8a56145e7487b8f8a133428a92f32bb621ec3ad830b200d4b3e1b2823b1cf646ac3e2961b2b2a1334aa384e924ca00dc2228715059a4b3caa4877b0f7e55f40989579179d5526a3295492ab31d7c3b08e36aa935464aca954709d211149328715006e0b3496780230f8a133427c80ad2b7655241ee87bf0e920f3aaa4d52b2bc5551e3e295d7099a145497995db2a8e21ec3ad877b06160f54803c3dd2a56401c5e75519a8ca565404d84cd1c9639cc73695e10ebe2f5c1ea85eb2b2e5524aac9547015210140704e7b86ca39ea9c6d5e1172146ae8d5836504761f146f751ab84761f14aeb946523561d4c88b859d271a585aa7fc3212a9d4e3637495fd0dd604c4628852b2c1946aeb0b8365047646acaca84e9006e11149328715059a4b3c37496512bf94b3e3e283d5222e17ac98587432ab235449ee526589d2111401b87c52b2a026c43d87bb080a101c3a4873d059a038488b95bb0e560f3407e879d09f146ae3e295e69cf71f141e883f50f824c2c28a8715259e13a26a8c5eb23550afe03494fe847735441b295e9057e35443e587530476445cb1e4d519aa20d949324d8f845a51726a8c2bf04760d94a8c958f09d21454392913b2a32563c27485152bfe037caca809b099a1e543cb87d11cf659149c6852d1b1e399cb198e792ade17cc3b288d511ae230449a94f50f5235441ee8337078e153416684572a731994a9c4d8f8eba58dc6c7872906161e2c04d84cd1236249446988892666104c0cc95f2ac6f133499c538d99b239546c3875d2afa1e2c093892511121ca41858419041607540ed81a301564e349c44e7b8136133472b8cf91cfa2f9473d8da10ebe55f43c58127123624944698889266606640ea934922b5546626695192ba258dcb2495e50eba55bc2f988d7126a59ceb0787a4ac6f31843768e4aaa3358dca8c966f2bc61bb499c8c7eacdf1bb46305645979e2f1c99c8be2ac6f1e547258e752c8a4ce472e554388b6153215fc2bf04760d94aa195e9ab1e57a427455438f961d4c88b9634857f0d9415f92658f9e317e2f184232bce565404d84e9264a008c07d926528fa51dc0568743079a550c1e44ab580c211fa15fc23b06ca133455a8755057e519c2f58c5f07764a6c99c86eb16b94a6e3758b5a98bf1bac5b342bfa276563c27485152bfe579c3cb9637099a0afc8348c5f23431bac6364c5faade17cc46b89352c5a2cfe3758c7a857f133415f8b3f0dd61d7463491a10caa14b446988fd121e4ccc94d953a967f1bac62d42bfa6721bac3ae8c1d18be1954378878b1236246447e91090daa56743d382bf18120f7459f564b8dd62fcab1bd58f09d2579c3cb879522761454aff80df2c9e592cb1b852d013613343758c7d18522d9c32a875f2afa1e2c093891b11a6243c99983430332456c0ea83dd04164f8ab1bc6eb18c958b637887650f4941ae193890f23412ad61b284cd2cde41ac55a537f8dd6309a835d67126721ba4b0f50698dd6318a55ac6e9083f1bac62e423b86ca))) (q (ReplayFast.packedGroup 6 0x18c2afed5f319ba17bc66955f38bf217cc66343bb8b220eeaaf8c62f29b5572e24b86b4a95f035c16643bb8c5217a41ea94af077604b49bc833104e609ec0aa91412b96156aaf4c3c907960264add55e5812e02641e555db8a725722ae3c3d52b7600e40d19402ab83033431555bb867a0cfc01c55b7812e02540ec553387960f2404c87492a6556ce1fa8428ab4b0bdc16655338f920fd48ad83cb06061ef2a03c1a707aa53b426f87ad0f66501ca99915aab470cdc201877d2aa20e2a8aac3c722aa1d42acbc7c907ea1efaac5c5772b0a500c3a68684ab0b1d5419e86650ea108be117842aaaf31e0414b865f0d65464e29487392325559e2fc8d74a95f17a41ea84f70d0a1a2c3a5874d295e4502a5ad4b50f4d555e1f89620a46f180c91b551b8d0a546c345554b8c063d42a9cc6b70d6654ae28c84a0aa33036c103915aa9db1d5488b53ad8bf23c9a8c9d1930ab50eee3a583baa6af0fc499b87832c51477609390df84160752832c33708060f2273ec8830831391602884ca9bdf219c16c96029b4315a462fc8cd11a926563e1961288a71d743b18d528777179c23b855b2b2a1d343328453280613a408a80dd29da06c21d9d1a30695070602b80ac825b08ec2d181c1039e08ec09691a10bce1d5c26683bb0f8a445c3cf83b3132a57921d9c7c50ef64bcc1d943bb8382073c11d812d0b520eecae89649234257943ae8e450f16248c4728c5f0dda31845a28b6298bf392c5eb8b458be646224cad5b30dda30946308b632a9631521ddd5d10b5259241ea91a1099a57943ae83bb0dda309463085f30f16246448e91092a5653d419b8c1087771d747258d95077617cc19b878b1a8e555c48c43bb8eba54e472541c1825a37bc3e2812d047611dc8d083bb2a32317a096c23b0b4604b42d4823a825b08ec2ed853b0ba206b496a81cf0eae026c26d91a10b4e2a340e087c528ca575c9ab91dd0dde1c543ad877b01c226540968ceb19ee32d46788ccf0c9e58c2096c53b0bb617440cc96492bca1e2c48d8923124a20b443388e511122d14722963d025a20b40718211267a45dc31d84190c820b9c0f8850105b6271c3f04b45868e0c9c68281bd170926563a2844188ee1a120e0c1cf047646842ed92d50b4e2a3426d84df2bb2026cabc95e5038211e401c961b047e115c2ed853b0ba2066426684412c923914b1e875d04221e2c48d8925105a222499e841905b6271c86f44419b4239f473a8be5168e2d146f182110d861e3448d89211246249441688e5111206f499e863b0c8245dc20c8129025a03ac0f8850105ce200c2c887d71c7a194429984830881070611d81cf25aa176caec853b0ba2026c26f84db2af257948d085a7151a156c27c8057007216440c6818b031e44b40e08cf9194a2dcc65a8ccf042217e483241c1867a14ec2ed855b09f2015c04e8127234206643ab93ad2ace19ac3a8875b132a0704417891d0f1659229d6cda117ca378c10893ad29963c2aabcc53b0bb611dca29855b09f2015cab3c0ad019603f43908728aab31bb4612499597ae2d8c4ca8be2a4cb0c6415950f18be656da0e7c23b0b52073a71dc3e32425107e15386b4839f073c20f8e3b0f8a37bcb384e3b9c7608ec20f81cf24ca1ba4878530b9a7236241f18e58a1e3073c11d853d09d2145429c853f0e9e107c878930b2c4943c611d81cf083e179caca913b01365894b2186eb18c6320c63d8c5721e230e2932d2652ce155262f994f4a4cb317c19e9264a6ff1e043358750a4cb0f542f3847726fe156c27c81c9079938ee3748e3a9c5b180c2f98e2c9c7708ec8d0841f039e0eecb12441f883e073c93287c51c754996932823b083e5522aa8cf1b078d5526b0b84772a33199434252658476107c0e7926518be585aa87c5e701565692a76c5e701364dac01c844509f252be0e4855aa8070f341e483010599317e1ea91a10bce565423b958f26fe500c27c84e9066e02ac62f540387aa179c23b958f26fe13e427483cd0156068c12852658476468420f81cf0776585a20fc23b083e46863ab85e728cd26563ae82672b89107e374823b039e168c4ca8757083e1f1488b8def2c69107e0e7899528060f5411d85e72b2a1334a5791a129da11e42759265067a107cb0f54ff8b2236daa76c3d50bce1334b0f95c70e9e107e8c6891d2a56107a8d0c75d0bce11dc9bf91a109f152beb3485e708ee4c2c9bf84f923421d7c3758c7ca34353b48d0540384760eecb1a537fab1e568ca7f534d866e5182932c3d52b8146861ea855b024e07243c583cd12360c94a5749958dd2073c4ca4fa1842255424e6c6031c51265611d85e70eae13342d189950f8a37bc3cf86eb2c72317463382112806499462885150ef60ece27487bf076651d24cac23b0366168c1dd96690eba1bacb1c8c5d18ce08442f98983a4421e2a1ddc5e71bde11dcac7879709f213a406f80cd01ba53fc056801f1305073e11d87570bb6519c4ca965304762654a8c92d526fe0eec2ed84770a76156c0e7812709be17440cc95d90eae026c8d081bd042220bc419832311d245b431d86eb1826273419b84f900ae00e42c8866518ae1d442fc877d1905386e33282710d0d2656a8c823b08ee514c29d85db0ab6049c96a85d10b4e0664375899516a6305c61191a9123620b40e0809d09f12656375823b0a76) (q (ReplayFast.packedGroup 6 0x33ac58e8b211c9617c46a395a32d3917c6296957d025604cc3b19103064e41ac48d892510ce22fc46988890bd6580c14082d904c210e420c84132c321f64109820d07be06648fb85f1230137be1ea81a70bbe57c483286eb19d638c46a3876122060c9c48d8def2c315ace3758d94ad63310c3758e0cad4b100c3be96a4ad5f55dcb4382732d5b31d43758e72ad570d4cb50c12723355a6e9128520aaef5a6caf883d50d9a5a04b5486ed2aee5aacb50852d0dd221dc63c95a30c9e41ac608557788065aacb50852d0dd219d6608832720d619dc33a9576ad571ba45fd56998f8a5a62b53c6ed2d4d5aa637696872d4f1ba463f56a5871e4afa835c76320d55a8e37696a18dd23182b4fc3f507aa1df41cb92bead3b0f5483281a72d255a6e36696812d0e1bb4374862317f631fc62a96930ec214ac608878b064e246c433890f0cee580ab4cc70d0e495a5e201877d07364afab4ac3210e515a4e3e283d508061df483295d70f7a0684b45c7130c55188e3e291170e86188a366c6ed0d99188e0d385df0c460f54b109141079a0f24a018f1b080e096cacc82c6ad031d64b39c7c5222d08be38a831b045e038262fc53118be16eab0fd61f1cb9578e37495e2aaa30f74b3452bf866e554495f56698ece14c430193d90f51159e0558566a4a3026c92854c38bbe069c1ea84df298656eaae8c6e92ba1584e5fb86eb19d5571eb348e74ab2b06640ea558d8bda2b5656a87a8aacf0cfca015179a2f20a028e1c5f323855496a7a91712c05546e2f99566a80b5014a0155158bbe069c1ea93770baa5464b2454c3828a02ac0ec533b97fe2a245f8530f88b60a02963c7c322ce146ca8a46238c46136c2e94c5f98be15aa940c5130c5548be28a947309d145460399280a2735a4c8c043a7874e451a88cc5ef0c752cce2958b32a21b1cb415684ca8f674bf4254427387aa09cc2ef87b304e6069c1ea8331280600a488c4de3819a18c23d9d3750f65371e886878a84e70f54a92827296831d8499d427b87ea46ec13d82cc93ef197c963427b81be0c0c13d47c18a3618aa1ddc57f0d6d09ee3e491510c561f02139c3bb04e61e143d985eb08de09ea4eac3a514010e4e498967284e70eecb45827328e20e4c3d98b0f22310e4ea76846f07aa1f34a8d8685012e1994331839313ed09ce13994ed0f9a1ecc198913884e70eecb4585eb08de51c413987b304f713c4aca827a84e70f54a8d86850d16025c0d181a10cc64c3cae382732bfa0ea213dc3d50662588413d95c72d021a1434381a3245d26c62a1875087770eecb4387b313622c2c88c49b187765a1c3d991190dd626da1ddc9b12d0e1ecc1dd8a71223126c6b4387b313622754ac68dc693ab2754ac68de293ab539c5a0911893635a1c3d989d50dd626c488c49d5a9861bac4ea9118ab1b006488cc3d50662584c0d1827b2c42571c342868708d24462a61d4e70dd6530c61c54e78be61d7499a88d5126650648d3819907ba3f2aa61c5f307aa0cc413d96212c260664a0c88d511a6230447082810c72115c25d868529ce571aa57cbed0dd632d21c9d58d07aa0cc48dd83cd03fe068c139912f27120e4c01494ae84e709cc88c94c3295f0f541989621007252bc06b840d237509ee0a8827b06a55a2e1a0968aad2723544608280ace71d9c2fc9672ad23016c0ec568f87621e42b46c4750d095a2eb4387b2a7570f349d583c8ad131d946dc524183264902b43c3d50bd64dd2a99c3f52a655a16206915aac331e2ca1b8925024e2224b0c81d4ad071504a9c50df8332437ab40d6132a360cf419f8474acff1c4c392565d8efe5972ad1c1732b4559f61cd91acacf70934ad256798fa6223c23056778932574ab38c5ed0f7d597624c86b6aca71decacb4ed787563b5ab23c7632c8d59462f69464ac8f46d414047dd8336209c3ee514ba2961e2ab22c055056d584eb0991410d0d50662969418ac6709e434555c78cca198cae355f18c3e4d723d9c7b307aa54962f591e6a9b711bc34247b38bd61d54a3387b2a8e317ac0559524a8db21c413f9407864e1d8c1b1530f834606840d380970cca198c12895f12b8d1ece3d985eb07aa4c3c234847b280e51c4b09868722821d3c3a494db08f611a4a3656138e9a1994a0154db87aa15042ea84eb03b2062c0eb547187aa0f241e58025067a52baa36c5eb0eaa1d44ac2833f077e094427484f5012a56ec06a80d72599501e3d9930f08f611bc2348097034e06840d1940728da09c4b2395c6a8db4e24a6d8686a80f025c31780d92c660942987c3d52a3617ac1dd930f1e0a13c2987c1a3012e17ac3aa823b09ee02ac342868b0e961d343a294db261d1ecea7685eb07aa584c0d394712c8a1ecc1e483cb0e9e1d3419f80990baa501c055847b28da0762b22c3d52c26069c1dd94712a3217ac31896452ca154660679518aca3136c2785471a8e25222b24c5130c61591e54680190dd6269ab09c3bb2c26591623785b2804b025c01295e8ab1b5634a575643ab760f1a163c02904ba0b1c07054afa95e571ab1ec4a10d6958ce1389388ac5302a40705621812e00bca0156138bd60f548f385eb077618a411d84f0ac1b1d743b1875f1a9d0eee23b83ba93ef27dc4fa95c687770f542f491e70775562e31c954d0b790eee2f483d5077614eca1392d5034e1754a8c85132b16) (ReplayFast.packedGroup 6 0x1e922f8c0cd0c65114e1ea840703420f22163c4050e2a1ef213dc5ed04e71f1c2f2935b0f7508be296941e82ab114c139961f04e65a1c22986531ce608bc3ab85e902aa392c13d83371a8e1d8c3c5967328ce246473a87dd1b2909ee13984530ca608bc13d85911c6109ee13984530ca608bc0aa8e4b2d0e39cc1ea87610bde14c413d960b1ce909ee4ea822e82ab17a4139968708a6194c73983d50a76069c2ea96b502aa33ac32896af25a908be139968708a6194c73983d5045e383473a875d11f209ec6a38337058e392c2969624858f0cdc8a9427b84e65a1c22986531ce608bc73a8e0d18e62c7459083d50be223e4139968708a6194c739822f1cea1d747068c7316460f540d385df26ba17b413d8ceb242a0c9c16c878b2c321b441638d9484f70cc413d48f984e65a1c22986531ce608bc73a875d1c1a0f54718852b0bf223e419b89bd2c16392a4dec8f9066e194c22982731c1a38c4295822f1cea5a1c73983d5034e177c1e483dd15de47748db48f984e65a1c22986531ce608bc73a8e0d18e62c7459083d51a8e23e42f8ce4b29ce33ac2f896931b2923e6329845304e608bc73a8e0d2d0e39cc2ef95150e821d3c13d94672d011b463a785df034e17541ea891922121ea41ee8def22b5194e32986d10e860e32368c6d10eae566432946d18ca646ec9ab865323760b1c11788f908a609cc368827308a623e4117865323760b1caf1465391f2114c1398c252a920cc419b8653137a1644368c6eb2c2e310c6068c7718ba14b436849bd866e0cc43a793390bd21bac4de89c126d60524b4295baa67358543758c43181a31dc6288c5d0a561b4699c86d120d55526aa485912a92309447c845304e60f54b5286eb188631dc62e852d0eba58962f9960aabc71bac6218c7729ce3172aa4cc2511f2114c13983d523764b543758c7718a231748e1875d2ca146ee61288f908a609cc1ea91bb0dd6310c63b8c5118ba14ac3ae91c32c1546ee1398453184a0f540d385df07920f743758c4318ee314454491dd15dd309611789d58eae59ca47cc27308a65a1cb1246538e9e5adca8a445388a6578a22ecd372c823182229c9d50dd21174b5d96a90ca217a419b874304e6194ca3384530f165744376891918c2309460887dda2125522329c9d50e8659ca328c5e9066e0c943a783d5034e1754b5a8127286e1d843b184532be234c222ec9d5066e23e4374822f08a606ccb5d91bb0dda318464089c9138e311c608852d0be641ac3c586510ca6246c48c88bf11a64424140854f2832469c22e812b0fb946ee4ea91bb0e86177ca3351bbad76275419b88f90dd208bc229832523761e2c48d8867117e1b341a296a30cfe0a023eec1e90fb95aee4ea833127b95ae63768beead6f16448dd56b58bd2156c27581d8ab471dfc3a88f298cd23ca2abbc46d09e14b5696a95770c3e568ab57c2c72aed4dfe9bf8038ab471d5c1ea853b034e55dca0287832b4527564ea95e2ad57069c1e456a5a2a6568ab4fc603189d5a76301937aad0b119c2ad567da43215aa4eac9d511f21ba4b42967cad2708aca615685ad0a17cc3ae83d50f164dec29685910d995a162f9875d07aa1bb462a96518a62582e9bd878aab8b14b49bdc91b1232234c884937b0b7556c607a919ca87322fc1c953dd8dd2582a4eac9d527ba0b1cb5153dd93aa50e49ee55998bd2519aa23c39524154f764ea93dd2d45482e3e8920aa7c7484cad88932a7bb177c11795150e82519a4eac9d52d0a5a8c8a9c3d5034e4d742ef83c92806188430e83ff005256649ee49d5acfa2754b5188f90eba0f540d385df07920f7437686e918aa30942fc91530cf624b28a9d3e323ba57124eac9d52ca2454a99dd4471231454e8a989d52c421e844ea83d5034e177c1e483dd0dda2fc45f78aef23ba4cea8a9d68513aa0f548a995772d2e3372b42d67d0f425a14ad196a2ad0b5a14abb96a2ad0b59f43d089d52d025a8aad1c3d5034e568c9ae568187aa069c2ef93ab2a3208ec2e9567da2a61d5c13996732ba15946abb96218dda2fca163c3d52c42069c8a09403079a3c6c1635577834e55daad1c621275555de1ea83c90eae14ec96a95150f6e5012a99c26f04ea00e213dc75d07aa069c1e4914107ba0d4c093878b1236246445f91090a9e09ec8d35153845e09ccae848f9ad0e09ccb5496ac87e70c9c3b488f8858f0f540d383cd04b60f241f9935d0c3a454c16354c38756471a8ddc5df034e08bc1ea874f066e54549bb85d5282e1884b428def81ae530a58fc7832cf90e363e8911684f717b42949376845f09ccabb961f2d5e55dc13983d51bde54cc1fa81a70342568c13d838d045e21dc6398c5d181a2fdc63883bb8a5a1954835438dad3e37ba117c3d52a66068404b83f50f921bacb398b1f0e7a1ef4389822e84f70fd43e48759066246ec13d8f1b049a096c8978353071a049cb2888c512461e2c3ad87610ebe1d8cacb87bd22aa35141dd8d2caca3153c8cd85290a5a572470f55a384e655dcb584defad5e55dc13983d52d6237bc639968117ee188c62e852d2ca23034ad19692aca3440c835891b0caa1b444698c712ca216e2b40c27307aa5a9419883d5181a440c48d88bf2d023174296854f024e0e941a7568186620f540d395f122825aac6284defad5e09ccabb96b107aa5a04b598def0dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x405c514941d13ea0c9c8fd8267136d5076038806d27330e9415c827716021bb44db50afae322c3c038806d0d7a2c0485789f504ee0e9415c50afa02e28a4b8c8b0f0d8229ec35e8b01154615743b083270f16246c48c88bf2e2619343f14aa38a56169c551501787363bec21f807100de0e041ee806d05760c2c2ae89b7202e1bb4580501794a65734ab197129df701c40378ae38e9a1d141c3443f80e201b418f82ba86b35c6458787610f1624648ae8871087e006453d941d0b4e2a8c2958f550ad61a4c2f68b07128e28a41ac83ab074a294c4fa939928ca2c521acc43f283a5c6458787610f1624648ae801914f6169c5518f550d262c1c4a38a2900e201cc35a86ef0a5615ac28585ed018e01bc036801b1de60d643a38779162a371c30182f115c61f549bb80ad01ca3e0a1acc07100e61ad437791090d6e19343f1835927ee1e9c58a494780e601c4037839b215d10fe00c8a7b283a5c64587876100de1e1c48c915d0b4e2a8c2958f55087e540c812443f9df6006453d85a715465c6458787871232251c0378063204a0e940c9818f049227d480b8fd520d603b401f812b087e535277dc06f00da3beab8dcdc716295076038806f20325c64587876107360e9451489f5064e50741b357198b625732b8bc56324dd5c563e2947eae272b2cb88c68508ae11cc8a18aa2a9e353c4344570f88ae132ab86c3031e77502416647df84821f7c79d549189fe5242ad9c7c92b650b1e3e282c68ceb0f5c33a51538bbe454aabbc5e72aed538607494e0a4a3177c92856c587a65b129adc7c526b5478603391e0a2fb077c8be50ab80ce42aa4fbc77313ed477e34d91df10215c2e0f096c0ae1312ec02180789097212c3f98077000e0a22937d491096a44c44838015000a49ba76dc08f1db539f6029918a85b70b6c16e8e7cadfb1f1c2ec96fcae0f1ad4359866909411c7e3bc871f0f795c163428e1b08e95c0e30d864aae03178c3255353a6a61e229acc71326b15bfe21383fd85fa4fa21fdc3fd07f60382b7ec6130c9556ce1e895b2a46b48d439256fb8be645fa0ecc7550c220762b7cc095013613dab7bc09701361752b7ac38505420e2ab66d5e32c2d574e0b58386a707127c38795d2a59b0c643888728a50b1d1c3a48124965b11ecb19438d86321c2c39441d98bd60554330868508ee076427181a7250a16ca0ecc1550eaa0e34330868508f611a4012847708ae386c33981d92b5a006459693832d990766234847b07aa17acb7195bb007204e40d183cd03b2075405484eb28b21c249ca402587aa025c04c80cf01a24b3401256e1ab7600e409c81a30a8a5b82b79c781052e54e2b78c66308d61a1223ec47d2c652a363758a8caddf0e0414f86872ddb1d343a28384add7064c0c882b8add3208c3f756e78d561d422a8c52d0aa15b963c086b6ad4756ec2f491012d4600e2acdce2d2b36391ab71c039034657a22a1c54308a95b860b68124adbf0cdc8d649b18f0626c293ec13924f95b7665e828119a94eee19793baadb70a0460e56d988d614f42ad56d78e0a1b82ab4c77f2ad15b5604b809907995b4eb058728ad87026cb6156d1840e0f22b67d5e328bd5b365388019050229dab41c7472d0546ee35a91bb225949460d29250a8bf1504a2f563da37658f2b65d2870ba55b26b058726ad8f0184342550b8092542ab62c331069d5b0e2228038a2931d748a4487d8e0221fc43e56c18212058a434c869068917c606485f082f305e41c356bfac921752b5ec3090e415aee28b84a2ad6f1da49cc56b58ac63b6ab57c32f28bd5aa626f84f0ad4b520c3944853ac06214c9cc56a382820f540d18125030a0752a0dc75d28364632b4bc1a1080208840b78208ad271e04af18750ad0300fc03c5651823e1d4287bd0ef1eba43dab12c4b3097e3cc2b0cc5710aee093ab0bc7832ad104fe09f8038ac2b0a0462d433386660cd401c55e38672578ab05c0cb019a1c8296ac54125a957de6378c650bde3162af1c33b0071574677d85631e9d371e3ae8dc6825f1d74097525d80d24972854c7310a9941668438f352152408c4829058ab3717e47124de99bce37a2accc16b0701552658a8afd0bde2b7aa8cc7830a8a0cec3a855158a62180c8cb545d8bca4e3aa0fc5ed1e4d46b63c191aca7b34e8c2d94de99bd2180c6fa4d919b1217cc6c8535790ea24ca99cc11702321d42981c2292b354b562ef85cea4a315242e851dd8a6216fa26cc4d92249471e27a84d9a64a136489551bb8efe1aca8dbd3b503a9456e00c89a6a2a7069c2ea445d88ba39d63ab86189ce7032c064840c9bdf097c1594d9585220e1a630c4430949309628a9250963b17943ab9392846708cc4eac3d5298519d61cf91c688bb11743a1861982aa18463e7911688bb1174b5486e90d9a18440aa87cf07aa57443ae86ed18c214b43c5937b045a1862311c20b0c3317b4a2e445dad52188c30c89d5163a1ba422e852d0dda19d45fd445d88ba336258ec9d52d5218643748cc1188e590469249d587aa5a5a4dec40310ed18660aa87cf07aa17949814405a8ca1c3443b86190e521014b1d434daa660d3247cc3e308251f76296852b1ae91b461ea81a12a31194e3b3967d0f4918460aa87cf07aa069c3088029280518462f283d5034e57dc1e483cd22ae184430a93c88ca31d9c301853127b2) (q (ReplayFast.packedGroup 6 0x1f24f7d37720e927760f995ad0b4e10fc0f98a0b0e8e2ae41ac8193031e4ddc0399075131204c47f1495f86b217bc57b85ed00e6257c9bb9075223a414a4afc07100de158c80c8693204925561ac855d0ee2251600c89398b622c02409c35914ce0ea43b8877514da17e452441f3887e204c4ee81f306b21d6c3a29723149217e4536877d142e28fc90a825f0f16246c45f92151486450c22b867f0d122962409c1f306b21d6c3a2881300321e2c48d8867117e24e44aa895f128a17bc4db96032a92097c54d828108ae19fc3448ace928b24e40f98359102600644af8b070ef225543ad878b124a222448d88bf10ce1d14039806f00da018c5638a2515da29dc4a285fb0bee580c12f85a7153e450c22b89ef042641641ef88e70fda01fcae886890d7a2b9a4f7c07100da5c6420c495f94be166c52949558f061df4583493986b200640f985ed0e8e27bc108893914c6166c56b493986b207cc2fc85f710261d6c3a385ed13de07941098211202e0c9ca1b878b1236219cb01804b04be20b449c8925111222fc00c874500e601bc036806312aa263c4af87790b4e25ec4b1914308ae41641ef88e70fda01e4ae886890d7a25d282cc25f00e201b4b8e501786b21d1c2f68019202e17e482c937712b141663a3877d2a45405e3a39017136f26dc51049ef93de07ca80bc78314c52b5e9bb895e94c74ddc4b44a5f8ef65c7a527c25f056d27be3ad83590f16249444484191246239432080f700c6105417381f10a021d1c2f6891b105a24e400c919c92ab1d1c2f6937692734cfc49c481383e617b41ac875b0e8e018c49d881313c6276c2559103124624944728889149e28443bd89eb0bf617bc2fb89ef14be0f7c9bb895504221904aaa923094bf4ddc8bb8954949f0d642fc859b13d5204e3c1877d202e27aa0f9c359087e1d6c3a280d901aa1e2c48d891911a6442456b855d03e61e043be86311026297c536962d025e298c37786df099a43ec2718a4e90270d5c3ad878b124a2224038806f00da204c20a841304160c2c82c8371211a3cfc4829028902701c403783dd07360e020f9c0d915ae157406a81f30ef218c41ac875b0f16248c472970f231200643a487471026286c51d89590b4e287429583d526ee4dec5124813ae1e07cc3bc875b0f162b5c48c9109123622fc00c807300da53d454b85a727322b020f9c3590eb61e2c49188e52e1e462456b855d12324574438891b10ce00643c2963713c6286c5438941064e580ca1b8f1903e618fc95e88128c7f2494444892311ca084c31f917d81ee10620f9c20d02be0f848be81f29e33042429a856a9027012c00c807300e201b40318137101a204c3f98079295a15a478c853327f552b6246848b295958de3ad878b15ae246c45f97252c6e169c4f357258eb62b5c3c585a7123622fc039806d2e4a4e6450e57258eb62b5c3c5891b117e01cc036939906b21d6c56b970f0f16248c47291890b4e246c433960304be249444488d30e9201c403689632e3a0f741ea83c90332069c9148a9eae430c2c159570f95ae10fc3ad8a3f2e1e290e2d38a42ae1f28fc3c5891b117e58de039806d27335c3c8a1493f927e24648ae891b117e01c403680630b4e290c8cd852b228604ac2b5856908660d7c9cc8f1c95af0d6421f8ad72c6e5c84b91c59b147d5c8656b843f06b258dc3bd875b0f1624648848019136e53d4b8fc59b152d58de3ad878b124a222449188e51236234c433874900e201b44f58a4914424624b01896904be552454d96372e3b104cb8cc30b056d58de1ee83d5079206640d39181158d2b5e3ad83590f16248c4728019087e1d143a380d901aa1e043c1877d2e322b4c524863114ea04bc37891890dde2b5c4b485a726ee2a6c36f9637158d5c6e52483e314415c663c1877d15bd5c4e1ea83c8a3bf143412091deae23133436f520180e601c49004f5f80e601b47a6869b1ebd5736098916c92734ddc49c5563822204242a755498032169c53a5523a6ee263aa81c5a700de01b4560919b024e04c40cb822b131d526e09885a7153550762958568a733246c48c8923117e23948a1863b008603b403c87ed0fa60cb499dc6570fc5480635a91fb8dde04ba873c69b2a45438e8d9835f2676441a857c06f06be408a80bc5f914214006037806d024e04c40cb822b13113bae0768215240201e258ad7091e392c3e17a86390c76140c07a81e30186239c41e87ed042a06cc09881591dd65c248004b0b8962439a583c3592a9217e42f98ac6960329d42fc8a96887f0eac21f4acb969617e456c4a7b944217e451d4a538be629da514c1310aa527d62cd95ac936f166c50d49478ef601cc0378541128d0d6600c8a7b06b2166c56549478c3e16221acc07100da0d649cc89f486b326dc5838359128e28a21acc9b7160e0d642ae80d901aa01cc03883270d6a1bbc5808b150c622c3c1af8a52960301c44db8b0700e61ad45858b010e2e438a587c071136e2c1c03986b50dde5c64b8d8b0e961726dc58383590aba5c6458780d901aa01cc038865f0d6a526cb7286ef0ef228a458a8631064e294c1af8dc694a70d6455183ab14a656749ab9144954701cc03890810ac6421a4dbd719161e1d8480b8a29215e50744fa832700321e2453d891b117e26dc5808aa3255e2c2c3309710936f5c645878761215e) (ReplayFast.packedGroup 6 0x4884883424987ba07ce3e287be82bb05741ac80d901aa18c40f9848b1422441c48c9109242617e409782f513c624ec49188e522ba246c45f876100e201b403185a713ce14ac8cd9143130618e42b585691e32078407a84ff23ee47848ff90e31629057624581f301b20354318804f06b205741248699031e064c1cd8a7b0cae28ea34cc359073629ec51d9201145d195e8fd801900e201bc03685f9025e1a6480d904d1e3a195c7f5469980e601bc34d8f5f20be40b4802865781da242401f90308ca71fcc03c4249809e07cc245815d06b2441c48c91090032036406a8631049217e49098e3b025e1bbc3b083ab147e24fc59e807300e21ad2124c04f03e6122c0ae8019152e063c2d3819315820d64883891b10ce580c45f919b0262263c09991430a5624648ae80190ec251245838afd0ad2260c5a08433251e41ac4128677112611820aec359220e2464884891b117e006406c80d50c620924329815d2a062a5a329c24906b2036406a863100e2194caab8a3a8ca7441c48c910900e601c403785f9242604bc863908707ba1bbc87383810d6a28ba124c359220e24643b080d901aa18c4039807100de018c329865714f624f451d8a17025e46cc81190c7210e18fc17a850d07ce158487382491099195e1ac91071232442448d88670ec201c4037806d064e05745369603286e097c093819704165c84918415d80e217e40ae92128ca701c403794b88abf097c15c448b809e07cc4f5848b15be29248c689251112006453a894306b2036406a863100e601c4037806d00c6169c54d95e12afa04ac099855f0ca617fc2fe8657082a371c209821305d222648fb91f523fe01e477893f91de9195e038806f07ba528cb8d4653a31a2464884807100de53d48d98a2107ba0e2c3a78a628abf2b7c1ac918d124623944a18063160e18ec09791b30c7e18e40f182f525b1122e02781f313d6006453a894315be0d6406c80d50c6201b403180270036103c2af85a709162a6c563918d025e46cc48d8923117e23941408457161d157e00c8a7515be036406a8631160e122e3ae85a71536122c039807100de14a43a5874f0d6e157c1cb83868abf2b4c510878b20d6246c32788bf27522b3a245d57d2936298a0f9c1f309162b620f9c0d901aa18c4027835900e201bc0f9818f0d320ea4505855f297228d22afc18f024e195c5a5855f1512194c1af8aa28d330d644a28aca83e7036406a863106b21a6400c81f312720ea20f9c0190326035c06a807300e201bc036806316962b2c4a58a0b2b5a1d9c2d38ab903e6194c1d581e114ce084c39d950506ae0f8ca9294b7081a47a417290db13ea3cfa39dca6700e201b45218f1d1fd60d5c01f807902565032329c52b0ece01cc038806f00da15ac3298ef9203640b4465850d0d3603b445f9317228507ce7888fe5209a417c80a803f025607ca34cc0d901aa18c41ac806f00da065c105848b1596282c2af865792be2ae22afcb4b0ece252c038806f00c614ac31d88e111c6237c45f88cd2212450c8cd856b0ad2484c02690011e320f7453381f30702290a245c359128a0ea20f9c5610ece17e431d88e111be22fc88482492286484c21992b9261905768579086809f10fc3a2835903e6157c1d48a0b12aa233c3be95ad146a27742d38ab9009e082c31d89ef11c1013e1d4875b06b2204c3bc8b370efa56b451a83270b4e2ae4295848b091a12ac2ae894b0e8a01c403680630cae41d4106821313de21cc46588e10c721a642b5815d009d1a661d4877d146a252c3ad874901b20354038806d00c60d8c1ee83df07aa294c47383c915ee18ac3f681991e3a5c2489c404f864e0a14141869923a21cec41a804f268d294e3a48747034e4ddc1ea934093df219c45f96032286115c12f867f0d122c9232bc52b064e18ec47088e311d2219c45f88cd1112580c1a391430ad63c6420c8415009e0d7c784890f01de195a4eec1f30abe0ea4ad685a703e6157c1d495ad12aa1d6c039806d157214ac2b488cb117e4e62467c9550aba10fc0f988130abe0ea44a583590eb6018c5a589ef13ba2ae42d9852b095615a446788cd126a238c3d487a50c7618e41f283e70a06084c8ce49ef83e6157c1d495ad0b4e25542af83a903e610fc40980d90aba035431889ef14861e0459b848d06ae01c4037901b1696282c4a5835900da2ae452983dd07ca0f9c1c08193031e41347f5821302564782529caef15124234105812706e2065a521cb4b01ae03540388a35081a52f24f7c0d912aa157406a86310abe0ea40f98b4b087e204c505894b06b21d6c06b806f00da277455c89ef146a10341f194b72a4a3cfc8148aef23d20b944fac4ff122d27be295894b0eb6018c1ab8781166e122c34d86990f4a194c4988935117e243c472919b2ac60ca431d8133288127760f9855f0752257e2d395ac92ab10fc0f988130abe0ea4505807100da2b643c1877b146a2d2ca5b95250616293a2afc1f306b2157c4aa87710eea25124aac9f515b1157e4aa81f306b21574565877d141610fc4098779166e17bc57b85ed0eb61d1c4af89dd0ac6157c2458a35064e56b4255894b06b201c4037806d00c6169c0c9818f157227bc1b38fcf20223bc4439812b0266084c48786578cae53524f7d5ad095628d44a5806f00da018c14189ef1dde3f340958133278a))) (q (ReplayFast.packedGroup 6 0x257aa81c1891edd2c0618487b916025af2a78c4ff1ef14afe3be87c508060f4c3de8707257d160e2bd85730ea115fe2bf8583237153568818d4a972f35c45cb8131194d1f8628087e0a98b2b9c2cd9396a9871f1481852a18bd613c255bc0f12542299a4c3c987156e04c450454a388664ee2915c0e5245550e602b8158a84f148c45988a709a1508e02f8158a8230bcc03d52ef83ce44c4413883d02c64bbc0ce53cb82d204928c2d2250a45457e02d915e9eb34acc25984bf1d093d1e17793ca966b06b47e54b238ee60fe638283f8963722648558b07802a123a580c74d0db23c7a57ac52d230a16e2578c6ed08b65b6a556c62f291203824d7c6ed182d0ea62d783a9216616748a6862892ff1d9cb4443a98f961c9438492330e5a0ea44d7897f040258ea530ca6105012a3e3768c0292ff42cc4cd85dd0f9642cc4bf899a951714aca1c854c938312d42568f46935f007401892c1284e11fa4cdc5af0b3a18a24bfc4e30baa1d1cb4749679eb212dc87543a98b5e42cc4b383a90bda0d64039806f00322a5c58085f30b12150453b4967875217b43a3877527222c1a4a9c967295a254c4b392c1282226a43608b350ef3197c38694650ef2528c358495392ce4b04a08878513820764a5e89a90d822cd4848825f04ee266c4bf89532bbe26ba4bfd4230dd6577c4bf49a993521bac54749fd8a72551a4e0d4ad12cf50444b386bd136b026437486ed13963f944e24967a4d627f4a0889b50136025404c89c11fca1b8c5459577287e13cc27a8aad08ae17acaf08966938327043758b2295670a5c15d49b595e226d2545d41115162a143608b1a936b504404c8ab3136a4b043758af495e3026c04a94fc94db1d2c3a38a6c95672bac35e8af11fca1ba457a497f81322adc7f28ab292e3026c04c809707960f3c3ce874f0ba9259e377941112e2259c4bf82810e1a22f44c99109202d52fe13b9090a97b179c23b96f8a8af515c0aa874d275152e600e802f04f92a2ea0886c30d7a2a2a4bfd41112fe1af44bc4f099e1253d2a59c7c50e4952b604d809508de13caa51d31528a5526e3a593a8a913034c067809b012e5b2aa42c79d09e93ffe25f84bd1ffd515e1e896d4a88b1d243a686b0a823515c4e8941128ae51144e85411a822515ea4f9457076203440678099012e521420683cf07961d243cb8790a1c312dc870545781a2033c04c80970732515c9af87490ee23c7aa42c7770f221e5ca20542781a6033ca1385a10b1e18aaa21c5052885510619b96d4a8234b043758b429f1b219cb014ef59f1a3bd284bc749212d4fe67b3867d1ee54f1631885d90ba94eee04c80970806401a9d4c09b01321b929bdc55908fd1ade14b86b70e9a0e0a9afc099012e0f441e5526b8132025c1e9935e9217242c935947aa68f025c04c83cea6831e743cb846f09f21a2c98bd1f10e594c069cb84f4a5e7179c23b94f0a5d700e40d795e8a583026404d92c0a58f0cac0948346a5673a2c9598ec6a5730c2437052b3896a3b12659c7550eb24acc65886bd19654ace3aa87590d861b046745255821207bc0b152218b96448a123c241048e0d12145c241051521763b1885d2c05482e3279664a4131fec050520181e25c228fdc3e3237d08e611c94c2a3d304b42e751bf8ec64d4a312c62525e5459e5e881311c0d457e3aa8757248944e606e87932251439e38a8726a1c71d0c3cd96d4a1b70ff439250bb8f020e2a859c7072c0142be844902506be42ea847c39f2415417e1fa92c72b5e459c1e887c920bd42361e294c522a9417eb7f95b2a0b3133498d49f78aea44b24cac4510b8e13a23e1c7c313ee2652826d6cd00710ff628d83fca06b138ca4450318ef6189c3df502d84025b4238bc7790e2e1aca814c5dd0b9d086e31b821aa037019407782e3018524be20882e7125d405e2f98f50a02b1d9cb3e87a8a02314ac3b392130bf259f2802c5d90bca06c2800c43509a252142304feba28614ac8af4fe58cce5b5a7eec115023217427e7c5e90ab53f361c792ea9f231c1498d4f8ba1661a4c83e4f8785e20a327afc6db05993cfe28694be9e57039403c4f1d83c603d44054f11872a0a5c15a4f09a966513277ccef9037206d47c84ef99f1606ec81a4ef59eea3f8c0db8fdc9de32ca44e88267141d3bbe0208078967b043c0b14b25821e067258ac823251d2c3e0f08eea95fb10ec282849095ef02440478f8695db42041af90b295cf144422584a895bf004456bc01712552b4e37586fe959f143c281863886cf019c0348366959720643ec85332d812b1e1d5920a9583138c9944aa38bb2184c2e84a9f9c22168c73047e78fce450a53dc67b242929b638686b093ab08ac4ea4a6789fa148a531c70f0d65297e3a686868c5b0e943164a53866600e409d834e86a70f4c1a9462d84ee386c316868706a2112402f813b0071293ea0887a894931d649dd43f98cce1aca112c22507f21092521c6ef270928ee3768b5c942f0184b614a11a4aa4632429c76910a527d634d8691219127be172908e93bb0b240aa495f81ee148a4aac065237d252e01f810b036a03b40ce96e900f1251604c82ff01c1250e282843b091d24fe08d9508927707bc95949398cc21b82467c7070dc1232e2ed8f2a909b0c2c6f748138eae4c0239dc763149e482234cc3dd2ce1195e07780788917) (q (ReplayFast.packedGroup 6 0x3db4488885f2a9247fc91f8f66a9c70a947b7548f811e0774a47923aa8b35ad4a718f74a7f3037406480db01aa3b3405982ef05ea0ba47b58f711eda094ca2c820303fe081c7b28f611ec64f1c7bd829f1ece010403b91ef0fda1fd41ab881511220a7448390e50d1a15747ba93271ee64fe425e86c6a9c7023c76d923b0aba010c9938f72a7fb24ac777c8e7000e538a0c1c07312a603849e4830505f63dac7b48f6d0122091477780ef291a060c25f8f78929f0bcc27d85170a221c0c7bd8f791eee12fc07895af0bfe149a1bbc0f112a909561298f6b04963d9c017802904aa1ab41bb894f1ee909561298f6b04963d9c2ae8037005e00a4b288f750ac63dec28d91270f7209549fe8104ae571ab4b28c51909515396101817aa91f0104b9a50f5896e1a4c87a53d582c207840c98f64a4ff040c93f52ed89fa10d42685293854e5b5c7b651c985523dba89bc4ab097a128c2218f72a13310d478a4eef92a61a4c3488f7525263dfa48bc2ff1ed6024417c8f6d060e3dfc03382e101be036c07b85031016200c43f88230dfe1c0c36987a10f463ddc7bd86330b6a172c7b193c7033d0e267bf850301ee1a3417080df0aba12641c48f6100ce07b41478f6905fe3dac9ff88db0e061e8c355428f83da019c1af849d23ee47f44248013051d1276006800f21310c4e07b82e1060a0c047b48f6b29ca3d9c422913706250e2624e83888d5715d47bd457f9ec20dec7b8437781221ab47ba806b01c6033406480cb018a0ddc76680ff2e663de47b28f6d09fe0b8c167972b23d90dde3568f751efa038c02084b700f21fb43fa837710c23db41bec2e306250dde7bc837709fe140c7ba86ad1efd0dde0818f651ef2038c06680c9102a2254020868d01223a341bb8f75096a4f54480970f0aba00543f9883d06fa02f417682ef1ee23dfc35286ab0afe3d842b181611ef60d5c3dc925b0c62103c2c2c635043915fe1bd817b023a59421bec065122e239c7b081df03c63d8c7b8837b27690dde0818f651ef2038c066804100ca02443568f7f1efa0bbc25f891711ce5c3c7b081e50b0a1a3412f87f511223df425f86c7264e4fe212bd1c900f109560808ecd0082040c7b28f7901c6032c0f092ed1ed2095427e84ff0afe3ddc7ba829d15ce0d5c2ae948f00ed095607181011d9a3de40818f6525da3da40f08041012203340658e8d04ae3dd412a829d06ae01dc48b87ed05da20547b8816506ee0df42ae87b284af040c7b281011d9a078404880651ef2038c06680c9096a49bc2b18eef0aba3dec3f687f723fe239c45d972f05de3dc47bf87b924c218c212ac0e302023b347bc81031eca4bb47b4825504ae00dc0668e8d0b0612a22bfce8d09fa13fc2808f771eea3dec2bf8ae6a5db02440f082eb25da245c81b83570a02140c7b78f711ef63dfcb90c41d24b50b0617182cf05815c6e2ae85632e3506060f781e51ec23d940c097211d995cde1828e8d00660484b9b87512c2e1dfc14e573780660c143529671053916162c28f7aa497140492553c5840e1ee436d93c50c655cd67b782a11ecd07a60f48f66ae6701b408080e0ae63078c17388e6ae5f024417691f6aac702d405f84ff09fa14042818f751eee3dec7bf809b15ce0ff4ab18f6ca77f48e49df572d9ede0dcc7b0572b83c25c9ab94c4b31ef95c9e0c38f60ae4b1244b91c6931ef95c86b688f6d01ee010403c87ed112a548c7bf851b0a2a3dec7bb89430ac65c7e0c28f60ae3b0104991571b82f63d824a7d127129d5c660098286ae1f03c403c56ff85ce3dc2b74c2b11edd5b6e07b8526adaf218c7be56d1896a5b360c88ecc86270b3c18956cb8f663dd2b44c513132959f60b78384ace30db47b7471d877e1e841da91410d961c7437e8f7ea08f024482354e5ac6e5392b1dc1951edd58de07b82f3096a3cfa961c5cb2275060e0588691108a213c43f92c30da6060c7bb52c3a58658b62818f78abbf1a44a8295d18122023c7b595b387863d8aa82c2e500d224ac90d823f048a236c7b586ff076a0f0c36583bf2805504634892f72821539676681e9855e3dba0c1c691017e07747bc88631eea01cc28894e503d23dc40c193c91ed62114a82884e83d307c40f48f7b0b963d8aa72c44b0a2213a436585232586236c45c41839ef20c2c172827f29ca3d8c0ef81e71eca3d8407f81830575539634880bf0b963dec1e18f6b108a213c45d887f0a4e17fc3814f059ef21a3417292f712a601d41858e8d00f613fc28185011eea3dfc7bd80732ac63d9408291271ee253947b082050b0a3c1489652f78006003c97b55638d1a07ec28b80730d5a3da47be82e512a61c440708f7901fe3b3425f95af1eee558c4fb55af812613f403d55639efa3de407f8ecd097e1ab47b4868d03f63a34ab18f711e0a3d8498a835f1ee63e1c8e4931c9e0b12643468f0506ae3e1c8ea87ed00fd558e24c85172aaf1ee49fe51db80fe3b32782c17b0b020474982493f9d1a476c7b881e903da3d8c7b0893f0462445c3d78f04a3b7144c05880bd0f725af436586db0a46476c7b548f58f4218c2431c2e901ee218c189868f09fe23d44818ad291eb0ba407b886306261a3c25988f50dda1b1a431c4b309fe541443155239eda0ba407b84b51e7e3da4a91954985423dbaa91cf6d096a13fc07b8f67008201e43fb95059176) (ReplayFast.packedGroup 6 0x213e08f803503ee3a34254868d260a0a347bf884f117621fc29387030c6a23d2953c305254d4f1ea818f61020e0582990d5031ec2041c0f6816082cf540c7b08067023e041c01a932105f20bec17b8f691ee23dac0f6809102ce2b5c8fb5321aa063d8408f8107004e00b40fb80e12e66038c0818f791d9a3d940f0816123c244c400187f303fa01e2953c02d004e07dc07095031ec200d474681ef03c2079c7bd8f651ec64c8409082eb0aea12a27dfd4e31ed1059e40c884902ce4a9c7df53c58a2e14447bd85b71eed4b2e98e8f7ca54b0d7c14341e986221a6c78381e8a4f712ac03d4f3fada23cfc76642c589d21b2c162500789d217742e84ad7859e3de236ccad709290bae35386af0ea1047e170811f0db23dfc01982eb200e1c1414e500785d6538c7b682e72e89107e7ba829d053e1a3420f8f671d9a5c747be490b806a00cc9e886ad0dae0cec48546d98db20baa485d6172ca1047e175811f1efe1b66174945889a73dec1bfd47b1eed0dee1bd8166823f0bac17081070066134c28c851b0a2a3de47ba8f7b1eee1b6414e83572e52047c7b0856312760dee8998942823f00cc17582e10db20a74746811f06fe0dec7b8970d24f51b6626985191eea14547bb843b0a363dec7bc82eb0182041c01a801f004e00b4746868d1efa12cc2488897104656eca3d86a502463d8a269c02d05c2009c0fb80e105d600d400f80331d1a56ec26986a5053a1c8419084032dfe3db2352c6a52dcd134e01a802d004e007cadd82eb05c2041c01981f7023e152409185451ec213a47b18f7709a61a343568f750b0e242c9528f7a8b0f3c6c1e744d3853a1c8420182cd200d0bae17080331ed20bac7b582cd1ed20bac7b582f11ee20f0c01a802d004e007cadd92cb05e63dfc01981f71d1a1b642698f7b10521514ab58587024920a63dc93c50a9218ca269cf6905d63dac1798f7f0db63ddc36582f11ee20f0c7b180c1020e16dca3d8829115e134a96bc55d264e3dd2965cf6905e63dfc28a8f770a323dd421d851b1ef63de41758f6b05e23dc4060810707863d8ca3d882523ea5ca4b92524ba4925b6a4a7c1e52495160634882f30512213c45d887f129d00a633586ef006e00cc0fb8e8d00523d840bd8581093e1dfc24c91b92c7900a6346802905263da2014c029059e08fc01781f705e64b2c04880931ed63ddc17b824d0a223d9cb998ecd051247543f6923ea5970bcc28182cf047e24aa014c02f005207bc0f081ed1ef63d947b8851727d949ee1768f6aa2271a3435689011ee93f0628182f523ed3e1e4898f7a9ebf024493d4f3da156123a42fc35f1e7a3e1a0fbc90d03ee3de40fec4bf1ef907de7bc82cf03fa14047bd81f710be3b320fbcf7903fa13f47bb85011ef607dc7ba84c713ed07f60fe890dac763b320fec1fd1eca3de4167885f1ef601fc3fb82559176244a0fecf79059e07f412a8f6903ba06440fa81f91d9a3d8c7b8808f05e201ea167c0f101ea0b3a0fec68d03ee3dd40fe8ecd098e07dc7ba80dd09464e5c22184f283fb1a340fb8f7503ba03747af890d09464e5c2218f771ee6024c0fe4f5f84aa3da417882851ee23f04ba3490d8d1a07dc7ba82551ed2077406e80db09863df47b98f5f00863dfc4aa80910126023c7b58f771ec62b9c36d81ff29861c820fec04312a907de7bc890d1ec207dc7b280f503fa3d8c04781dd04aa3da403482031ee20bc41028f7b22263b3425a924aa2272434b934edb895a4b2a486cf7909fe09547b481dd121a3d9407a8edb0ac63dec10382011ee23d8c9e382f106be023c8f04edb9ef224347b280f509fe4b5c7b881ff1ec63b6c12a8f6905ca3db47bc890d1eca13fc07a926f22254b5e7bc890d1eca13fc07a82551ed20bc4b91828e921b3de427f82551ed206440fa81fb03f23b347b18f7b1ee203c42b1890ca2275ba47664fc1a39601fa7afc2f32821217e12a8f6903ba08141038f610c0340dc7b843738db64b5c2744315897e5d0212ad45904aa0c4607980ef059f5b347b24255ae96077406d8f6f05520a847668f6700ca5cf4b9d87f51ef6218412a8f7105ce4fd47bb82cf1ec207dc7b28411062a5d247b58f7f04a63d7a167cf6f055209547b882e71d9a5cf43fa88612e763dec8ff806506e60a847b3974b104220549fc885f1efe3d940fa8601278e0c4487282cf1eea444c7b54255ae9620541b981dd040607fc7e08f61278e3dd49fc81631efe09549e8460183ba07dc0fa81f92e723d847b193c71ee20f7c0b1808f033e18048fb4fc183ba080c0ff82071ec24f1c7e08f7aae971fb4b9e973eae930ba418b573d9efa51641b980dd01b603bc98e807f247e3dcc25b8f671eea3bdc35693271efe15f49fc8f6086e755247b3837328b15ce60fb81f52e710dce8e48ecd00820d5c07780770fda2054ba38f6f06e63d848f7973cae8f080c0ff9739ae723d82ba2d6711ee15d0e25f80f12e8314044aa573b840e07ecb9d548f8ac6124a9fcd48f03f24fe47b2573fa3923b32a47d1c9291e023cb9ecf6303ea5cee42f8f64a91f3b347b882f510be3d940fa81fb1ec63dec287973b00823d9c14f948f01de3db2b9dc1fb1ef6143c17a806703ba47640779459a9c63db29fcd1c9040e3dec28781ff1ec6023c0ee80dd1d9a03b4a2c93f91ef95ce68eb8f6290bf3b340768f7129c6)))) (q (q (ReplayFast.packedGroup 6 0x1ec7ba81072a063d8449d881f113e0dfc7b481ef0ac6047c152841b1eda123c188801123f90aa61bf8f692a063d840f7807b1eea158c08f835729c63db47b7831105520a8420d8ecd1ece010403c87f70cae255444f868d1f25106e1548f7d096e3b321bfcad706fd0bae05a8f63006a0baa1bfd5031ec207bc03d8f750ac602d47b1811f006a059c34d8f7f058a0bae04880931ed63ddc28a86db035e13a2162d5031ec2047c0f7807b1eea158c0f4c1071131059e44e8adf092902d603d8f752a063d84033811f011e079c05a8f6906fe3db416283110d1a059c7bd85630a16202c44f86d882cf01ec7ba94f103d23dfc0b38f710f7200b41bf8f6d093a009c0fb831105d60384a818f6103ce023c0cc8067023e041c01a801f1006208cadd819f024a16d42a285f082cf0dfc7b680b51ed2540c7b0835f02cd0dfe0f48f7f016a3da4a818f6103ce023c03d8f75023e041c56b8f7909fe3dbcb5a91e11ef60d5c1af97211ee10bae0f48f7f2a063d840f3808f00f63dd4033811f09f6145428d880b1eee3dec7bc889f05d50b160f48f7f2a063d840f3808f00f63dd4033811f1eda0c44353880b113e0b1428a851b1eee3dec7bc82eb8876158cb94848e858b3db418895031ec2079c08f808f00ce1a9c40588dd1006478c05a8f6905d63dbc1af8f7106ae12740f48f7f03324a1401a801f004e00b40fb8e8d08363dec1bf8f6b09a602d47b4824500f63dd4a818f610ac6079c08f80350f4218342da85b7058a3dda1bfc07b1eea540c7b08e8d03ee066494281e91efe3db424e82eb06ae02d47b4835f1ee23dbc20d8f7b0ac600b401380e10622079c08f808f00ce1a9c40588dd1006208c083803506fe1e8430685b50b6e3ddc36d84e886ff582c36d837e883700b401380e1006a007c019948124b62c0420d95bb2ad620a41e646a7aa063d8405a8f6905d60d7c7b883571eda12740f48f7f033201ec7ba8035003e009c01681f709f6142c28280e11ef63ddc3dc94810db6134eadd8f1e85d73db40b3c31105d6059a24ec31103d23dfc05a8f692a063d8403d8f7506123dc41af94f102cd07a656b807b1eea143405a8f692a063d840f3808f00ce047c90d91c5093a3db40f488111dde3b3224ed5031ec202d47b48f6f00f63dd428681e7023e023c033921b238a1a6c155948b1ecd02d656b82eb2a063d840f3808f00f63dd408f80b51efe3dbc1548f7d1d9a1a3c3ed40b5811e540c7b081e7023e019c05a82eb018644c40838033060e0a741ab816085d701eca788f74855f1ee42f840b5816a3df20b3d5031ec2023c0f38107023e478205ac07b1eea53c456b868d2a063d840f3808f00f63dd408f8f6f05521f6c766407baa063d8403380b51d1a127403d8f6902ce3d8c0f3811f011e2b5c90d88db1006208c3568f7f0d5e1a9c3468107006a007c013802d006607dcadd956b05d615240cf87030dfe4f14365913b0f4218cc26941678242048c175407b855e3b3424e868d02ce540c7b0803506be01ec7b880b103de079c7bd8f630a2e0f0c7b5884523aa1fb403f84ab256d01ee01a802d004e007ca818f6102ce0d7c7b8811f093a1a3405a82af1d9a212c1ab81f71ede23d47b6841d2b763de4167840d00ce411c7b583c31ec604940478545125601ec90d82410956236c7b3871d094123d624e88f50d461aa428c811f062202d434682af1d9a411c7b595031ec2059c1af8f71006a007c013802d00663a341e1956b1ec61284047927a91eb047c18880b5093a1a348238f6b2a063d840b3835f1ee23dfca82808f2b65212e17d83011eda3dac1889046855f059ca818f6111ea212c24e80b52a063d840c88f6503c23de4167868d1d1a3dbc15882af1eda3d9c7be8f072bbe023c7bf8f630d521a8c8b248f59ee20d7c425d1c91ed102d648688f5016a02fc27d849d0d1a540c7b0811f020e00d403f84ab094215740b1913110963da4356962d1efd23d603a80bf09f6059c1ab95031ec2041c01387ed102a47540b1855d1ef213f428185012ac63ddc7bf8f7b11ea3da41af89951ee23dbcb908104932b127434681672a063d8401381f706be21147b893c91ed5127624e8f788ca744c43f9807c893b00d424e84a90ca61aaa485c2cf0a45194e1678035093a128ca818f6103de140432984c71d99194e01a849d094612ac254855d2a063d8408f810702c6226489880030ca5213e1e18f6a8caf047c87e8f6b0122255224ed5031ec2047c08384fb0a2e14447bd8f771ef207bc04982cf11323de416795031ec2019c27d85171ef607bc08f85111eee024c47387ed006a157425284c3098e3dccb848ecc82cf059c28b8f7b2a063d8427d81ef1ef20b3c083811f0a223ddc04991e082cf3de401a816709421aac167803502ce128c34684a10a8a1574a818f61023e041c74681ef0a0247f4047849d1ec63da409082ea82cf213c89887f3098e3b340b38f690cae3db426192cb1ee523d6a8180331d1a140c2808f7f1ef64f44485833b258626540924657805a07dc9384167898e3b3442791310fe620748e284ab023e195c47a8f6d016a059a47ac4ab023e23d403c46578cae23d60038286909f12aca818f61006a07dc74693211ee24f1c05880bf03de07840f38f7b1eca3d8c0c8812102463b349538f690aea12a4427930527ae060e7bf81831ef9) (q (ReplayFast.packedGroup 6 0x12fc07082a905863dd44318f7f0302146c28a829d1ef63ddc1ab82c52e5a158c1bd8943000a227c3fb815e855358ec7668f7d002e00240fb841d1eea1ab428b8511093e3dfc7bd8f77052e05ec16782a8883b1a34b1d8ecd097e005c18888631efe145426942cf83de3d8212bc0430051005e00b8f6c82bf12d4b874017802e3df2014c4bb156d005e7df801712a607dc34886931efe3dd417e9150802f58ec766802900de01c40398f6102be3da47ba84b7059e095c517835f1ee23dbc1558f670482010403c87ed112a475400b82891efe0304b90948f1ef5095e014963b1d9a01cc7ba84b700e23da40af835704ae3d9c1558f6e859f58ec766802900e63dd425b80711ed201bc0af9097059e0d5c3c0838705563d9c12bc28b0082095a167cf6f00520b3c03980710d6a035c0fb9721083a519420642cfac763b340388f6900de057c7b0902f1ee100a626b8f7f12a658ec76681f70a1a00a47b486b50b0220040708f6b15ae0bec04888451ee221248ea87ed00fe58ec76684bd1ee64c54b1693f31ef500a628684d71efe254cb1d8ecd03ee499c0148f75053e3d9c0af8492805313ec004849b1ef20b3c01d8251053200a2167d63b1d9a3de425f82cf279d14362868fbe892758ec76684b7008213ec00481f7264601e47bb87ed0a2622547bd8493291e5cb4b8d450d89ae3dfcb1d8ecd03ee0bcc2c088011ed62b5c42291d50fda16147ba850d0afd1616b1d8ecd226e58ec766807900863dcc22184c309451606179963b1d9a13ec56b857f1eea145c2888f791ef63ddc25f95af0b0207ac0f882451ec6213c7b8457f896e1f5226bc9532c763b340fb82fd1ef2038416784bf0a3214547ba84d39eee494c44f87f72c76476a24ec0390886112c7b98f77083f12e4533441b85d247da189c4ff095a4a5a175c1e503de5c7c7b2418186163dfc28d8f7b00d60b3c27d824b04a63d9c7b582e303023d7a161cf6d062214642888f7f1eee0bac12582531ece0b0c7b542eb8a223ddc28b8f7b0a323dfc14e82c52e7e0aa625f82a8858b07bc0f8857e8553019404982e909f65552147d31503fa15d47b98ae700862adc7bb4017a3aa22544088017277107a617283110d1a56bc7bb8f051ef9059e330868882bf03b4091cf65023f064c7b740b583ee01c44a28f6b0fea21843f688a500ca254c0709267060e0c147b68f7f1ee20c44284932f2e920f9c7a3407ba06e3da2004c07b1eea53c47bc815f1efe0bac56b80b52a063d8408f810700123d940f0889880132b5c03d8f7503225b447668009113e1fdc03f400980f63dd40048f692da200b4013815f1efe0aa47bd83fd1eda064476689ef0d1a540c7b0811f00ce02d40918ad705d620140fb851b01c2250c2478f77002e24fa0afcf7900f63dd40048f690d362b5c05a95031ec2047c0b381e11eca064479f4123816a00247b4807b1eea540c7b0811f15ae048c7bf869b051e3dc417d8f6d06263de2091c0b500123da4a818f61023e041c18483031ee23dac0f6835f24e502d656b807b1eea540c7b0855d00123da41548f7b016a3d8c083812303c207b40af8f651ee20644323841b1d9a0dfc7bf8f770d3610ec7bc8901113644c49ea8f6e824700247b481231ee201ec7ba972300123da405a8f63023e411c427412380f63dd4a818f610aba00247b4835f02463dfc1759723023e00244948f688247048c0048f6900f63dd408f869b125201ec7ba80091ed21a6c37782a91ef602d47b18035004e00b40fb8091012606fc7b58f770a26172c27480e10be21b74ac8412380123da41548f7b016a3d8c03d8f75006a07dc06f81230122024c7b58f770606172c2748f7f0c661b7434d9591037d048e0048f692a063d84033811f23ee21240918f7f060647047b5412380f63dd408f869b051900261548f7b00120bfc7b583071efe024408f82f91eda0c44a818f6100ce0c147b881ed101622bc0f488e7106e037c08381f702463d94208889903da15742c2862a83d302d47b1807b1eea16d42e584d71eed048e00482ff1ed6024408f82f91eda0c44a818f6100ce0c147b881ed101622bc1838f7f01be0aa47bd80b51ec601ec7ba81230aba191c1bf91231eee16d426b412380120be47b683112a063d841828f7103da0bfc7b5809103d100261548f7b016a3d8c09181212a063d8408f8107004e00b401981f71d1a2b5c00482c51efe1a94175851b053a03841ab91fd03da3dc43dc9737035e17c2162cf79058a3b3403d8f7529c6548a004cf7915ae02d47b181230242540c7b0811f020e00cc74680091d9a06447b281e1058a3dfc35282eb053a0d5c8f042c580f64a4c7ba400980f63dd4a818f610aba3de41548f7b15ae02d47b1811f020e00cc162800903c207b47b28f710c8e0dfc7bb841b1efe01ec7ba8f7915ae00cc7be967110c6107c7b6441b8a36555a1bfc51324410b1603d8f75096a0aa47bd80b51ec607dc04980031eee01e428985cb0fee18ac45d92608013019c8f0880b24760d5c44f8009053a1a3448042a986fe3da4154831128b10aa605a8f6305520f0c7b58091058907a608f81e885532b5c7b8841b00f63dd408395031ec20aa449d881f113e20641bf8f6903de158c05a8f630242019c08f803323fa5cbc0088f6b092a0bfc34682eb053a3dfc1c293a10efa1e8c570441b8552) (ReplayFast.packedGroup 6 0x58ec766811f1eca038c0068f67247e1fdc45d8f7d097e00a4b908f86805300147be95031ec258ec766801301c600347b3923f0fda475440a82f11ee2030405e80cd1d1a0d5c1b8836902ca0a2c87a855d0d1a5b2a006c00505ca0aac7b640058026031c00294f11eea00349eb95630a021aaa006d63b001a005e0828012801b005c00280bf2a063d8400980e32c763b34b168f791efe14040068f7b1ed23dbcb908600802f001405f95031ec2004c071963b1d9a0d5c00b91cd1ed1005e7bc800da9e23dd4b1d8ecd0a02140c7bd8f7f0d5a0a3a004c33106a5001600280b50fda2144a818f6103ce3d8c00680291ed2574400b8f6d07863dacb9a82430581001600680291ed2574400b8f6d2a063d8400980e32c763b3403291d900760014021804123c23dcc7b38357001100a600980e300523db4091840f0fe2004c071963b1d9a01dc05a800300f5048e0148f6d001a540c7b080132c763b34ae8807b03ce07bc0f08f631ef63d949eb80b50fda1fdc8ea88bb02463dd4b1b8f7f24b60d5c8e0884e8247004ca818f6103c23d949eb890b0026540c7b081e11eca4f5c0f78f7b2c763b3425d93151ee502d600995031ec207847b293d703de3dec071963b1d9a5c2403f8f732da24c547ba407b80523db4a818f610026038c066963b1d9a019447391f723b249743f68849000e157403f82890956122434684a71ee900a600695d1002f540c7b0801302063d940f08f7901c60334b1d8ecd00ca239c8ec87ed000a010c03f88991ee612d496b400daa063d8400980e32c763b347b881ed00f6516400980e32c763b34a818f611ee207b403d80172a063d847b881ed2c763b34032801301c6003447387ed00523dcc05a803b00823d9c004c24b0026032c06380c52c763b34004829d0d1a00e4b6184431eee3dd448f8f7c816b540c7b08f7103da58ec76680650026038c00691d8805358ec7668043005100367b895031ec2000c007800d1ece00a43f691d5254a55247b440298026038cb1d80771d990036185963b04be0adc0098f71002e00347b293d72c763b340488f6b0022000c18580e321fa3df425f80790fda22548898728801b58ec766808f1ec6024c7bb800d0006540c7b081ed0026038c0048411245a48fc0d987ed0fe6542443c8815107a3dec483821d0bf20fb200bd5031ec23dc40f6801301c6031cb1d8ecd00120d5c00b8f6900520244049800d1ed63ddc12980b51ee6285c0918f668307191c1bf412382c2472c91f40b58052003400183572a063d840f6801301c658ec7668f790976503403c4029aa063d840f6801301c658ec766806511ce1fb47bc802924023dca014d5031ec207b4b1d8ecd0026038c06380c500123a347b7836b06ea00a47b3804103fa2552014c24b277d005ea818f611ee207b400980e32c7640dc766401385523dd400980170a2e0bac7bd401785523dd4b1d8ecd0026005c7b081ed1ee207a40fb81e71ec6025c03981ef1ef6449c0c1401782463de41548f75002e02d47b482e52c763b3400481f702f60d5c16187ed23aa0a1c14680070d1a2b9c9548f7700523dca161c1231ef20aa47ba963b1d9a005c188920100fe3dcc255824588861282091c01305523dd40918f6103de1aaa091c2a90afa3dd2009cf7903d20aa47ba8017016a3da4172963b1d9a0c440098f73008612ec4aa92f701261a34a628f76802709147b580991ef207a41548f7500e6005c05a8f6905ca58ec766831100ca07dc221801323ee024c7bb8511279203847b883031efe048c346838925ee12ac8964123816a3da40df86911ef9004e1228f6b01323de41548f7500e6005c0fb82c50026128c9e480e109423dc4181838880270b1442482a91eea14447bb80930026129434682c2802758ec7668065002e0c440f480b51ed20b941548f750a223ddc04988031046145c7bd93f510b60c5c20780df048a3dac0fb81231ee20b3c3d0840d06ae0f0c1438f6300264f140cf42cf802e02d47b482e5062258ec766806503d20aa47ba85111eee024c405887f0a323dfc06f82451ed63a3438086cb0ae615ec79d4123802e02d47b482e5062258ec766806505523dd42888f770a2e3dec9fa885b1222048a122cf7903d20aa47ba8017016a3da4172963b1d9a0c440328091048a411c9ff91f70d1a21548ff92011ee6110c162939729063ddca498f7e858b58ec7668f7923fe48047b982a909863dd2161c1e9002e02d47b482e52c763b34188806527f907a60f48f7b0a023de20f4c2a91eea4c542ba8f731ef258ec76680bf05523dd400b80b51ed213f425d8f7703d22b9a154cf79002e02d47b482e52c763b3418884b509fe5c8c3ea41818b8606c205ac017061658ec7668181060e3dfc7bc80b52a463dd205ac2c30302005c7bc82ff1ed60c44b1d8ecd1efa12fc15482951ece4e5c05a42c383020c1c7bf80171ef2140c17f8f6b01220c147b882e101a201c4188963b1d9a00240fb84ab05523d9c12596d71eea3df41618f7b051e1a3424c829b02f63d840f68916858758ec7668065001207c418a88e7007622c424e42a9808201e43fa886106f902d612580172c763b340c082ff1ed60c1c7bf82e101be034403880091eee1b4c05a931d1ee6018401c844308923dd437384b70d1e0a546ee41819ef201c400b830b2c763b340fb8f7d12a6))) (q (ReplayFast.packedGroup 6 0x25f427c936901520734092817726b125f62f581d309f124fe23b96f10d0a1d2c3328fcf26d6570a3bbcb730b42338c8d88ca50b3a333c49f87710eee33e464989458bf238ec5589188927f527c667894519f120363b9909105425262196ccc1199e14ac3b085a119c6280c5038ca50f16260c48d891912460844109820d117e21c48ae88e52336450c2b585691e3218e40268433026a13fc4068895102a1f4c473831312120a0c196949c8e4712243914917ad3233c2125c5ed19f21d742d0891719c633e45018a070496251467b93e3220e04bc49f891b1232248c17a8b73117e4574472897d196a169c660852b1422260c8cd8639159e15ac0f18109009a03d493c80c292fb12ac0ec961a928b168467187cb0b621e441ce8cb5075e324c2d48ca5284a3302125c91719f21d141258cc1128a33dc3b98cf10b6232d42448feb08ae116c3428cea928b16846718a03140e4f8c883812f1306248c17a81e311ca55b431c8acf2b61092e3a487470b4215743148cf9128a092c5b94945927e16a467b493f8b42338c883812f12461bbc4729189270a329248bcccf0b3a245c67b493b84223c2248bc917194a333c5fd86ed19d624ecabf891f8736247a49dc7850b42338c67c91a7126a23948c48b73125f166c0ec491f87ba213a48bcccf19f21f442ce8cf72c1e04ba488c29904b924363be9065066e100cac149078a5a50bc2dd81272b2916862d08901045a241a485d18d19f111263ab8448920f168411dc5e31202168c11d84f509e2016cb2a49018f9e5c022d0c7cf0e4a168467b85ed0dde24043e78a051412186caf59358920304bc67c464388ee514a2d0c5950bda1f3c66785a10b56330465a86432d321c9467c86ef120222f4a9a914319d6115ca2949018ece2ce2321d6010c861f3c5028a0912021cb4309861b26b203f48e34901ac02146c91a48f5860a43f41e348eb88fe016c89243918dd255620a5c39114a6052c8ca48a58caa1bc434f442183ca108244ec66129b6076244dd0db0e5921fe02f937a90f309fc18582b490c70b2c12e4305860a0a72430c1ff0819216e3748c3690b306d4a174855a2f60d8a428c3f1109f0cdc9ce471d87ea1c74acb431d846a0c72425c5dd28b521162a09390905313fc2914823980e58ac62b481d82ca1d2c560481390d61b9218ec31d085d204627f926e900b078410b47f18e9a0cec19c968c8fbf14742fe91aa8fb70feca6193588fab11bc34547238ed64574475940a8e3b1f24214842707fa1ef2385d2fd09411c0e0198037271211fa380c05b25891bf6854878a8dcf13e42ee84e909e50e861d096c48db3142c2b184948d8f141c9e9415f82be13fca6446af83ae015c0ea46ab8126510a353c0c5019e08f2352c2912359046608c95a08d370cbc524937e8caf04540d8460d822a07d40d84605a5fa1292300c7952875170e38385858ef61f143de45818c7655342dc457f8be650042dd457bab3639aa286c4e325b5135e347856889a719bc0b2449d8c52081c43b449ba00a4a4224cc5e726e9124e3e7911488931f3c4be441da68a018496e441b8e0e1ef21f6c5390a7a5bca1c4c7c50632439a1c2d7051c364da423a963286ff580c8b8959c86fb05bc19b957286f71c2c964437588f2155a1b5c79509f10d46197839102960d421b4c32f07224e721a9ce1f0dda313218bc32f072246b218ac4f909ea11142744311a9a60f1a17fc09b0a264f9a175ce210bf2390a167c13115e90b161009280858757c40ec42c185be21641a242a9a31a0a3e298969c84970f54125428da31a0f8c4928dc711120a2e377960708250a261ee8dc6850f561c0ec4253a36e065a125d37722a640b4b2441fd82923f3a0fbc6ed18dd07a61038630833f00e433782cb02cb138c37241238f2a13c208fc3d5102502fe28081f111cd02f618493ea816b03cc20d40b3837624ba01dc10906be1f7a00bc0f525cd004e02d96c2801b0014a3780b321fa4c6c00b8005016643f40069445016900360028017001a094c038844b0a2202f425084ab00520a9c1528197016643f400980fd015a00ec04a926703ba0a7c15382a528de1a3436582f900e24fa47ec811f114a02fc7eb8fd30a061bfa05fc10f017e3ff208fc7ed11ee01f476f8eed1dc619f436340bf904222940cf86ff0dfa140c3029008805302541ea8028817b001405990fd0932157407e80950a22499c0ee8017054e0a94009946f0d1a003436582f900e202f49f48fd9011e02fc7ea8ed91fae3f4c0328fff01e24b6205fc10f02c6207446d8ff90dfa3ff205ec9f70411005e00280b321fa0a9c1528017032d01ee0769716801b0014006807b01670cdca3782a5054e5bb436f80b3016b4e1c1e440b381fa51bc04a84dd24ce07d40cb407b801a0cdc15283850e7a4e84060946f0db60a94059807b1ff502ce1528ff480f70a7c1528fe7000a51bc07e8297053e0a94153807b00821c8ca3e805b1ffe2adc7fb407b8db63b9c76f8eed0d9603f439187091dd251f4011803b00b612a47718ee50cfa12b4800400da8de0a7c15282a7001900a605596e2802f51bc04a81f524d2137498d4013a8de13ac7c8400da1fa3fc434680b305ea3fec7f38ee11ffa010435686db1fe64c8c7fa4005800a3da4a71963b023e005a002cf6f000a0bc47b882f31efe004c7bc82e51eda) (q (ReplayFast.packedGroup 6 0x6c5408a3f2b5a286c3b180d5018e1e2c49188e50056082c0c580d70b4616441ac823d14ea44642f48a770a764e9206bc02b041628fcad6801914361d8c3c5891b117e29c41408a7701ae450c53a40d7947e56b400c8a1b0ec626843c589251112248c47280d701aa01c40368597128e0d642068a9707c6371c3208aed1e5a41f4b1b8416805728fcad6801914361d8c3c5891b10ce53e4093916d13c600ac0a78a70805753e40938a3f2b5a006450d87632a7d006e00c8a1b147e56b44d0806f00da00ac339801b10fe52c435d96c513c51aee3b1878b1236219c038806d064e0d144269230803719cc00d8a7100321aec2c88a748d7728fcad6801914361d8c06b80d500e241fc037901f06be42c4206878b12320d7403990bd0ac6158486087e3108e496c3db864d0d762a1a00dca3f2b5a006450d876301ae0354038806f0056006c2a5847f20fe407c1af90b1081a01bc80f8073217a152cad680190f16246c45f828114ee251c2d98a750c26158c8604f8b83fa08f251fd4bb147d2bb6039807100de2bb251fc5b101ae03548a3840d147e2682576caed204d28fe8a3807300e2006450d8a9707c61f2c51f87910ee63e2c5434a5980e25b7a51fc07100de42ba4d0ca3f14b21bb44d04a3f947e3efe039806d2a513ea67a4874b27213e4e1e984929eb70b2c1e64f5380be5a42585c3c50ea11c761e883f52bca1c72510c7610ec6288218ec3ab063927064e08f5b161643b27a7cdd70dd630ca4e0cf5313823d3a7c3c7552b0a55aa3edc33b1d99161620594c287f71f6c1fd85849eff100c20d4bd3806a009c9d792b11f9901ee86b90c90a16432482d90d3204a01ec79b4bb997862ee43018bd29efb1e4c3924f63812e549a66ad5fd1ec633527bdcfbb0376416a79ece4d0be6397a721d09108fd28a672182811c050d26514813106912c6e58d80111e793de672f8e331c1e2a2473b4cc18ec233027bbc4fd0a4248940514f75a202156a7b9c9b120993dc62988d6688a3026c228814a8e3f1f1c38f4f6f8ea229262a48547007111462288a489edb140c29346899eae508c34447ad8c8a033406485770f5a18c27b5c4c3272d0c4618883ce9ed306bc7b3c5490249107e07b841e9ecb02649984d2b811e47ca687cd0f1a7e12246954f6399ce180c66449cd939a39827b0c5f30bde36fa7afc75725a13d1e881910b2b3927d686c89f521113cfea4d96f69e77140caaa4f2bab764eaa78fc74b0dbd3c163de83fd0f7d3bfe33385829413118c5044077807e03b403b4eef81220b8c8fb4eed812202347d44ee98f9e178c773c72d1dcb13d407e89489dc71f14a074ee18e921d34359494989ea25242784edfad4e5ab276ec66f04b93b6e098942e9db31d942f987a890ab215420a4ed5a85250ba18ac79d06293b360b9839b27413a363df88e50bda462273ed5b523013886af180390cde5182420c6c329ba550a135c84104d537063268688841f083c8e84db3ab7a16ea6adc4152446487a67cc0350046056267bcd5b0d86360a678cba70d862f6a42fc1ed10bd241681f9033207640344828efe99d7337c5b8821119410bb617882ed20f10d26a14834899c73844af08bda99b30474a724ccf8a62180c2b44cc18ec61d746994cb5ab363962652c13d029a00e2452c7651149252e0ef894a99270bc495243b78ece0eda4e0c4b3138127f63ab89fc989b024480d4bfb81de01fa4afc50312bd28be3a58a2e88bb19cc22e4b7389663b5259ec5051db9092e39f824a967313fc76d441b8f8a106a580c5e72d092bdea1894568e2f199c38b4af5807a3caa112c3970449009601880248c1b071430646258ef6189256fc08d15ed2b5e0368e7c956f17949ad4ab187aa5b8a423c75f108d28be2a39682942f007c92c4025803a0092504c5dd2d51281e3ac96ae940b1f14b3f41cf8d96073a226c443089a156a501cdb31b9617e46e04995a25a13d2497c3d12bd10b162e582c4922f01748c5490b83ce2cf236cc06912161b6414291d89217227c3fb807690932064424971926190606100811503960602404c5cb22550c0e18186db26851dde25794a28c0b1d1c83b45a183e21e8c404432da9ae4312125c7450e9a18120bbc24b0f8a05dc3bb8cf7236232941969657199d0cb63bb8cf70b42338c1258177065a17b431d88e3123a1e2c3af8916865b092c3bd91b1194a1ddc67b87c502ee51943df8cf107ba1d7c3c58925111257bc20b424b849616846718cf9065a17cc2ee8cd884971684671877719ee092c67c832d0bf2333c2f98cd90a8247a2196ccf902ee1684671863b0eee452467b42c38e8e40a20bbd61b236232942d08ce304222dcc3bb82c31982169c0ec85a119c646c465282c3198208445b981490b4e32d40bb8ccf2d3233c44ca891922ba0cb423b8fce865b168467185290a76465c2f78cd8858705dc66791b1194a1684671821116e61ddc67b8a051412152c19685ed0bde3364928838502ee16843bb92bc82ef242c46988bf236232942d08ce304222dcc3bb8a0514121644660892f0f8a1dec2cd82c319b214b4140845728e227bc2f681770f7527be2dc84cd254124be2d08ce3236232941088b730eee24ba485c77719ee246c4ca8cf12d32242a4cac77719ee1d7c3c5497d82d6065a3bbc7cb0ea6445c3bb41778bd6479c342874b0e9a) (ReplayFast.packedGroup 6 0x1ba46f046bb8e0e52ca2a7c0190cc2138c37282cb0a9e1074524454f8032138c33086e505962b042a7914d077a11ec23492ea8abf11e40cf454f80322b040d7939109c60f0c40986e3224e029ca7e449b9a32590461d443f867e05b47b44417874a44ba1dac51b250d0d661ea94a6869b21dc1da8fe484931764309874b0e8a173c36b814e833f006456081af033d087e3a88219803221aa0aec13b027d053e30993bc827f00641a640d98032054409f40d58866117a00cc43f0031031e7858f350c6e3cca058c5f3120d01ce10f80b1043101c6295883480db176c9b0404f8eaa1842015c3d52955006e087801a804f13fc247401b8b6a067200cc01b0736006c00c802700560ec4548402b8036009c01580270032286c038806d009e1cea037c25f2429013e00d802722b6013c15593451519013e00c8a810dda269a015c3a513c5009e00d83a5004e01bc0158fbf05560ec412f928d00e64fdc2d38aa91572279c55786bd10b9009e013802b00de031c2d38ab91342258c3b185ad06b208444d0887b1da5009e2d3802b0b5a05549a280268057006c0c9801b074a00ac2d6804f00e6166c0c781550f8a036406a8707292e1eea039c59b02b9018e23792dc805701bc4d080c70056018c2cd85ad029e0d62031c06f0ec600ac4d08063049225ea015c06f0eda01cc01580639342006403185ad22060d6448d8923124a08444c1882d11ca222420a8419267e19041f083df0a025552015c07300360e94063802a80e7031c4c4807300da54a44ba9463123622fc2cd939912d1092603980710d6a4fdc3778f47131d053e4c48b3715b24fdc4a28b4a8057282c2cd8131005504d64c180d78d324f6a063c3b1003501be2d6893d00362684031835900de031c2ae85b10b4e063c51a8a1d220e1d8429580d71236246449188bf22ba23948a1804d029e105c2b4856b231218e478c820d0866058440b881f101e1f5c44f813506524cec189414f86b217bc512814f289225620a7c01b2bc20e944ed40d7818e006c8cd88c51246441c1d88a34818f00644db406f8326006a013c9ab0dda2aa200dc0271342031c0a7835901ae006c54d8761220e248c472806f12c608442a7918880df2a6c883891b10ce01bc0368249032e049c0a389e702ba45b4a528a1c8493082c0c582492d8a279a124ca9b220e2494444807100da0d0420c804f0616157c50e8def2429006e2cd801a81af169c00d40c7804e006c51f85a71571009e00d85ad147e031c06b8a0b0c2e28fc1ac89a1018e035c5058027003601bc036911d20ea166c0cb841515b2049ca3440278eb20354038806f07ba0e0451a83e316965b141e98fcb024e051c0cc86571312251c56c802706b245a40de402781aa009c24d40c7818e0d640a7c5ad0035031e4d080d7003601bc03680c7041608442cd8197029e049caa040c780de01c4063838107ba18d406b801b1342166c12494df29421d6c2a7898284934d544f540c78c6a035c00d80c70492166c4f58a21082e153c30bc1472d89153e4d0807300e201bc036911d2026414c8248f0b298e48c2124c0c71342035c00d820b0422166c0a7c06f00da27ac4b48147032d031e037806d220e14ac48d88bf0a9e049ca58852b220e246c45f854f22860134093892311ca157431a80d701aa031c037806d082e19040a792010fde203c0cb823d03664b8c09a810902163e0c0e3900e81af006c51f89a100de01b41a080d7024e16b41ac804f032e166c105815d0c2e17b435d855f14421e2c4928889049210522afc07100de01b41c0838707ba0c942af46bb803616b42cd834102ba52944d08a3f0036035c2d6806d00de049c1ac81970b36082c30b85ed068205740278071146a0c9c0f983dd0abf157c434461780e201bc036863b11c223a44338889082a10641ee830b0702105c51a8def2c05105e5108982829f01cc037806d1de6158c79840d7803628fc2cd957d00570d0456c85ad02ba466c463886f294a45b451a401b947e268400d802b29f2105c0a794f9024e56b400c894100e601c4037806d14e2185c1ac936f028e547c10891892026414c8248f0b01ae190428581ef0866010c50d80f10db1185e53895ad29f2049c00c85972a8229d220bc02b29f2049c51f95ad13c6105cabe8a70882f26840158a3f2b5a168c1ac94f9003201cc03781490b22547c53a82110916404c2b1905281af01c403783811df60f7400c807300e21054442891d2dca1e2c3af8a86805701bc038802b07020f7410589a1147e56b400c8a5901ad00ae0158a71041628fcad680191342286c20b801922061aec9ed95a91236278c1ee8a97117e185cb6296a114e9105e51f95ad0ec600ac10589a101aa031c039806f06b208f44c185ed0d76278c500874f0e923f1a015c20b0036115c51f95ad0032105c50d85a30b22440c1ac8a750056248c29d88e5223229da20bc01b08ae01c403786050b4600ae06a80c71f15006e4d08a3f003600ac037807107020f74302841714e2082c4d080190f6e44742cb8415166629d23dbc20b00e608b41ac93d90bda460a20bc9a1147e006c015820b00de01c41c083dd2b5a00642c880d7a6aa29d2015d5ad29f200ac53885a30ab205241ac90510422547a015c127005655f44f1402b9df601bc038860500325284503877d14ea284454b401b8032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2acc89685170b9d3b8638786b707361e0414b83f912a6176451791e90c2a3f1c36b4ab3852e1e04b834a63852e0e6c35b83dd1ede061cb1343f78e1a08942d68386872b1ba45d84225872a0c7c5598f1100a60a5c3c089531ece1adc112808315460fdc53180e08e1b0a5c4a9870d28ca21dc20584090d6a145cb4a80e0942f32e43618cee870f0e1c7708781052e0fe450b95129dc30e1c7708781052e0fe450b81770dd2332a144c6ef05113b8677083871fce1e0414b83f9142e4f727f3ccef142f0e3c50b4fd39aee1b0c6ac4ee1852e463448c915d22121d749f183b70bf20f743778ee11fa61ad27ecce610d86374a7ebcdb10d8638427e9c4812176056c2b74387870e3f4a7eacd630d8636627e9c781052e0fe4226c3911ed10e1e7e986b707ba0e6c3c28781052e254c7b785b3031a061c0408387212e282c2f3844c9fa71adc1ee839b01123dba35bc39b052e1e044a992630d6e0e04770851902de1c440708fc7955a020c5594f5187360a5c3c08f6712a63d427b7c29715660ae4185825f1edd3d4e10380e09ea31d64197835115463d4a1c1c5310f020e0c301874d1ea13efe9a494489f0f441c48d88bf1f0d3e4e33c8a109f172b9c2654f878cf2450a7a8c75d0f025b9435984810dde15a490c8f509eeb08dc05e4f738c061d84884915d1ea21a3c6674143828600e21c1c6030a620e0c1c383dd02b640527b3c33b2ba506960d28f669edf43fc2094f69ad6630827b2c33700565c4c9ce8e4903322d047174f6385ce02fa50bd12f04ea0f4c3ac833712a61e0414b8387142e04fc55192fd2dc93d4eb7292fd2de53d3e148826f05710d4613a83509e63282c5994f2d8bf204ba795c5f909153ca67058f0b99d257845ea4f05ab3a3bee96788f89de70464aa34ed389c2048a73ec6ef04be0dfa6f0cde10dd630e2710c70527090fee2f983272df624b41fd893090b3506442c8b189a331bb461d497b87ae423a38dca030be6180c6da47198bda24022c3c7190e3603821c5c337040a08042c3838a826b527c09a83d11cf90d363768c34826b221468c87c5026a047c73e897b0dda1edc5aa85a3186238841a68c349c431c1c3e286bd0ebe48147d0497b8f8a04d408f8b9f18661bac6eb85a31b9a08442c8897b0bda388273ec7c51ebe04d2710cdcd091636da6f7c7070e4937563768c2c885704941ba803887f7219c33d834487db282c1c343ad8406162211ac74b07d904d609a83f526be08d418dc3ad155d08d609a83f526be0f443e48dd50c4a530c1fd831b046a10aa6eac5b3026a08e61e8823887f718941fd473b8e7632c2202d4650c36101209ac947026a34664d78d5c826b527c09a401980323dd2652c0191ec92d2e00c8f62966f00647b74a498032292238ec0190e392cce00c8f7288a300642284aed80323e1a56cc0191c41245e00c8916957300647824ab780323292497c019125d2ac600c8f2a955f006482f414b8032052a44dc019113524fe00c893e955b006493648138032204a3f8c0190fe10bfe00c82fe8e070064381411980320462554c01926a12a8e00c8f2895370064ad1469b80321a6a1bdc01906f50fee00c83fa8053006401440138032004a54bc019277d02f600c80bc95230064b494a8d80324baa543c01926d12a0600c8aac94ef0064ab54a75803244e2538c0192c8518b600c862c94a700645294a5980324d621fec01907f90e1600c8384947f00645584a3580325b82512c0192605288600c96a2943b0064b614a1b80325b3a202c019080909ce00c8272866700641994a0b8032578a503c0192a65280600c95ba93d70064af449e780324e2223ac01908e9200600c880093c700649f449db80324f224e1c01927d926de00c932c91d3006455b46d78032449a18dc01906350b1e00c912881c300640704039803200e213dc019220104d6442813511d21dec16386250f8a09ec36b86ed12c72d54af08bec8daf00643bd82c70c4a1f141ea91172be217ac3a1873f2daa114c07080a91aa213d422284e908fe106c46783c31ea509ee00c8a8519625784abe8b9f024e0f5488b85eb26061d0c0ed84532c5104d63e2875907a61e7c2ee827b222e23a43bd813512c61aec36b496384f623a43bd83d30eb21f1488b879f0bba04d437687b716aa30c420d821107ba100c9ed8c02826b37646e68b9f1b86084409a85ed231239f44718199123a41944b141358f8a5194aeb8dd51a221d7c09a48e984f616ca43dc7c50efa100caeb802b2d161ef213dc5af04f621ec13d89b7120e165c47486ed17da54c461649b784f60f54a09801907aa124c3a1873d0e7e117422982c725ea106c46780e10786455a13dc27b120e165c4ba49078eb23e4a13dc0191bb22a141ea85e5045a165c6db89b7196255f4883812712365124a2e88bf11a6370c39e827b120d26de3e2896893570cdc2018ecc934f08444d0d11911c6263e3b09334931358ac68548358a561dac327883492f71c1c3e292830f760f743be93db1a2125d66ec8db71e8255024b4c759233109263838613029e09249418747119e0f0c5514963a20634424acd62b1a21251e4358da892831bb45f6493d8dd63782474c6ed16a922166ec887b8dda30e2435c6ed1855216e2668f90909b0a0422b89ee908f3d3c3dbc6ed10b51cee7a0957c8db30f642f589c28daf) (q (ReplayFast.packedGroup 6 0x5cc3c18225018e1e14345868525ba1d2c3a68663163e5bd414f96a527b21ca428d96bc844b1e14063945321220a24030865f0f02254c2d996f12a720a643bb40c792a6031c3e782250efa4bd42b785e18efa102c30d87be89af17849c94225844a168c0634225818e16b406387cf15aa1cec31186c11bb636a46db89750bca25a436082251e322bbc6589107123224947b988891b8655f409384d692eb2b5431186c11b521cec11280c70f0a2a244ba46238e76089478c8ad515de031c7388e2f1682441c48c91090c452d067058bd52a6233a4544c3510f9e2a22311c75d0f9e564c39686ef06161e94311923095df364c3608d5c95ab089435e86c31b561cec7c38db895131cb4774853506421384056847f223d1cee2cb80c68a6b1f3cac9942b1dd1031e29a80c70d761cec3be87c50806575c1c5887a931f39b43758c709193179cabb846d15ce391427c46998dde5c5231fd107124624944728889041914d629a80c70c7e1aecb0f463f8a6a031c35d95fb018e18fc3af87c50d320844acf473b818e18fc360859b02691a6606386bb0a6a3c647b4463f8a6a031c1128c710f8a1bac6f78e6c8b0b1f144a985850c4a15be556872c8a6b031c35d86bd044a0da2245d1592a310da637686e918f10aa6af08bbc841b462434c91768297480c39240c7974208340a586c1018e3732106cba1041a052c3608ddb018f169c063420d818e0da42c8820d02961b045d082a90bf21d7c1ab910727c63cb448c863f07ba0f941f386f90d1e45747b9802b119215bc574853523c10da60638591041a052c5d083570d820aa42fc875f220e4f8c7968919124618fc1f283e70df21a3c8ae88e5119215bc8c4853512ee4782154c5a71b6d0836063814b0d822e8478c85a71ab9031e5d08369018e38a40a58f191b1639843af8337041a0f5488382a9123224947209109111200ac1ee828b0f4d08360a586c11742031c6e68089073638041b48e291cc2254c5e6953119be0d447a796c518ce049c8cd88bd0dd63dcc72e8cb31c81031e5d0836902961d7c3608f1906ae0e6c0638ddb1b32384471a80890a560834a6f8cef0f1655f448c8925024e04cc8ae888909ae18a472785ef168218fc2b591ef1e6908365d0814b0d82376c0448e351e32366419b839b12a62f6c108953119de5b141e983511e9e263c093882f11c606f488c81991c9e32cca0140c797420da40a58ad5018e37ac106910727c624641ee8f730e7508362fc848b175905867e596c50332569a063c3370736052c3af86c117420584a6f80c71962332c0448a8907ba5c4c01581991682335a063c3d5066e0e6c3af957d0f16049c0998923124a239444484d70c5243c478891b3025e452cae28dc315d2082c10683e50df20ddc04480c689af3efc01541618736052c3af8ba11e320d5c6e28dcf0bf2135c5b88ceb23122bbc47088e311be0f9c45f88cd221205826e7c39b02961b045d089531b6e332c04483511e9e539c6288e1f0dd632cc7184dc5abc237145dd4ad5866e0e6c3af86c11e3235746b58d770112135c65095e117222a241ee9713005606645a08d8289af14ac2fc875f2d8a049c4c7919b126622f41db915d09ad2a262fc852b202a2a246e78ad49baf2a248088aef1b9f049c0ad94b09b8b17e42958f511e5932ce52493910bba138c5d7cab312910da60a586c117420da42cd8dcc8e7700ac6fb4369866e052c3608ba1044a254c1cd859b2dbe4e746ed829107ba0da46588cb32d8a0d4409d8c3316661bac10c8dd686d336a41a0873b236617b42f9935d1b85052e5d082251ce2396c78c814b1c5e17e46c9839b220e4f8c49183dd11ca3d948c48bd4829716445d08225066e39c43ae8e5b1e32364c4a98e0b175e33a41c7912f2d8a0f4c13a826f024e539c7248a4929be052c5ea95d51c5d052e3c1875929be052c1b48bd525fa0f74108958d27452ebe1a08f0b07363d941ee93e3236638bc2f685f326ba39225d0cba10d7a08942cd8baf1c723e1c7b74c699492175a5d7c2250d7a31a45d0859b175e169c35e82251b9e0f5419b86bd220e4f8c7c983dd00560a3c6fc4baf974237142cd85a70d7a08947e985f91f262ebc245c21109153f4e35e82251b9d371635e8f19044a37127e3c6bd1b893dbe2d38e1698d31bb46344dcf8dda314a6e2c6ed18452e8611286bd0d86377c19b839b044a1af43618dcf1e32357c8c6892311ca3dbc3ca87971f8e36e42fc93e323120f745d096ab051e37127e3d39d07ba46cc2f685f328b637127b7d18d1246239411286bd0d86373c78c8d5f1ede36e42fc91891742047c7c38daa9edf463448c9109066e0e6c3ae939d07ba583c3d343f78f9e0fda7a8c68f11913c661e883f1288d3c46878863a9dc32fdcaf08c429bc71b0473846b1939a390224fc70f093e1ac267bc0c9019a18ba559c0c91bc5298e38287248eef1d5c13d8a9082c30edc8cd852b22863c642b4856b02c244cc3bb4a2f87fe1004070415787a6052a0a1c15702851c36221952a8e031774a7e85cf014e292235bc4f10e0213d235ad0171bed0fde39680fd09b108961448224870f1d742f9914a87070184b224289852e05cc1cd9626844b1c3411283872b261c341c183f71ea2285c14486b6870708941fb8a631fa61c347ea8341070e0a5c1cd838319ee17645178ee10d6a) (ReplayFast.packedGroup 6 0x281a4bac975181a1ba460849758dd61bb46a3486186620f4c89786b910c2450235cc33107a644bc9a183c68ceb017401c431d866a04ec1eb8675073e25ec0fc831f0fa2254c044831d05760a5450b80e0866b04ecac3813b0b4e0cd44034601980a1bb46904335ac3a0cd490a86010cf657ea300c3352422587219ac0c72c462e0411dc6ed16a104ee09d823b066a211a2e6c7610ec634ba19ac5cd027608ee4a98b2d1c3625d419a862c82771804a5786b902761d7c11d46b98c02211a09dc601027614d2300c13b0c021b045bd46018b9a04ec3008763047708ec23b94ef024e1ae2300c6c117f1173636086c30276263a2c2c1310b8908ee11d94af047616140aa83d50bca1f3c9b288468b0b08ec300823b0b9a031c678423b8d8204ec5bd86c10d8604ec6a687cf047617941ea9365131d08ee11d86c10276161211dc6c10276031c6cd823a9a9b1b0409d80c70b0a05546a68d9b8ec644fc0988b610dd62f726a6c155047516162c286eb1c2534ce3e789532b261cb43898aa90c362ab268dd1e703b12fe60638bf89a2b34543758c028b9b402c2e681310c0133c6af08b789847366c3758c2297f335343758c0e96f705dc3758bf8847757845c1413b827608ea50bc70f0e5108ee11d88468a3b440c4928889124623943b1917704220f7c1f092310c82147c28e91ec893743847a28f4309723d2a23ed6251e6612dc862423b847604ee32f8441027510160d493ca8477254c24d840504761b0c24d80c708fa1d8c3c5892511123da4ae387cf1df63d1a24dc155093645bc09d449b8276168c11d96990d86031c23e849b18422d7c63395ab18ed126e06386c308fa126c4b48ca119d656a450b496985b2485224dc0c70d8611f43b1849b1b323f64aee8bda89371d8c3c58925111223e47b4423ba34204ea0d5c86510e2451209dc13b212209dc09d9091093606ac3c2969904be0764063896919822e845bd87cf0e4a1bbc11d4ba1998a48546944b7b8f16248c4728b7b242a58425bdccfd1a3e2dec3118d1a92d3254c09d909128a6018432f87550efe386c56341ab827652fc3c2813b2d320764848945303561e5c70d8969018e330412f806108ae254c5d0846912ea28040d7914092d3386c67841ab8f0a04ecb4c81d9035508ee09785ed047506ae70d909104be514c03084572d32031c67887250dde1c3c0d58cc10f16246c45f914312d234ca0d5c12f0bda04b40638cc103562e82678c9532122514c030865f0eaa1dfc563c73b14ed25a65a092150a56334a40dc6eb02ed18066d686eb1855126e09d82b58eaa1804a3341ab9c36254c4ba8e45149206ac994413bad320ad409d89071c610ad656382b502761a340638cc108fa571c3c589192212126c0aa822d1036328438c94f4903705542f283d5227e049c98c81d503421f3c4a989010c1302a4163449bac3a1e2c4928889123221c4884891b10ce485424d95cd2d61126e1938bbb16be25dc5c882611e8e56a4a7a88f9228a143c079860929190ad656380c70276330423a83dd13aa584c063847d064e0ad4a1b8fd7026233c209dd6990936254c1d28759066244bcb62826f04ea04ec5518ef28937206c50b95c7018e1b0c24d481b92d21a346fc8ac7103537e61ee8a431b8d0ad61d580c7063e11f490a918d04be2464a3682b4958f1b0c3db481bac3a031c40d847c92d31a34063896908ea1edc658881b1a2125a634680c70d8611d423e961d1037463448c88712212246c433855d064e48541a38f692b3a53d4b5b914503de5b0440d948a88fb30343758d4688eb2b1c18f92b482eb062c0c78428818f031c0ba84750efa254c23e8df92de2386c505896902d6100cb7a4e4592a615ba2c2cc2b0d82311223ac17508ea1f1c2f0877d12a64bd42b74475873605d406385851c8a09e4138877d0f8a11d47b3829f0e5939160ba8df9018d16162c28e318f0a16ca6fcd4b30e2610243e2839b0efa254c34395eb0e9a0384205c40b2cf937be51281da9bbb197ca4c84432a711c56af580e08b0b16140ba440988121c54b8a4dcf8c3e4c4235cc6b90d1506960b581390349371688483b68f67132c57387b3254213cc06680ac9b5709dc7e64cb384f209c401c42258cc619940a14175844a16b40ba45359bba1bac61a449f8e8a498a0bac0c7044a1e140ec849f1c361f3c4a995930e5a3ba45968535064214544ba934506f60aac0ba8a2f2ddd127e3c094530cbe0a5c234953921221f3c39691f114c6514c03087830cbe127c3aa895314364c947744ad58eaa1984a8c4225818e2b5411242f7859a0bdca90447592a611d463cca870d092ef6b28872482df05bc200838097432d04296852b198e1ce4296852b06922eda5a0d1b50a992b564a98ad507092bbe27986e709f21454576c7950e492b56a6d86630e8a1f54044839b2a523d9c2cd829f2e561ca2544c0ad23e25b4a317c1af0c5d279e6d895e1174d25d64a9877692d31d544a98a87152e1a123bbc039150e1cee234868485331a2c23489e6844b1e140638225053216ca311c5f923110a664a98289ade211dca7786850cca2ada112c591018e08943c1878503b2254c144846908f6282c70d839b00724e742a2829927b2081c311851b2d7a1984576462392a61c94394879506422ab4289894885334e5cb5294830e4a0c843ca89488513))) (q (ReplayFast.packedGroup 6 0x222449188e50ef61f143758b57041a31020e7cdcf0c3e073a161c7630f12246c433885d22da573412f8127212218b44c982c28c5b217419387630f122494444891910e244241f188f91ab656748a2865b084203cc37b86f5048206fc49542c384be42443b187891236219cae6832717c24abc29682c31795105e3b18789124a222448c88712212246c433896516da2ed48b683e311f2356cace962f2d6d0b0e21f8298827b0f5409e426b829a04a43b1813b0f12248c472826b0b2e1ba4375963518ce0844ad48c770ef61f1406b426b8b2e055206bc21101ae46220a6c44d04ee04a409d8591029a1d8c3c3891b10ce09aa0a6c44d0eaa186209ec5eb029a346a094c129120e04f2094c129027a0b0c0aa862d04ef09dc20b462d8ec604ec3c4892311ca24648ae9109124223c437486eb100e58d46288c67137e26ec10891891c7651ac91886410bda17dc2fd8c7707be03dca32919d0de631c2161d16f027b18b4161813d0cb350fc1fb413d827a0b0c6a38e308c5b0b0c2c6c7550f0a0534b3981d8829b1d54ac394db08de1d343a294710b1904f62d1862d058604a409d8a170cb21bac5f887630f12248c472813d17ea46242f78bf2827b11dca5e806d027a053463c46598dd62d3a316c13b10ba097c16187630f12246c4338cf122d90b0e37582c30ec604a409d87890b5a1ba43168925111224648ae9109124223c43e78f05100e211c6288c770de65a6463842c38c5a1d8c094813b0f12248c472891b117e055416186e916e2337c6658ceb197e450c8c489a108ae17b466b81cf0c7f177427842c382aa18b43b1812902761e2449188e512324574884892111e21ba416195e1179a2eec32c8e3b0de62f6cb4c8f28858738046f58bad1c76462470885ed0bde1f1431f81cf058637da316c5a31cea04a42d3862c8d432ab4395462d8dd21bacb1a8847137e319c4dd851c8a2b50fc0ed426b8dd609aa1fbc73b1dd2564c9468515155a13a41138615120109ae5f58b532b9a3062112c7dd1191076e316827714bd04a60ed81290ec604ec3c38921123223c48ae9639044a2dec3758c19182e1f9c379845728a6308a123c47700d9076e6a3963882530fdc0ed813b089a09ac3b187871232457449088f1123622fc0948c9d1932326c8a186f308ae514c65141298ce61d8c3c3891922ba2484478891b10ce45b4b01825f00961bac84886a12b9a04a46ab8d65148a35b432a8489048e5992350cb89171a2e2c3798b9284d7113413586eb17d509ae09d87630f0e246c433916d1a66580a123c6a10a664fec123826a9b63147c8e84d9b8e9a23d21fbc3f71a8f536c3a2874d2b0e11bc3aa8b2d0b190fde0ed85a72a1a1ba49c68d6a858f0fdc1634609996642420edc155045a076c2d687850f9e0764a1f89010c26186c30484d883b70f540aa822d1a8e2404a1f87cf0bca076c0ea80a904020b1a6a3c127028e1d8c09d87891236219c6a34d4d8bde27ba6a3c6e922da3282699c25f19e3049c9794cd9a25604b2219c15302822a1a0afc43302bd333e8ac95c8844b09dc1124c6984162402608c6ed17d530362588f3697f3115c34546f38a561d8c3794bd3826a36c217cc2f905391bce32a92af09121a841ae8f54891b1954379848d0d392dee3758c1a960311dc3454225a6f252f411292f282bb0cc40ae4405867e10121c5c40107150f6e1ed8bd295df03dc7b64acb8ece333a381c02f0e05086e07a821a902303b44084a07819a281a554c1351bb517863e385e08e77198c39d4a8d86f2336229ec53d16012a261e1908c82230444565403b80d200ea355c06b0d551a6e3ac869a94eb043c9774a7185d23cea0afc4b502bd1c0e010870294a703ccb98401783ca005a4b8c9711519086e0f2821a942f52f449f4a0781a629d24c7d5e514e125eea0b8541153523267b88d6486670e9419988c884a717ac1ec83ab0456094a464ca53006604fa3d8c1a72755196e3788f4682bb0e941e9815d2d8919663b1878b123622fc4bb8973175a2eec3d8852b228604cc095906b0cb61964b3c47b3824e01b23d8cbad23362eea38acd21191e57845c046b983fe1ec2358d0f10d61080e10282030f7d0e26313929486ab06b4634431d835a0c742e9874f20590c760d685d4852b04b427a413b82760c742cf8155063a0a541aa813a863b0c7409d86b9140a1f144a983851c360e241668715067e101c0d483ce8dcf1f5423794db0e5a47c433186e68d731ae43d9831d0f8a48cc69947b382aa1ae62e6831d0f8a254c3968389140a2ab420383a50d711c4627986e70996137c89d46d19c1a57845eb45cdac7e588c40343698ebe173218ec3690eaa186418e42eb85d617ccab0458d8112166c3d94369852a0da418e89d50da10d562c688c8863b0a5409d831d06aa0da61b486bd2b8d0da61b48e70863b46c4063829502760d5418e470f835e559a368c0c706390d564a983850faa11bc01a834f95de0cd602c8a8882a30c7c15e82bb1dee0c1c79240d982a209d413780d8852b0cd496687cf052a254cac9872d0e1e2ab43688aa882a30f6c97d835502a20cca06cc3db01b20ccc1a7449788c6125c265433582aa0a5218ec31d08990a56b4c8294863b0a344ba4295863a0cd409d80c7074a0a522d0c50f0b410a564a9833107a644bcb6288612282045438882952b96) (q (ReplayFast.packedGroup 6 0x1c1433396768d5b26e48f64583a806160c32b43a595e2306203dc3a500f5160e06d82cd0b05196e3768c4a8c2f0f1c2068583878e07fc1e64553a72e4a7c36f40df81be0a722a1c3e31ced11569f2872487af0dec3504355977612245ea407b87a601ea17cd473007101ee30b807a8303037cadf407b920e0e7c1eb926b02ba060403d42779bbe379435e8aa883030cc43ac844f08865b142c18277237a13ca03dc90707ae49ac0ae839f030201ec13bc03506621de42ee85470b9e18c406f851b1e06218203dd6c502fe06340c5818107ae049c897825f24d6057401b827722d60cc417c839f01b640b41aa88611e0619b437785430e8e1d6c22a845708c616cc3b988f500f50bae356865a80f71ad42a988c3117a23bc88482eb0e3601ec3ee8d1911911f763ee89668e3757dc376871a85d71e941b486b105d61afc32786808d6b1ad45e98e171be638247088dff09121afc2f790ee8d6b37a43d28931126a22fc472807b0d6a1f7443588c88fbb12fc7ae8f4c8d6b43ac84a86390d2628a22a1d26b02ba0f5c19896c5237a1d6491c84f28303166c1eb926b02ba0e7c17c81810e8a150c22b87750eb61d64b628037023200d41988a9b0aee1ad481487788d6b0e7c935815d006e0f5cb628127225e097c13b916b05f2036c1aa88611e061bbc3ee86b52a7e261c4a347dd9256154c45e910913261f7473b49938f4e1e949858d910be656746a1492b9c0e24ac6fe85f31c391ad63c3891b123223b445f91090aa6264c70086b51c21264e37686810c9e31121ebd26b02ba00d419882f9073e0ccc26f886101b61de20c0d26b2d8a00dc08c83310eb251cc91c83d7024640b49d581810f3d261e36086c31c1524ae7038bb31ae2387449d8d2685f309d49f842bd857a0be415c48c986d237345548d111aba24ec5cf47e1809e3b7a2ebc5d72bce401a3eec6ed1905105e9d4837b082d1ece2338ed31ebd1de60d893aa8e3738d438cd2271c9d1bde27086e48deb5be410c46f38dd639e2369d6bf0ba11ab61758e530bde38e232dc2eb1cc915eeacd857b196a17bc71f465998c61bb4726442f845610ba2c4d021216e0d7c84243d782fe16221cfc31f073e0f5c3e8842f03165b12316d067096a41822fdcef51d9e12c477c80050bf606dc7ed461fa72e520c9ca45fb9fc212c47f1451d8cce27f2161c4f1272e0b0a28ac03508fd11362268f168937179c27b433381361384199448d86ee25540728fb688fb11f43488693219511f6840868f21151136840843f896a421220bc6e10dc6026c10c43f780be11fa1ddc6ad27c90ece85c902306be421a1b4c71b14063d846e9432d807e00f4002430781da0872161c49b13810a6628b824484d743cc87486d3214105860b0826b097e12e4797426b9e6e12ec861420d9c6639343018e7683e711f40f941cf865a073c7e88f3283e73cdc86984b52191076e3b3953c839f532c2568f2e837b1ba46334161a1a63ccc25e90be827b59ac3c44129a5e611dc2f396d909f2016405680cd09d2453a074c1351971035e3be81f2809f035c02781290cb1013e02780e901ae04f451981da827b035c02780e91a0a04a45c28d41042204ec0bb95e11a4a164423b8b011a62097c4d083b30f6634da094c785027a035a074c0e90b2e03a406b8515009e04a40b086eb16a230145f49531180d0586074812901ae013c0b08cc10ef20da20b0c22d02761e143c489190dd645746028c070b5a240429581d91a2a17b43bc9197181d053618387bc8253168c074c04f01d2035c375899f03b503a6074804f0dd630145f495e102aa2d42074c04f0dd6302c09d804f0f1a248c472891922ba2484478891b10ce035c37584770b22179c5f48c071802267450b945323261d846a38b51181e3e8468a8211258e462432a848d2c62122417486410bf615b428f91e081af25d4027c0e9009e1454094404f809e035c0bb832702761d8c8d2812701d2217412f92f3130e0fdc094404f81d2013c094c12904ee03a2094c0d701d205dc3b1813b0f120c9c8d281271236219cb01825f02aa058445f81bd05b24bcc4c381292b9a3e847024129a5e62ec40a68bc702520a6421f8bbe837b2d8caf092f3188d05865ca95e125e635ba074c0e9120e073a074c1cf0ec6113409d8789124a222448d882d01ae05540748bd71cba084420a83dd074a0582074c76302761e2449288891246239448d882d0dda58fc4e38c6b042210648df82e707ba0f847e58199267a06f44c18641008a03a43f041cf8ec604ec3c4891b10ce035c0bb81cf041a09ac5eb95cd0b463832135c13b0ec61e2448d88670dda2d8cae685a3188d0836193813b0ec6469409387891236234c11685e507aa51240ea819908ba392c2d18e0d0a5a1c642dd41cf81ae11340bb813b0ec621740aa81cf17ae31cc72e82d91f41073e3b1813b0f122464438832706ce1bb44e48c6b16c6578462385a70a3a30da094c52b0252450a0a6c52d2c8e04a683584571b81035e135814d025209dc1068785027a165c09d80d70dd60b0c5fa8b4f082e2ffa06bc7630f12248c472891b10ce1dec3bc87c50dd6073c1dd95cd01ae2fd21ddcb61169e0eec5ad41cf8bba073a106c2770419105e10891fa841b16443c2813d0b2e1d8c09d8789124a22242ae820d082e1bac62087eb1895083609d8789124a) (ReplayFast.packedGroup 6 0x1b0c8dd827f135e2a3c3b189410916346419383e3228a2154439821110ce5814618448b974e2e6c5048b9c87f7083c35e86c323623f1c24583fb14f60a3467a43fb87f62e0caf085a71a45122e10786bd0d860d321fdc04f192209d44c943e18a7a14ec1ba819e87131f14383862507121a82107d1b1009e1aec10743a58e0e564a107d1b10ce20e943c4891b1246249443388e51112122c10786ed18de2d9c6148bff182a274c4eb8fa122ee0844963900310ba0c9c17383e1009619dc13185a70b22243c61d8c592312190429985f71b61083e24585e7236219c41d28789124a222448d88d310ce2464376855f0c1e083c2369577232613341fd885d064e19dc3f143fb9816513c604420fa3621e2449288890c1e248c472891910e2442448d886712c628a4801885d064e4b1c025867704c61f8c1b3820f2d6e53d447c83e3289a56744e381ef0a1e0ba407986ac841f307460b89a3183e405c58c85370fbe0fec17a8421041d258e6058b5118022d14604460f97d225c45a7455f8bce013ca44853b140619b42af914c891719c4307848b236219c41d28789124a222449188e51236234c45f88670dda258c50b8a2912e2573460c87eb188128a65a98b5d16b62d3c504c3e307f525c65f587eb17e9258e02785dd09c628248a684f5129211c473980fd256a25c4325c2cb131d122e32591b10ce20e943c489251112248c472891b11a622fc3768a29142e122c60c8c410fd62d5a245c96309160f8c578448b88b64c3c578848b138e2d6a514d1b1009e19cc2ee84e3229a13d402d847f0cda151c50148eb8bda3ea2338c75d0ec628a21d2c5a30b5a0e92307c7891236219c3768c4b16ce2ffcae68c14874b1f3c8d8804f0c1e298c1d2460f8f9e46c43c48919124a442444486ed180630ec7828c16874b46c4027860f0f12192c48d88bf0dda564c94686ef06163c9c2f68901041648c41d2464b8dda28cc5ff460f8f9e178c339860f09c6453427a894911d6016c190965527c219b42a3864b0dde280c2f6878d12321bb43384a3396ce57846254a298dda3052384d0170e12513a50bcb511816301442c8c0894073d249c886ef283d271e1088d5a938317e45db49bb806a06c2431c33d10c51e9e48c8925221222243d389a1a59e104a4cfc3371d9919fe098834b0cfe463a4c9c04f190a32345b48c871922084435a969919123cac64b49878c9a5c42180c0db0602259a16ec2dd038509de3c282770d86378a2a7d2c10a9d253e3e3970290c719bc43142f186be0bc234dc66b0d35251e3ab95da8def19b437b442b8a7a10aa495c3bd151104460338110922356dc6f74701818a1c02477c0092545168617a85a08077012c01d484981ea253a178c2f1109105461d5808902a11eceb0490168f5f0ba494c477f96122c623bcc0970136174a0b5c77d1efd04961ea8337034604e40b5911102491c8e0758f768e131bbcb8846e78522218a219c74b08663f3a1c0cf1b2b020e0234dc339122119c662c8c7d0e4630ea2c1c2cb144111962328a34891758546204451826250b4a88878687b71c1c49c43a7a34657320e5d1b103950e3e30d82270c950cce3bf8a76862f4d1409d42758e0a564a0dec1bd18d509be5438b36848f0324ae0416fa72e520c371415d89ba03820a1c4e30bba2b042e9874b0f5e3d22094c247025104fe72f8bd90422365a06cc7c5140a1b9a03dd2dd0275002603d926b07a60cc4004838f052e56248ca8fcd022609bc13a869b29be11443d98f910b0501ee06c962b01b20e9c03d40d982de1d6493583d3066200246d58fcd04de09d406c8b33027e0f6c10c8ede827f49ac1e980091f9a09d4137875906620364599838f232a1e0c6d5813f0916160c3388a970bba048c3cf413f80120c5c06cc3d300120e3c8ca833124d6241c09f80d902aa3c0c2708709287a07240548946827f00241c792bf120e0f4c7e6827504de4654198926b0286160c8a085dd1492045409f84df11dd050e004838f257e241c1e98fcd04ea09bc935815d1e061c240a1892b149218c49c84143a4d60574781870907a600247e6827506660e3c483826f232a050c3bc840113251de6935815d120e0f4c7e6838f1f9656042d98381053e261a004c3d30eb201ec3e2879f0bba59cc198926b0ef200242c1803702b900263e296c52cda0022350c7c50e0e5084350440b8efa102a17cc1232df20be2430c02101591ece9358a488c7f37c470a84891b5d09ae244826a8a8b1514667414d853a0c140a6432f83f21efa0e5d345009d05be43087590f660cbc0b7926b07a644bcb62914104de09d408a8039133e1e0ca3a8a97039618fc2c141cb87a60cbc89796c522821d640aa81cb271d267e0b787b3065e0f4c430912f04de5b148a0811524d609d401c92bf0eb2241c30c85830bba137c52488ef975e173a0b7c86122d61ecc18b88ef04ea21843c2926b07a6057448383331e061c244cf816f13272ab44c9499f853e264e2d989878e5a118c091496786f61b8218bc31724d600d40ae4947945e0f22495c40116690d4604d80c512910c5e1a8832f0eb20c5c935829104322cca47ac03909ce204a3d9c39f0f6523be430912e9193161c37048c38b7243e4435c52d1bd521861cf838f0f67013c3bcc6bb00f51d6e1558ee282870f4c93587b302851c6e3768b528d6b)))) (q (q (ReplayFast.packedGroup 6 0x36dc19b93450d0e3c6c24f47c387c6342c19b83dd069225fc3d083c70f2e0f545cc839d1b7a031c7938fa1152217b46da8925111231a420c46b3801232aa1a4c3491b6e1acc38295168693287435987052122097ca2984571a161d5430c8b990c8636940048cab064e0d22359c6b31f2244b4aff8dd51b6d1ace0048cab0d6636f409d87c32a2e36dcabc885d1a151f0e6dd825f21221f0a359cdbb0d661f0e3748db68d671f0c6df91f91ab21dcc0048cab0cbe55e43598c2d1a1609fc193914510e6219cb01825f04ce42446db47c38f8604d2548c789243e1d7c6ef432d865a01e2316c62d1e2526d650083ce8f03299c21a93728e3303d4293466b80d6024c28291f68cd31c6456e87810cd10e0e14b96e508862ab41c18a908cd31c6456e8ad90d1a26d43a586690cd61a9256ccad908da119c9a696f295bb0fec0274ad98eae0a5c56e874f0a7608d456c957695bb4dac2f496f90eae2a4423381fc95b348bc8f247198ce204da238c24d0e322a4c238805909e613e41818aec8e33536c33082f68d631c643588e3495632ef42654a9bab4a485a54bd4830e4925c6b43824d05ee25c435d889d15270934004827c8fbf11bc0ec453387aa177c2718533206a0c743a587de951f44b463084f09513099c0048c9494f7246c48c88d322121c2253bc4fd122925f625688288a17205444a85630a162c1c8724955808601e490080ed20951c6635887188a2b007c28a44a983da2552135c0c7221d00c606980310952254c04d809916862cec56e826b15250bae175848906d111ce4be8038886711cc2198684938317cc4e04a5f94924e6a504ce1b0eaa198450447779c362cb43bb47dd8fba43da51ac661088128ce9d393949453068456c4a1d8cbe1cecb794a178cc23d22125c24b18c21a12504c33714071a14343806116650fb6029818707d9274e55485f31b8526be5ed89af19dd271e234847b141526be0988e109327287427a4967899a204a420c37b0e49207e5f181311c31203e70a813117bd1bd622b94548dcf31240988b648d8704d46b146bd819a13744a4424f86720a4412794091db91a969b58a20831f19cc0c7845c8ce31e0414b83f88c2f371445e460f8bce13c20aec96706f60b240ae86de82cb4e447a4816515822acc1008ca48abf0a5cac444d5836a48a224bc05d04f9118e05484d8881b13344a4440b86721a921dac3b508b90fde19b86e687af102c070401d803a00c423f96f8871b1d3c599438987aa543c0d0848a8603138423192a0857b0f542f5867083a3088c11881d0826f04dc1fd804f041e19cc0c7c7cf1b1e08b42d185ad287e17ac1ea86110c1e05141fb87430e7e161c054818e8343119c27092a0826f083c1fd804f026e543c0a4853d071a1aec1ea80251402160c30b407fa49201fa09bc20f07f6013c09b8221045207442f5818b2b6e0684333855e83a31e5c0e8943d013613741eb41a187f6013c3c2820f034216cc1c481910326062c11482210bd656dc1bd82bd004202ac4b8943d09ba03849328d9b085d0af61fd804f06f63c0c10785eb0ce611fc27c81c7156106860c881930452088425586bb12c6166c1c6899312a60dec78193870819063e816837a826f063c10785eb07f6013c3c286730b660e2409b89530d861af41ea860f028a08642c386ef0e0a09dc6898f471abd04de1fd8785009e063c2d9855d0d96083c0d986730f1a246c45f81a1010206340ca818720b63adc8698ffb204a03d408481e12d82205c40f8819114e1fec407889f117620ec2b288051f7618dc86b85710aea15dc47790c920e613fc59c804b0a46430c09b884109d60a0429784d5219d06860c7820f07aa1e142d983fb009e083c2f58673028a0c0423f80311e06138438284f5057a02a40d092408603083c1fd804f071217acb7c8300834306841bd4301841e05141fd804f0bd64a846a884e10c1e122c5008a3505961bd41808616831f083c1ea83fb009e1aec2cd838d041e258c04485eb031e254c35e89c72482125c4a989ae938f166c4b18089138e199c3828f910e52137455681a10bd6075409c8586938f258c35d84ab0ce6269c15e84e309d618a41758f351f721bb491542bd8012215415c82bd21fa4bfa0c7c3fb009e1aec2cd838d041e258c04484ab0bd6264c0c792412b6e271c24bcfe5092e0f0c24549c7841e17acadb83fb009e26be4b189a708c60684206c40d0915269e7c592a093273cdc86980f100fe1fdc45d85230a0613fc27e90d92192433c3828ae692e317ac055952e92c717ac055952c87ef17ac89284f9263213841fb485584fa093495547dfa24a1b7c37280a919491ad60d183cc8d5b138401c414382860ed61ea85330e960ed20a1c5eb07aa050cafa85328ce3051430785868287069c0a1464b8a563532307c1a3027207520a9c1530acd03be07b80ef1e65161e78186e1059600e22afc587085d05160a285668a67138c8a9442f8dc21b7c4ee815c876b17ac2718f49206a069c18e83b487b30f641d5842e8917192c51f43fb93aa083e004820e84771064538863c841f46c402786bb041e46c402783fb0e0a199c7c895931e92122c35a8729061614cc11d8a7b19aa52dc5bb8cdd19ce269c669423b84761bb46048c0b134e301a299d1b1041e14cc53d8c108a671bb4600448ba362013c3338f49041e) (q (ReplayFast.packedGroup 6 0x15947f480e30192028435481b3036e16d4082c6572079000e001908501c60414840806b09fe1a8c7cf852701fe41242b8907f00921c2c83e908912fa22d445991f5114e1fec59c83130d52157423e85b5055d1c2e07f9049020241ec0468573210a038c17381e3233915c6293810120f61a8c7cf9085020a420427f857301c615c4836918529c115c629381010d463e7c0829081000615cc06680c9018a3aa42b8870b0e471f14396470b81fe412484284ff0ae6038c55986350a4222cc3fd85650c5f06347f44571899201542bb85790ae2586491c8ad70ea21a0c09a92c510fe162c317842a8a4f1a8c7cf9085020a420427f85271e2d1b1e7cf8f17007a421427f857301c619d42e387fd115222d42908635048e16d4354c0e3019215940508b3d17151a8e2b980f901f63c5c8249243210a041484084ff0ae6038c9e645c78aba15e4408901884af0f742088a53084a2902082c1050017002c7cf410580064c542ba8573210a038c082907b02023c5c57791eb2116095c57384f394ce420a12bc09d00063aa498284f30b8e447c123410580064c5483f9085013a3aa4066857506161a8c2638f17020a149c323912304ae140c841908b15ce171c98246a3a7621c2c35487288007421406680c90196421c28080030c6e412407f89b71e2e3e7c293c573210a038c9e68af486074c9c77f8f6a810f421c04390830192032c06690850c6e41244db8f9f011a03fc78b8065020641ec28085730a4e0b5c168906d20f20c0c9a1908b0d960ba453889270bfe4ab445c45278192032c06690850c6e41244db8f9f01fe3c5c2b9922a810f421431b9049020641ec06480cb019a26dc7cf80ff1e2e14042b9843b010e23ec3fe87f923ea222c4a185ef099d021e2b980cb05ae0b44836907926861b2c2688a731151000e84380032102002c7cf80872092128e07f8722810f023403590850ae6212425190850a02021c78b810120f60b9c171907d20f2149c45988a70ff62d44841843b0d8e1a8a5a8c0cb0db653849a1906c8947422c251907b02023c5c08190490ae642144898aef916a19d62b98a728947023403590850ae60ba45778849116a41248ff80ff16d1002e07e80f90575000e84290870a02000c25190830cea3e7c07c8f170a4e22d48ff84eb001519d684390850a0219d43ff88bb0a4d19d684380030946420c22580c5010e3c5c08080ff20f6412417482e3211641e436d913b29c215942ee906d1fd23f74126867494e747fc57a44a3a10a14042b98527116a22cc8ff88a70ff6128c83d80fd02022da47cf44a38ae6421475482e705d20b8c83e908b20f229cc7cf94e120da09345c9907f00c22bd478b80ff09462d448244b939e4216dc351c3c32079128e06680c50886131401c84a3226a1a8c99c4a738ae603e45fd8f168017480483f4003a10a421c280800b1f3e03e407d85271e2e4124842857301c6019445a88b123fe005c00180788a4f15cc84280e30a4d002e84290870a0215cc071808d0016406403381ef2235002e84290870a0215cc07180cd01960314005904901fe49fc78b907b007a492c03c47239e2e021e01e90850a0215cca43400b811a421484385010ae6032c539855d1726222c00b80650002002c78b810120f6021c841872309a20b5c16886cb20da4d0c83c408780ca3c5c043912c972715cc84280e3172529ce84381e5011a4214280857301c629cc88d4b9391621482539c57300ca3c5c043857d14e52e2e7f48b77210515ce2559085019a3aa45c59089097e12e478b907f020203e407f8443264e4c5483d8f9f2092128c2be8573210e18dc0f2901900ce2e4c17382e905c641f48459079077e4c125c9d0850a0202340719298971742148408b89896642225c2c1e11707061c80c4b7b8a0e13425bbc1b3036e40f408a8fc896d32bd478b4b518aca3fa25a7c25f26892cde0048cbe925b031c4964b3582860552407caad25691bce0048cf318f646c46ce8b3717be2cd440786f303870b6c0e18b3f905e20c4191888710e60d2a379cc7b0de62cdc5ef91b11b3a0844731820b18f62cd470a800919e61bb473789010a9e178c2f68e510b2e0b3c266939512921c1c2f84b3598f62cd463d84770dd64b7473c4b3798f62cfc59b889d16692cfe3e293df29da39ba22ec2cb08b923d60d788f4967717a42198d1a94c32984b7d4b37967e39e259ac6ed1cdd2c263b687651aa92c1e5c381311a4d2bc629681311f852bb62aa847e8c5b18b457684b709663c3a576d05d097e3c32347c4810d1e0a9c156847d20e642248ef90d88d1f3ce43478f3695bb00e45058d9495b31b9c5fe487d85ea143c92787a310f90be601c923905f12626a7e912519ed21e612f887892ff081c4ed487385b210623e4d579009d1f0e3b9879086c71da41b1935722fd1ace45f88670cfd0d261a486b2893f1f24a1d4349869246c46ac4349985a0d243758dba86930d246df87071baa36dcb008939268a1f0c4b88b98869337546db83491b721e8424f86ef0de236ecb0081d917321f0e6de8dd51b6e4b7423b95e11b49127e24f837f1a160d244bf87a11baa36dc3e18dbd03b2031c7938b990f12246c433834b024e04c46d281290a9e168c1b447c3893e0dfc4c4449f869225fc24f87c32969127e24f87c385b230b224fc7c307c6342c1ee825f1baa) (ReplayFast.packedGroup 6 0x421a04bc327035645b2041c09f0106062c824817f2032063478b8097210242144088563210e16cc07dd60107521f2c8a3851b0f8648d2041c18d1e2e020c84240e383164122041c55d012e42040c590491022020a06ad3091f3d02962899234812f017c04f8ea9248a025c81e80a5017e041c08b81132032035432f956926721dcc2d940d583ce110c9cb84a52d76420c2ae9087121616dc76840bf8012508a052c0a512a64222052c139013e017c3bb9244812f027c02f9245012e04545438443014a17ac0e486092601029602f924500121a22051c90b2031027e2d390850ab241fc043854b0b22063478b804324021fbc44680d508be420421a912d2105021e25d818d1e2d020e0bf9018809312f4844404785da5d0a00dc9c30575004e07591850141002e0c290188007140c280908b07fa421a000c00b0026421c0019049210a18dc280857301c6023429088b3116222dc3fd883d0036086c0508001008e00f400b906d1e2e0ab483d830d0149006e0248fe90006412400d80c9036606dc0824049a10a004c8438003209218dc280857301c601140dd969b0141000e0099087019a032406589b702063e7c83d80031fd20124412808305a240f40f581b90216066a041c0490ffa032406580cd136e3e7c07f8f17007a038c05140498192032c06689b71f3e03fc33a8f168007006c00990870c1a40f40f580030192032c06689b71f3e023407f8f17007a040c83d90850026421c2808573091a0b9c17186a320f9006e2da801b009240f40418f9f036e06e48248fe901fe040c043805d0565021e00185b50036012481e80831f3e06e47f481170026232c0ac40838026000c2da8049119640f400d81b301f641240da8fe9022e0cc4a1c4049a10a004c843850100060f0483e83c503e241e40248f9f01f203f407d8f1720f641246268637082220f4183404980060f0483e83c520f2004c84381f1210a1404071804920f6040478b80650cea5cba024c003078a41e404883c120fa0bb4009908703e2421407180831e2e03fc82486370092104410e4083a10a004c84385010ae600f41bb401ba10a004c843857301c6006c7cf808d0106412407f81031e2e41ec032803d017e021c0c2901902422c9481e82d1023a027c83e8f630ff104865398824823b0f0400140878026021c8409087000607ac0f781f1207a406483e8379276d02fe041904900363e7c00984a3210d020e009908703ca421431b80e3042e01260099087210a15cc12a883e8037421400990870a02000c2b980e301f203f407d8f1720f6412403286370036012483e842508220b9c10d883704ae02fc2d68a5480930794546855d0c16237441f821680374214009908701f6412431b80f901c64064402883b23fe1c2a009c0030ae64214071804905ae41241df801320fe006c78b895500861fb43f787f310421fec41e8083207a0474a858eeb042e3e7c31a80fd048e41ec2da8411033a41f40878338823b04740054083802641fc2b982d700363c5c4aa87ed1116020c0019085019204840d8950902bd0476009907f0ae60b5c00d8f1712aa1fb444580832092000c84280c9036e047481e9083024206c4042c5b51e41006e16b904901f23e7c00d81bb0c5d006e009907f210a03e47cf810120f6000c02482d720920efc2b9950b0ff21ffc41088bb12be422c0428a8d07820abc80c801b20790216080808305ae15cc042843081073544009c01301063c5a218d07b209241f4212925e877f078c0f0907d06732a3480c411d837615c2009c2d72092047480c81e100ea0194001908501c64c5484084ff0d8e03f483d86a923fe3bbc83c82590672024c0479083207a04840094339800601d416b9049262a420436380fd20f6019408e901903c2421427f80e30d5247fc777907906720efc83e433980ea0b5c824931521021b1c07e907b210a13fc0328a530fda1c2a08ec07500ca0b5c8248049000615cc84280e301922a3408e817b20fa0ce40bf8fe9007e4c5403c90810fda13fc36380fd002641ec841809314a50b5e16b907f018a033406589e320f603244db8f9f01fe3c5c2b98af50fde1fec01e80030e921d3c07180c51d5248aca7080a105a241b40d9903d00c223bc0dc8a0108d60cc467c8fe885af031406680cb13c641ec06489b71f3e03fc78b80030e921d3c2b9908501c63aa4254903d25c648ac0dc82d71fd241b408b805d122e23bc2188673299d12a606480cb019a26dc7cf9085018a278c83d80ff1e2e012416888fb0ff2222c3238247058a057e2da815e85a3000c3a687490e9e3aa4168887e82bf3c84841404982be01242ba9080809312a483f80f91f3e0124842855d1672225c45387fb0a4d057e2ae84a920fe421478b85752102010c0af44a9a10a12a427f9315210121fe58590788e173c5c354c573248512a62ae8003210a12a42ba8579210240643548f17292244c448583c120791aa684080030ae6038c08080ff20f641240f08b1b05c61a8e1df907882b306cc0048158895341f406280cd01961aa482489e320f60b9c3518f9f01fe3c5c01e808d0ae6038c2bc84a920311aa683e855d0ae6038c0f186a91e2e040483d82e70aea15e48408b1b20311aa62e390848d47421407c80fb1e2e41242e3c5750b8e420232bc4fd210515c65bb8fe88a4f03e47cf80ff2092))) (q (ReplayFast.packedGroup 6 0x131c03f8f16807b0054840800b2092421407a80171fd227dc2ba803d0956131c573903d1e2e252c2da913b008a18d438b8628807b15d4100803c8143019c0329019030e3c5a00ac00b2092421400a907f01d640f404781df0226047405080b50136000417080e1040e41f417a82ed21161b6c43082cc823b005c00580eb09da40aa089c4ad09fe01acad840eb814202d4842801520fe12b427f800b209203d4276809b00023aa410080e105c203ac0e6879f0c8a0b142ae85792032078458d40eb80020284a84801f01590286842801520fe12b427f800b209203d484386370a4222d403f91f501423c5a05ad085002a41fc25684ff0016412407a80171fd2144c26d9087016a079431b82170a4206cc0da88b1207a142cac0901881c744ccb8540d5a51e40f205ac01520fe20ec41b91ff010e480478b80b52102131c89640b5802a41fc41d91ff24023c5c8fa90870143041459c401b802a41fc25584ad225a4202005c01520fe026c000908503223c5c03280f124021fb441080a300164204288844b0036038417f8b4b03ba07e4843903d20fa140469582f505da0dcc845401b813642140c8800b210214440c29019002a41fc78b920123fe000e06d90851e2e03c40328001003641f40f682bb00062004b9790788017002c27f80a10146005483f81911e2e48043f6881523fe03c4032800121ca421c32382c505fe40f4170808f03ce47da051c0171fd2042400540a1802a41fc04387ed24020352043c55d002a41fc44a8815167242042ba8083210d005600b8fe909d63e7c00a80b52102421400980eb037606e4824903d03223c5c226832d0fda061480c850b0306421a022c517089613a404d80171fd20004974804501c608040fd8839207a2c5482440458cce038431586331192276c38f4013a10a03ac00b8fe9008a021c009855d032241240c390192e16482440b4013810e421407580171fd201140099081098e44b484184fd01421fe43ff888b117614940518191262a412431b9086814718d4263912d2106421483f8f210b6a028c843863701cb064482440a3a766145c24e862a8027421427f80171fd201145c48012810f005c7f480451e2e028c04340b5898644b2051d08501ca3c5a041c0171fd215742be92552031005600a84ab098613248408f17210a03c407f88b5105100562ae80171fd2005404189f70afa421c80c81ef2d82205c89887fb0fe62bd478b81910169005684280a3002a3c5a051d081014603ac00b8fe9008a01e43fb88bb105100562758f9f0146420427f855d002e3fa40c88187209240642b281e1002a1fe2051c55d002e3fa422684eb03223e7c82481870aca40643fe88192e15020e25589f7095644b42ae9397088a026c00b8fe9210e044c81e808309d601548428f9f008a06e40758591014211fc3fe8609103205b40514113895644b42ae851109d642147cf80eb0a02044c08bc57d2031044e04680171fd2000408481ef11325b04170881716961fec05ac5652091020e78b84ab225a157400b8fe9007e40f42759085016a3e7c07590190372020c050410f85fa0c2483d907d01e649d2082c563170503060608443020a1314a959592820b421406084c3225a420c78b80f1002e3fa401f86352242491c45a40e3802e3fa410281fb04024064824903d036a201206ac1911e2d030683f8635210a030478b80bf210616b489640c1898e44b497c40bfa402492453b403d8a2e2b9c96185cb0e2e18ca00bc03d002e3aa4071810501aa030483f805f0ab202fc92281170bc6265498081078cbe55a2060d08501aa038c0c68f170182140427e908713ee420a082c001007a0702072c4bf2111038e00b818d1e2e18d48409085089a13fc078852101fe22d206ac5ad002d030600b86352402492448a403d807a3e7c00b81d31d52124a042c4eb0cae148201ec0170bca06cc04e818d1e2e00f48249085010a12ac2268597132900f60c681b3038a40f401e817d203102d62be844c807b4b4c78b803d01ca5402043caf501ca4b7a00ac895102a123c00a8162810b03d401e92e080ff03d403f4083a63e242a00bd085010612ac2cd818b031a05fc8248f172032021c84084c320fe422490087ed111602148438043002e40f2042d2010fee22ec31b85011229010e28b82c50402420c042862a802f48043f7888d0fda20544a980432102078403280f500023aa4047810f1216475c3b780b5002e239c843850309fa422c84186d7260e112c83e835b01821f5c11f803900ba3c5483640c1886e10e492b40b5a4021fb440a91d70fee22ec021800105c2030405a907d0e3218dc84385171ea502d600083df161e06cc0db81c11f3d021e0c5904902fe40640f0818d1e2e019484280f50106166c25584ff1022158c843908912a6038c81e808f01fe1ff48fb80b520f6021c06a40b5800202d4173908b0dae41f2043c18d0106021c84485b10572017c8f8814709d611bc42a813b1dbd03fe9268f1681c7422478b808309560b141009083249a027e4a98001116a19ac17080e10a3647ac8454087831a1204265808381c6027c2ce818d1e2e020c83f9085010e41fc84292010fee22ec0768829210244b4279409f810641fc04f85b3031606348248f1701da010c08280790fee22ec07f9084820b063478b8083009241fa07fc5c71226) (q (ReplayFast.packedGroup 6 0x21e04184e3010a096c12c84df09b602642ee80872d12028404f8615155a4a32050c7250f721ed41e4879b0ea1027e04184e30bba137c0439689010a096c12c80211e36136c39692350142597436981e9205a0814497879b2176027ca0440a184b609640108f1b0bba0284400863101fa27f472184f8814340b410382050c420f4485d9539013f013c3b98ede810f175c09687412951021654d82cc810753f42ee808306b2252404185dd0f3e03f495a4083a9fa1d048a985dd129203f4396407f8c3a4d7203cd2dd02a901ae0048c88809b084c8be8640809316dc9768638808f0844a35878d07ba3a34491404588060cdc18840438cbe1a14993880c807f1cb41568685221a113c558403d82622f32013c75f027a1a7a011c037004609f200dc4c31019005e8d8804e8027310400991b11ad1004e00b840f0036381c02780130d763822009c009197a005c2078e07009e347c3768e010cc24d14009825f1c0639ec38296068037005c68f8009197a527c70486ed0dd6380470293451cfa580200bd62b0dd638140b58e090dd638143768e01002e381c0638aa51e4e153c5048de8802f1bac70286ed1c021984a6d8e07018e0d5c55286ef272a24e450b8f03099a0b2c6fa816b1c1207643ae921f1756246c49288d31112581c00b81571979005e209841910fa16f42dc81b50e72469200acf1907f5004e0048cbd0d0e097c42e86c129b6369a005c3e32969000e3af8b088003000c25580171fd2005478b803f0036004c824800b2106024c00084c3210a422483f80f1240202fc4a98435299e1fb43fb867d111622ec83692ed1e42107c8f586cb0b6a41ec845967b227a146405e908720fa17d40234003802a3c5c001907f009200f48438027002e3fa400a8f17007e006c3298082807b009c2ba801a804f42140059083000641fc21a80171fd2005478b803f01e212ec90080bf299e1fb43f786350ce6222c02281351e423d8484340038036110c001855d094254ac63080132092028c0c2801b0a2e421c84284fb0d1a406401380151e2e03c4845800b2106024c83c944b05de51e446d86fe804f006c28b9087203207bc00a8f1701e2422c032800b2106024c01387ed23fe20847e0907d078651ec81e4027802a3c5c078801727863fa2001d0852112005478b801b097e0d2408b80151e2e422425f80171fd200fc07880790fda20548ff89530036004c82480012d82242c0f7903d210e145c0018b4a8037005478b9081087e005c7f4803f0016420c8408505210a03c49e7401581ca004e0508015210a18dc07a800b2106141c0f280932532004c7cf804320fe00f400a90850c6e03d400590830a0e0794026901900fe006c042908b05d201ac83d401ba102006c0c3844c8037002c841843b23fe47d484280f5002e3fa4013801b2d023c5a042c4430afa54aa03fc015210a18dc07a800b210622d4890404d809a41ec021907f00263e7c00a90850c6e03d400590830a0e0794035c525116e20f410b81b32a0d013600b8fe90212010c83f803d002a421431b80f50016420c28381e501261ebc8458525116a2064b8590e50aba1c348404043807a005484286370016420c28381e5002e3fa421a804309724222021c009009a115c07a8521116a22dc449883d08be085c09892f9195d00f600a90850c6e002c8418043210200f483f80bf098e3c5a021c4ab008600f483f40438016420c21d8015210a18dc07a8507017e148478b88b5003647d4013403d8956004c7cf8015210a18dc07a84c901fe22d4042401b820a005684380152102006c5c490848037421c84280152102005c7f4801b1e2e00fc07680790fee22ec00590830a0a148a00dc01b000201540098f9f29e6004c7cf908501ea006c5c280750016420c00a908108761414035820b012600f481e82010086146c845807f20f61a3c8448afd23ea027a03fc2e92aa9010e04a80f500ea002c841843b0a0a01ac049800101c20b8440580c3113e20f4248810f0d1e555483d403d8002002c27789490332005c8154013802e004c7f4401b8016420c00a90810a0a10ec00d803d20fe01fc02188b3210a03d4533407f80164be2021c88d114e005c7f4804d0016420c02184ce808b22344538f21008711842da8673026a18a201ec0152102002c841801700863fa200dc0152102002c84180171fd212ac01e85ad0036010e2ae85791286038c80c403d8956002c8418015210210ec282806b002e3fa400084c9210a3c5c84480f5007e01e44a980ff0fda209444a849108fa1b5c83e81e32e5e41e4652820101a9006e00a907f0016420c84280f50956420484484cb003640f4100897d116a22cc8fa88a706263c8423e85b50f81006e4a9800b2106421407a80171fd2013421d850500d6024c000810b036a00f420f91eb003641ec845906d05fa1b5c84c867d20fa223c80091d30fa61b2c83c823f059900f6026843b116a224c33c84608037002c841841f055a41ea00ac00b2106005c7f493150aea41fc8428015098e3c5c05f92010c6a1fb4410888b0086035200ad3b30aea145c2508017262a002c29e80c10b661dcc27887950f21002e00b8fe90016412400a8f9f002706ec0094015a10a002c824803d210e18dc28080f5002a021c9454015a10a002c824803d210e18dc2808015210203d400d912d0a42) (ReplayFast.packedGroup 6 0xc9c08b87d102430d1c7a0831f07b1044e07d8f191ab903ee08b8da918662aa40898d11066e00c407d8dc302423764063811d1e4e246cae286eb10ce22fc46983d307aa4bc46588f410a120d2c8c78265200104860898958823b031c90f40fb955200c46e189d30c0603ec6e64113950a048408e85ed0272211c08989010e7e088c118815c8273048408b8aa9120e24046588f41041655c2090cdcd023a00c44e9411d955230cca5b82d900125494658411795521d5c8d08d5d023a34441f18117173e0f5430884991b9a37649f194fe822f045c2d18dcc822f00c408e8d112342357408b8aa8823b0474b158dd8823b46846ae8aa914fe2a14541875d018e487c48c8923124a442447288890062370c08e8dcd202e274c37787a9108e3c0c1ee83e70476082c1088b9f07aa054c245411d818e00c46e185e71552487c48c91091236234c3ab87cf089218442c583492a96180c37790f90e561334995950709e9044e30881131b99045e4e9893a82272aa42fc83490bda4d744e940fb8b2e0d2207ac41b233e3b8a075c0f501d64b7422b8661022632bc07d8ce1013e33948598ce70eca1f2c39694fb23221d1c3ba8cc9091216a40098feb02ca3352089c09f0b62339207dc0f5013e339407d80ff8ee61f2cafc8b2281f71c1407a40eb99be1bb45fa409f97ea03fc07a80eb01f61984670870707b605aca6d8f0321fa187c343875b013d043e4b883da81d72fd407f80eb25ba03d2085c43303b104169c581d881f72fd407d80ff8dda337a07dd69901d6514a07ac81b17e903ae5fa881b08ae339c3ae84770a9e46d4b6e40e588060cdc8aa910520c9038e3e6941481ab445c39f842e8183114400940b5816a5bf205fc39b1d6d02f67458ec509623b0205ac0b5017e02f205ac0090492184c2ec80b5029d02fea1987131ee902f600482490c2617647cd80b58e8e47a2052c0bd182502860379378810700c466c405d8cbe1dcc34394530f96377415087c280a7101c52c4043ad8e1a1a01fc05d007e5bf42f1894f120250fc02987cf058d00fe02e890100a61f3c01f85950b56580407d92330a36010c390403f8f9e020c0ec87df050e164c01f87d48107020c84880530f9e028405f8b2d0159028e5838c948143020c02e87cf1202014c84885e3014a13d2041c05d1202014c041803109b1020e3e7931680bb50fc3e7872d0206017402987250c92191c2d7800926ca49dc041911f11d21f7a02ec00900ba08dc11680530c92020e096894880bb017484880530f9e564c02c889a80bb089c11b87cf0e4a50fc52c405981a2034c39040538f9e1cb402c81030bc61d5433087cf0f3e4b043428b2d0e4a074423488411dce07e40fa805280b31984a6d85e30f9e4b04480928d0d0a2cb4392832108d21aec1d488410dae22741008ee700a71b6c4da403180621e5c004808300b2017401083372806014c2e5812c80a7177402984f08107014c8a6405d8bba00c43e787c529121e5c05087770f961f443f040598012014c018805d0245014e01887cf166a17743e294890f26016427180c100a60b2c051805b129229245598ac1035e0f142bb82f880b3177402c808300b613d2041c0b50bba00c43cb805900121f3c59a80a10f8a52243c994fd129203f406687292c162a8c06a8037067a0a4c4c7954512f64c9c04140d580b200c43e78b350bba2524a7e80fd0f8a52243cb80a10eee1ca4b058aa3019a0c743e587d10f2629241c187e0816b1774018879700b21f3c3e2948901421ddc59a8f1b016a2a4c2ee94fd1292014407e82b6816b3c6c010806100aa569415b4059801200c43e78797014217743e294890eee1f2c3e884df00ba04b4010880900b2500a051c5dd09c613d2050c0330e1d027e23e89f48107017401887cf166a1774041894880bb00c43e787c50fa21e5c3c9805d0259020e01887cf166a17743e294890fa21e4c73996e514360cd4559829480bb1774a4484e309b6137c404805d0a82188427184df10122804a028783275501760f48a010791014e2ee80310f9e1f14a44879709c603047d4831d05961c041bd4031810600c42ee8b35034e0f5429980528063020c2ee80a10062138c060854f152611c4011836501c9016619b87e080a71e7c3a191408063028c06a96890106177405080310046202426d80e301d6027c3cf889b016a23bc02e805900c2014c38889f72c7e17ec42340eb849a0212072cab509e1028e2ee80a1025a3b9a018c5dd00621de4aec87768063020c13880850e7617749b293410eaa519c13c80a30e9e15242a085c92d12292412884a1079e3ba4a44949f14da4eec3dc804f0061028e39d808304f217749b296f714021ddc0d79329079e136c05140838bba020c3aa854f0d0e2cb43a5874d0e8a199404296f704de06bcaec9329079e136c103856e810f084460c40838106030404340e38bba0d42060c5dd09c63cfc40e84d30a1a1b9437188f5035a1d2c1bd85cf014e2622043c0870106030406ac5dd1dcd03060d3809f0c3102fe07e96c8817b2a246a440878106177405084db025a172c04f879f010e02d6096809b0e920f3c051c207101d021e2ee8083014204b42e5809f28ce1e7c26d809b101e0e2c043409f8f361d0c1e64087ad1e1f82041c5dd0106138c04f808681431d64a54409f877a172c3cf87590259))))) (q (q (q (ReplayFast.packedGroup 6 0x13c50c8a5b0cc257840508a44801b0024007800d046208da006c00d001e268c10a808f105623443768a5b0b3a16bc5258a5524522944375854f14c9003e007813d02eb00244cc413d82ea003c11389b9267e20bc191821504462674ae685a91359003e1138009042a003c09e80eb03f61f2ca4f882d0b3a284c1c989ec827b08541d8822702ea04f412385a923220c9c37680130e8a16144cb8b02827b0854b1581750dda09243758215145a08fc51885b1293e16742a79381027909260ba933f1062221c4178323042221ccb014247ac5628aa11fc5a9143d08ee37680fa82eb003c0ba895b044758ac10a4175801e00244ab817512ca2544047809304460b64b01886511a21bb499986eb12ee25b42a789848447003c4a8800912ae0c9c04680910582097c1338977268a088a0bac175001e254401f823e82eb003c0ba821d806225b20bac00d001e25744b78215043a26440ba962b12b5087610a800f01265a642d281bf12c208ec10e423f8dda25da11dc5ef21f614c43b584891b4108de007800d011e02344ae89df269e2912118c5a90429089e2d78214843b163c4b5421b801203aa10ac00d14d2003c4c5821516224cfc41588d10062086c57c4215842a00c457c4215801e262c047808d044e236441985a315764d3c10e400fad0e273c0078214844f023c04993331576162c8ee8ada842b5a1c10a89ce8437023c049922926662b6c2c88aba842b5a1c5888215146e2cd457c8155011e024c338816b037e2d343b2937d0be6235c49a86ed0f4a2c9c377875504364d1210ad687043a5a1c4e7815507aa5a1c588800d14d2022c0478093028617ac57c8175169a085443288d10dda4ccc5938b3b15750856b0291e7164d05d61f1808f01264df490e96fa827b289c57f8ac9284a29e207ed0b520aa104485240f9811603841ab808f01222b7c82089b701f203f41b7836d1209038e00489de801b00342d789cf001a003e376803f164d00360478093011a00c4113800d15f2468455d933311b220cc007800907ea28349a78ed71315003e0188227001a0874049808f0062089c0068af923422aec99988d7126a2d34071817515b604f451b87690f4a235429683f3042a0234047809326662364419934f1316004400789cf02aa1bb411886cb0cba240a118c0bb01722b4a10ac031044e0034046808f01262be48d08abb26662364419934f13162d340ba8adb027a28dc46a852d07e6193c0db8b2682eb089c018800d01c6024c0478af923422aec99988d311c2236441988d5119a2304296840f015e004405d80b7011a19443b391632286562c88c8acb18be049c25683a1141a4d3c10a883b23ea206424889090d2a0fca071c031044e003457c85ed0bde17cc56d965316990036004808b075e038c4f88aaf0b522a842d88a790b3a2b241d787cd0ea602340488aff0c5217e4ab68935076e484c37783dd07a20e6488b8427085205d4513896d030a0ecc098800d1fdd038e2d485b1075e16743e68753011e023411888d9106608dc0718a9d269e445c4b540e381160ebc3e6859d0b5208c455783d111a6238404780e315861dfcb3440e38bde14c404583af0b3a16c42d4823111b22abc1e8883311aa2334047808d269e27fc0df919712c22a64aa880e2846f08c446a88cd13da27944f485ef299a1f0c0df4231811e024c99990fb1539089e0188b1115ca022c18d8b17073228ac113859d1599089e3b4808f012614c4301934b11aa230446685b10b5215a453e80130912450ca9a81bf08ae514c58142238dd6261210ec0091419086e30c89711271085e24188ac840b14b44f741df8bd64a8427c80ab03bd07ee99f895683f3041c65b41eb974a345c6b08de5127637420f3c98f13760f2a0efc09b0d59007e01a801f005a00cc3aa86831e6107763aa89c70d062cca0e4c55d177217e40e440df894a129c01b80de83a7002466641d1991e04c45c041cd93862ae20e4c5ef179507163e3861b065e253a0e0ca5901c21ef417d872a8377018447740878026021c5ab41b983461bdc88b8219131e1ae437041b78eaa227430c41b5a34211dc96e804e835f135488c41aba6da15320cec0c70f11066e063878c83071dcc3c7824b03e501763b08787124623949cf93ad0bf2108437d86f92b6218e200dc7cb28a61f0c00d805c82fb3b548b640ff8e0a03fa0b6c44715d9058eac38a1c82bf178c35e41598cde0fda0abc33b24f9054e2998142829f52f414441478736102a09ec39710a104e604c8582824312ac16140e3875e038a08bc7631cf60f8c12f8116820f044c07d962b027204f40a389a908ee378419b875500621ddc0908107143904860638a911232442429a803f0ebe04840a786f11b5a57845d1414fa7de1e941ee87db06d1051eb1581d8827b03ec08981392c560cdc1a0813d0cc60764018868b0106051c155829f23e22b8c27b95810f3a45020a3c1230e5904f634280fa827300fcb158a3502724b0433083370eaa16cc4d88cb30d0d04e656a85b28243279c6f24117862e1f92089c0fb02262de468a93450cc24b7412f8457006211046868af11a11044e0ec87cb29d903ee08b80fb1aba0e7c3e88cb102260e646888327024221b4462811301f635741cf81171b521b640188f41285e370a089caa91bb21d7490380fb1aba0e7c65881131a22) (q (ReplayFast.packedGroup 6 0x16a4b1591911bfe34ec3a2852b0d0a1a1c22b825f0355015e632800919ba1e1425586ed1c9e07645e595e10dd637fc51a8e56804f002466e400f9c1e3934676817d1a9100362fe86f91e4d001600680051236066c01380bb004e001448d80a1001a441c511800f07ba170c8c68a3c801f009c0068005123600fc51591071446028433080430d0a386c00788830f0a022c20991770616256c771846503b1009e002891b22060032002c13d105a015c002806d001a009c376808d011e06fc3af819d0369023e416800500ae01b401386ed0c8602360078b03267e25da036c0a1001a112401f806d011a06fc7f283b90a3a441c568408d807e00343af87890d82167c07d406d81420034107811d033a05ac19b94630ec22b8428e81be80af015c2f48757000a003403683d5247a0852036c00d28c619a40df4057814200343c28661020a043c9bc4027801e26e499f8950800b0024002813d105a2664013803f0dda27ea013c999001e00343c2808b013e1bb40fd89fb00230f5459d4005801a0d0409e886701420234048800504be580c008847908ee215454980bb09d6031c7d74011827a219c002825f0696049c29e83450e72022c2f3855b00da14fc6598010800b04f42f380a110ce001423c81672326009c271801191a6023c0498010804f179c43384792326234c04780930936015c036801182ea1bb42df89b2800b04f4050800509c2119c30740058116219c09e800d043a179c469882d11da0284365808f0126023400887370e720c9c01382cb04f602e497980190176115c063819f016e00141a186811f323e1457486db078617047ce887d1f2d02de2f3808b0142009c165801925e6023c04980b709d63f7c1a190388173022c10e8027011602841658ab6804f0c9c39b80a1011602e407c80cb15be045410c803926f2009c05d40f98142022c04780930122410c37281150431032e050808b09ba13ac0b380bb004e00e40a08115015a46f41e780cb01f102ee07e800c81730c9c39b85e7001a022c97980b9017613ac00c802701fb04dc51640bb8126024483783431fd902e604680911f2a0d0c0024027801a031c050808b0066218c337869b0b0e09fc0df86ef004d004609e89192212219c050808b068e049c97980110e9614fc13d858705961bbc0ac80a1001e003409b8a2d2b3a233c5974011827a219c1a3812725e6022c10e85e7105a02842ad8011059600e405c84eb01fa02ec05bc08b01420b2c01c84eb001e003404994770786068ca8380b7018e42b486e841120c503f6007808f01264114a3b83c30346541c07e40b98116028416580390592179c433800d068e049c2ad819f043a1d5c0478093011a02e47da8f890db61b7426e8303077a0f0c0d181a902363ef43a880e11f663d7c7d88f830f5a3ee43d1856302de04dc597894715a105be486934d15c102e604580a10596219c1a38127043a02e405dc189085502e604580a1059600e441681a3073602de007800d026e25dc2d1933f1605004609e85e710ce003c1a381270ab611b4045821d0eae2464050840f011a02440b78fa515be00441ea81a30372122c1b8821e802302843ab808d012602447d584dd10ce003c1a381270bce156c045821d0606067c56f8fa50022086401c81b104ba07fc0fa82a51f4e3e3c2088fa2802302440468adf2b023e0477681a901220234008855d0ac63eb4057c5a30c55004600680af002202ec05b80b9011a02448558b1b092a1b047d7416f81420034045808f0126024427590430dca428ca3b864d0cce086482781bf02de068c08d875f213e014480e87e31e461584408421d8e9e0c941a381270a7a0dd45004175811e024c2df8ae8827b04f4113825f044605d404688570122097c16f80090616024c04788d326660284330882d001e00343c2808d007e1a1477187df043a4cfc9a780ea8447028409e866110ae20b4007800d0f0a023404889ad05be0c2c01f80130d0a4cfc77187df12c904f6111813d04461bb40bac1750126023c4699333136620b4050808d269e054c4a84227a68a0282111c8d3011e024c555933300622ba209ec6ed1359028605086e901421bb44e440a1827a023c0508b47001e0034207804f023a246c4698b21012600fc0188af3161904f6006813b027a23fc48e878c827b0034007840f009e028409e81bf011e024c111864d0e5e1cd439b819d1236219c46982272122097c2df8345006200244f84227811e024c597803115d24ccc9a58aab269a2b42111c0a1027a06fc04980910daa1bac37789bf001a003c20787c8827b024c048953b0dd6275a050c00d001e103c0278403044e088c0df813d123623f4006800f081e013c3be813b007e1f1406b971513560e2c377887b014226140238b0c8143024c04880a0844f088c0df813d123623f4006800f081e013c04980911642195420186990da9088e006800f081e26f40274215a31a2cba007d1b1001d038eac780828143195436a400f801e00fc071400f8142003c5a780e281430284007c00f02aa257209ec00d02761e32050c0a101c7296c37689a28143038c006800f12ba1e1490a8a1902d62272007c00d0012277c007803114a24e0452285e713460284532816b14de1bb408e8a5b123600fc23b866110ce29548c98a7a81431bac4d1400f8012277c0d9800d041e) (ReplayFast.packedGroup 6 0x356c20c863d07ce05ba037c1d7001219cc35d811303b200fc330868700de097c90a81d701d632e4ad58b6a80df075c00486bb0ce6044c03782b5193101be330806f0d0d075e0eb81e7036204d20f3cc3903ae00241ab86ed03f1075e44282b51872075c01f8dd1006237246f281d90be607aa0ebc6bb1279057e09b80fa81eb011ca4f8e0e81c30eac38e404780121aec0f3819b1236219c45f80f5008e03840af867f02ed057e37480f481c3035407a86730d7658fa023c0f50d7603541ca849f01c21aec0fb80130276060c02340f58d7604ec06a800901ea057c5d681d7197d057e07a800901aa1aec10e963501c2035435d80f5030657840af421d8da205da0fac0eb01822f320ebc49f01c2060c06095e1008e07da0afc49f001204ec0758b711942011e3e2804682070cf47ad40d582be079c1ea81830f8a1c1c3dd841b040e508407085eb222e3b8c06a80a90e7e040c46783c303ad057e0b5815e838b114c43d415f81c2055207ac49f03e903860c180e125ea079ca1081c481c350fc20485e103064bd407a827301c2178405a86a108c503d624f818302be066c4928889007e08740fb80f5100d087601f815f043a060cb1f819b124a222424f80f50e362e4210ec49f02be060c01f819b124a2224063800908a2587407a8beb0dda32820afc18303ce50fc0af81c58bc61f1c383872b038a0c840e0420983ee08942a642018fce331a0c1c183022a1f1c3a287070dbe178c26e838f0d41060e3b8877d03ce060c76f41e7893e013a0c1c03f022b04543be849f02d31aec02741158d7604543b88ede822b1dc43bd87450229052e5e8821d1c8d0456a6d85b2810b1efc28d87bc805b04ecb0e89752c7e0e9c403401ba93e006c018802c803716c400d82070402033c70d87cb0752021439d8b2d136900b600d87cb007e052a00dc59d0b6200c43e5801b08aa00b4aa783b12d1e1d1434382ad218e00fca4f83690f96060cb47402d9c36553c18c962b00360a7401696eb2a9e0c7c3e5802d05561e443a38321007e1d540c59117047a1a9c2028776805b16a4aa7831f2c5600b42d8949f06323c041ee84810036002418587cb007e1d5433983b12d1e1d14343868504be0ab422b8197024e445c0188169022a54740fb4115a98204520b4c0eb19aa1f741a48cb91bae32a208ac4810226343c3ee862d05d608445be402d87621f2c3c88749005a4d1c3bb402d805a553c3e587910e8a1a1c1568747022a2ab40b484db205105a6016954f06321f2c3c887450d0e0ab408a96011c360c8442082f70086079c612816883cf1e742f581e682d3553c3e587910e8a010c190875528fa13d208ac169041204540cb41c983922ee44e08bc0821f07bc0874195832a0fb210acb010b65044e0898c8682835674a7a850f07c60c9c444886f0fd2104c20a9603228a03cc0f2814083a7314c1118c53042a16bc0e9421598a6089c0e9c6f3042a074a113ce2b18a616a46f691b11af20024666949f1c720ec4b1591911a5e1d1419383e30d0a1a1c22b825f0b8a39eca92885310d204ac18685fd0279088e3768e2e843b04c40be4215829e37b41548785042a485469781b1113a1bac71b42158f0a097c3ea81d913aa07d205dc0f70a0202ea0fdc3d5091507deb2d81dd83ba07d4a4f8d7083eb1aec0d8804e83bb07dc0fa8d6d1ae607ec6b8965b2cc219840188009268a386c13c868519360774360846f1aad077612f8d670cc2004c523921f10ba29ec67e81dd044907ee004962b19fa07ec12f8c9b1832099c3758d6b268a35ba0fdc1f7002635cc0fd8d650f96326c7c6839283f75984b2c8d6b0eea386c3aa8a470cc2107456341f7807e596a0fac0091936291cb2f8d6f1fca3e4433380ff1ae20b2c60c86ed1ad61d54848958f0086097c1998163242a33f20f4c627075a40c20dfca050f8a07020dac201079d06c63e2839d081200fc4d5814f0f8a16cc502839b2bd652b43f883d683570fbc21680ba81cf07dc730408d9892039c0468bb312e20f6cb31408d811a039e8d88d7103622ecc0d58e1d007e004c55e87770062039c6fe41b198921bac44e8e18835746c4ac38d7100122af41c28e1d1986097c379876503561c9439686ef06160a7c155837f296a349c1ee9598835706cc3ca846f25ba0cd427c408d8e7606cc04687c52d3236bc54b8723055a0aac0f940e78422312412f8009198617cca928b191a4e238447186eb10ce233470c83450ce22b5439c87330c7e15a46f8405d81fa039a002c00500b906a600292ba833f00148e7419d800a168201dc00500750626002923a82eb0014424416f800a29c20acc0051e390446002811082830014783413d800a3f1208ec00523c1046e002948c821f001444c4105800a467207ec0050fad030e00280c281f3001440140d9800a239a065c00523ed02ee002921a817300143ec40b7800a24a2050c00523d9027e8618c0d2191024e0c081e881231334978408f987e1bb46fb408d80c60362045cbc72bc237ea036d5e11789015e3768cd6804f009c72c80570b62372a013c02701162f2c02b8dcb2bc201b2045c08b1c9e31943c286eb113a395a045c6ed18c901b62d38dfe80af015c72c808b00da393a045c0571cb20ec40048cdd0b5258ac2ce89ff1bfe34ec7138e5308b60c9c41a406d8b3a389c1d8800919ba))) (q (ReplayFast.packedGroup 6 0x83c69a40a5ac9605da02bc05717e50276af08df681331f54a6d958708de1cec330834e808b011c0b480030efa05ac20180d707164eecb8a8a590e2621dc19b87c500623d7c18a922f014e4cac23380af00064eec19b8545269a011412d8038812f00241ab820f012e02646bb8b9114ba013c650921103ee02746c591072016246c491812711a623940d783e11b0502761ab8097041e2e4465092110b4607da04cc09706ae083c0048ca1172257842c881f6812f0d5c02786bb06ae083c1468bdb18ee440c48d892510ce222403e96032b9a0b6420c8211153d01f60048cee80ab169c023404187c6501c3f4920e801713f421a94268007554c005806f00061d5439f873d0eae1d640208023055a2ad414f9539094a02f402a94f71d09015625784b71d05010603e804105623aca020c07d00820154005806f012e3a1c76184b71d8d01f60208055001601bc03e8f59012f002c0018799012d01f600580030f3201f404bd12d22be13c203ec2b11d620ac4005806f09663ada02ac00b00de000c3cc87550eae3a4c03e8e8f132a13d47488445096a11fc02a8e7e80fb002c03784b91d29010604e800b00061e6403e8097132a01bc3cc87550eae3b0c25c84bf1d7a0104742409780fa027400580030f322654762407d801601bc240807d00ea12dc959407d80fa3a2c1588eb680fb0274005806f0f321d543ab84af09663afc74380418a2a1c0c02a89928017438c18f80410016013c09d80be801701f400540418016010403ec79301ba033442040418ea61d5476f400b8b5a2ab439e800b07360df2005c0c901b6022425580030f321d0400582a5055601f44e192e5040e07fc2e88041080e0262020c20703fe12ac7508e991d123b247558ea51d3a03b4921804104821fb43f787f523de2084421889106ba0d84052813704da4a3ca1b407d812e000c03e40a58cf61b2203ec7430f3640b43a1879b1d763a247558ea5008209041e4807d276a1fb474c91d51925025e001809681331d543a980588017032406d80030f321d5439e87930ea61d0400581cd13c62d2c2e880590131002e001800b012e02663a1879b205a3ad204bc7550e7a1d0c3cd87930ea617b43df83c9035a01662bd81370d61002e06480db011212ac972820703fe1e643a085d10ea61d5c3ac8e811d3e3a5c75a8e9b1d6603b492186370fda1fcc0758013102a29d48eb890b036654c40a54003863e000c3aa873d0ea603fc00582a507f21f82005c00301fe1e4c0058a63009d002e00180ff0642043418c873f27065a6404c8ea31d6e1a342ae830b0eaa1d4c3ac80a501f633b46cb86c500b239dc47b8eaf0ed220548ea92e51386002ca458e971d3e5c2c04b40fb8cf63ada04cc0030e7e1d543ab8759053e0ab4011965d156a058403740598eaa1d4c2a18d9680071d5439f87570eb2000c04c809512a64ea4a5c81071d4e3ab474a804705a601644e589d9138a1bc476540038242000c5568a0702261212001c1210006040407d87930ea60ac42be8eb71d62000434986f3108204ea090c00301f61d5c18f82ad0562048409a80472c1a3a8c000813702e23adc2ae8e970286131c7588b731d65050e3ab8eb7008e1d543c9806f04ee1b048c68d9310be1e9a09ac0fb00060ac409082ad063e03743a986f30f321d543a98ea300023adc03486930d223ac475c8eb3014a0a142be8e9706be3abc92d89c31d6a3a7c21181750c6e1afc72f41218e7a1d0c0bc41138a323df2001c31f0005043639f93a9009e041a001c0ff061604343a981130de6000c7be86ef0016166c03786bf0241002e3aa87531b2e35240058e7682273df43778755026e166c037811302434acc7458ec7253e12ec760411380de09dc3608dc71a8a0f8c6c9410d8eae011c08383210c4a3df43c987990e7a1d040e081e90b364a7c090806e820f1d543a9875912a652e47788ea681ff03ec3a18b1e81f70a9c152859b00de3a0475b84bf1d6503a62f9810c80df03a4037801b01fe211a074c0e9020e0d3407d410d8a5a293a074c06f003603ec0748d1901f604d4089806f047626943db87cb2c560ea4601810d0dde1c9cac98fa9061630c4aad8c2e821b0f8c19387650c9e4fbc1bf8931126624dc13482630cf6219c487887511e6222434e916d021a5adc20a843d0ac207840d4413580122502089d1b1182e08ec083c01b00dd03a6037801b026901be03780e901f6044c1ab80090362050c375810717d9050e08381768227075c037801681d31edc037c06f03ae057c037823b02262d540eb806f0476044c0a180e9033605bc48d800901f62fb435985a3185505be0eb875d03362494444892311ca246488480c7134a30c460b8b5522ee3e84108803107ce30bc80b816f0c7903a6037813503ae044c5d380fb0336246c00480e90d662f4c2c881430d862494444892311ca031c2d183490ec22a546e9821122ee46247d0864103e217dc082c2e701ee04120a1c1d700de005407d411380de08ec089814303ae066c48d88d3117e04d461d8c2b18622cd4617818f8a5a17cc426414383ae04d407d8669033624648848015028600941c483dd187630c461a8ed9185d044e0c780fa80df075c339800900de0d5c35d81d9020e2dac01f80eb0d7632e44f0819b124a222449188e5123244240638f19006232646568211202e) (q (ReplayFast.packedGroup 6 0x35da053c06d014a340c3b1806f014e362c3c5891922ba246c4698097009e02e459a8026817317bc29890fb232e13347c88d92814f01b405280731a06000c26b8096814b02940368044814b01b40048073014a02e46778c771662025c02780a1242a249444482d9014e104a05cc0a5001201cc05c80bf01422464492910910e202f205fc3e301d64f8c2c88cca8173000c052806d0c22025a052c06d009e01bc6a580a51a5a441c48d891911a6457401880272a2a180c87c885b1a8902962c8807380da01bc0048073012e1c52039c047017e07dc65080730006028449188e51b32013c1ea85eb02a6009c58c938f1b1501ce050892311ca2464884891b11a622fc681900b026604ac09392151b32295c0d9820b2892009c610828104c2116405c80a5107601ca05fc1b3008e02fc4fc8c8f19de0f8c88193db2366371c48c89250bda07942879109111223e407982e9033e38ec2f98ccb26ba009a05fc003008e013c1ea80a1123624644918925117e234c884887111ca02fc6a58d210c2200c42f58d3d004e02c658c820b016102fe46988bf008e1b2c3b18327201648541b3804b017a384463b812b04c2054c013852d0502116405c82d9104a22a4918928f26662dec2dd40bda016485402583270ec60d9c44495a91e8e0f8c8d9941b028223e48a2850f05d2079434b828301e6032c088906a815f000c9b840a58be65bec80b838716320fac1f48acf0a3e056406188af104e4a3c9be85bb0d9e14dc26840a1a31a5352036c031093e0fec03691a113aa08e467180a1004e17cc521812e81430fec69e8bcd2422004a047c00328cd01b61cf83fb00de08e45fb80eb10360c7c3e8849f19de388467491a91232442401887b3004d015e15681f2804f000c03691170f96009a020c32707c621a2013c00300da010401380a101aa17a41ea923c8083029405e806d0f420284047804f113a360c69a8aeb0082392438286672b52082c15e4041800601b43d080a1014a023c027889d017a1844720805700da1e8405080a5011e013c44e80bd1b0634d41f193e31c3e010414280af064e0f8c9f1957d283656a47a391b30256084c287810e817b023c09b80a0811f000c04786cb0c3201b2047c00300da1864001806d017a02840cd89230f42184444e808f017e1bb472080c900de0024ab68cd71c3e55f43c1812702e6247c03685eb014a02843768d8307aa51040cd8925111209ac20a86ef04163c0c1cd8567024a2b72064c0a5014201b43768d8307aa51040cd89251112258c18081fb07ba0a2c13540bf80da1e8444e8c5d01920f7405f40c9800619cc036833707aa5104050819b123622fc1e3971308ba068c0ef8457142215341a985290f062c2c10f86dd015650f205fc06d0bd6029460e83d528820284063875d04d64d4c377820b028a0af40928218817b000c050806d0bd202f41ea94412cde4e3c3768c5b07120f744968591238502f603687a107aa51040858e4b017a4d3429c866f0cda1a9205ec0030f4201b408585e907aa4e3c72080a11c3e4f8c053c3dd0711015e0048056814b275403640a181421e8403681b70cb1028600180272ce601b2045c5ad00dd01b603685af0116028204ec45b00dd022e05f80a7014a02f4045809d0336246c37686b3187d02f604580bc814f01b401f80a6814b01b400480a50012588205fc5a300d9029601f8cd681431964045c03f00db0284004808b191601b4a4f802701d62dbc05280bf00de16644a28cc6817f01b400480a1293e022c6458027014a03ac5b780bf197625142c78cc6817f01b400480a1293e022c645802701d60294a12859d198d0286052806d003602845e28e412c5634d4a4f80272cea24ec09886b1015f16446fb40a180da58ac057886711062194438910900da527c01380a50dda302419383e30ed253d4ace96b7228a105420983670a1e07bc17980f3014102be3768c0900da527c01396030cf602bcae685a90b3a0ec44cd8de921ad02be036859d0762266c0e490d6814b01b42d491b103ee46c40458cff23622e3c0048c9f026201b4abd859d1ae9022eb15806da36201b46c08d89011602946c186ed183902968d88009193e2e3caf081f70d7619849c5802726f201bc12f918d242a246c48c8cff10ce45749a683451aea058ca8d8739232e3612045d1b10012327c5c795e103ee361c37480bf1b0501b6004806d01d62f0c723808b029e39043768c5a81175784009406d801201b45e48cdb0422022c05286bb004e02bc6fe8131230e59d47128d3915aa2bec3bb40af829e022a052c06d20d23952045c65900db029404580af00da2d6caf0808e80db1bb4036808e815f46c40228027014e02bc05ecbc50dda2d6a057c19b12462394108939f0b220d4a045c08b0cc2110404580a50d76009c960918d124624944728889015e57848bb91891a3a28246f340af97522d6c35d8027015e2dfc4b48116815f1984a6d806f0d76009c8c689232ada2edc9608a088117029400480af01c602fc04580bd253502fe071914e817b5784375914f187d02be8d88045014a009c09d80af0dd22f1c04582110b22388c77e40afa362013c0cd892311ca2f1410895e11bee1644adc40a5801202940048b6f042202bc64586bb2b52009a057c00913e6015c33087770d0a110456a8457040232ea053d1b1012e) (ReplayFast.packedGroup 6 0x2ee27c8051039d022e04580330062168c013820f0336248c47286730dda06f41c8963f0dd201141088b191901022e00586cc806700cc00583d501da022a054c1470221022e02383d5026e1bb400980c703360cdc62583b5004e0a3caae891f187900ce1ea81490b2217a4adb85a3026e055459a808b0c525a5c29e838907fe543c5108139006619bc409841709ba02a4488408b866e16440e2400b801202ec005820f0336246c45f8031004e4c3c045400b841e066c49188e50a96011c37680db001657845f5918901ee0562005c20f03362494444892311ca246c45f80c70a96011c3398b5316ce0134b1a8031004e4c3c8b0828100160e1a05dc5eb01760f5408640bb82aa04dc0cd891b11a622fc2a58047004a0f540a98027261e01bc4b1830103f6100403f81030072055c092874b0452057203fc19903460f0c4b393328057165c03f817300560e6c19b855e805700242c880bb00fe066c48d882d0056082c06085ed1096009c07b80cd021e17cc0758013179a04c416e410f99c633ba07bc19b123622fc37680db0be62d9c5ff8edb1895036e376819b123622fc43380eb002619fc5ae40c1841600ac03f8591018103367708b5e8183031c77e80eb018228ec0fa40bb8b22011a05cc5a700e502d60a88072812323ac013402b805601fe2cd8072805700ac05a822d0b22004c0cd891b117e01fc013859b00de4c3c04840b58b2208ac0238229004a02e2048c22d0056082c115819b124a22246c5891f082900ae105822d0b2208ac015819b124a222449188e5018e0d5c02386411dfa140404880bb1656366420c841501ee02d205dc3d5041608b42c8819b124623943c28641018e3bf428085ed06ae2c642ff80270a824b542ef83a328b6166c0c9818b27b2071c346806f0a22244428f82e1053602dc00040b585ce07c40d54091818e082c77e85ed26ba066c48d88bf004e4c3c0a2402b83ee004c0638efd0336248c4728641124a22241ab8047082a106417381f100562afc94480ba8057066c4928889082a0f7449188e5163200ac013400f801233b40078d97021e11d2007c14301b6082c066800f006202d4707809117b2009c48085e30bda165c16785f10819036e0488bd9016a383c0988160819b02445ec80b51c1e04c463a840f1cbe04fc0b440b58062009c04885a302d502460078e770122040408c409187aa003c01880271cee38cc106876701221ea449b8889082a104c10580f301da058a048c00f07aa39dc07680cc801f036c0b787c717b2002467680b5004e05c470781310306178c2d6942f001e22f4aeb833711a217b4048811282e3168c0b7c03101b60024676849f1b2e397c5ec813f02de383c098816918e905be013816b9cbe3b7c8d085a7027e01bc2c88e330bde14c42c0863b099a238c7c888cd232e1bca0b4c2db167e55d20b0c1c318e9052e37a8026828b166c037411982aa397c0a580cd02a6009c08c84151106220446991090f561ea437787312b9e41642dc41198bd605a419b83d50f0603342078b290416537c092814502c2045c0ea8103023105a66a485911c1e15740668e5f0366052c8bf8f09126224cc105886711a621d40048ced2d6e45b49e081272302512401341639c6614c472f92131262234c2fc966921f206640b185e922e9058e72f8e33242624d44728931117e17e43d08e0f1ef255b4099854d0f0218e2066ce5f16520f741f183d51a920cdc0159713078e009c0cc8163019a38cc32892290dde236444484191dbe082c1658f03028a28fa066c3e31a921e0c2c883dd07c6352419b97130332068c015802707aa0f1c0b18e5f1652383ca0c88d911123b7c20c82cb0416077c0a280cd03f5058e20883dd1cbe2ca476f83891c1e14b42bf41619cbe365c6768199034e052c01381630826058463a41639106220446991091b65058676f8d9705b254946a486710de63b64498886711a646bc1a241598062009a0a5c6350bda17e479e935d1c65043e6cb87d107e2352419383f51cee1da41e8810f01ae3d7c4328bd92b9a383a087c8d122120f4476f80312342043c0138f3d1c1e397c3d2852d2ade1bbc4c387e282870024676405582b2006c0ac81431afa015400b819b1236219c0048c9d02962c0412f834b024e28d40944143801232740a58b8d028635f20a5c05502c2052c0ec8d7682c335f45268159127e011a0afc19b002d015602a81599aee052e3768c1a80ab35f40a580551afd052e3d08c1b02961bac44e8d7a82972e340048c9d1afa169c0a1d5e103ed000e00181ba826b000c0dc40e580060392097c003049d04860018a02822f000c10f411380061ada088c0031665043e0018492821b000c9c7410b800624aa083c0030c310406001861081ff000ca2f40fb80064ce2076c00328b9036e001967281af000c88b40d5800646e2066c00324710326001923c818716ec86f863a817f000c3a5838c817328bc4cf40a7a6264a7202bc5dd004d005e02b8016814b1ccc3ae8763068a325a02bc07325824d14052807325ba198405380090aa6015c37780472c1a4d1412f92dd08ae00fc018878b004e246c48c88bf221202e202bc661268a01bc39494fb00ad02e602382810026405c5d040a7829e01ca052c00304e209e43308f910e0a563c199912d2bfd01ce09b806d80da01cc05280a70b22)))) (q (q (ReplayFast.packedGroup 6 0x54019839b068a0d2c194832b026604c403681552186514c3ae89251112248c472800901c6433c21a805d0dd62f3c4c08bdd172a048c07e800d0f4e013407c405d8eba24844788b6316c225345a988a5024601741f287a680db27540824059800a1a2c00287d5002a1e1410a8005002a1f54019845729b2009c2ee819b123622fc2a685292dee271c23d909100861e1407f80a7150e4f642f6955f0fb5013e0238005002a00b4019819b123622fc33092c1009e097c01680330336246c45f8867003e0164031c4572125016696e8004808700cc0cd891b117e219c002801f0086016412f83450e72153422b92dc80b3001402192c10cc2011c00a80330336246c45f804f82ce115c4e394d901da0462021c047002a00cc0cd891b11a6001400f8785165a1cec02186eb13b257843bb8a0b16ce06940ec87df0b36009cafb820480870014023873b165a007c00a80330336246c46987851cd22d24af0877714162f940d281d90fbe166c013864b1c7900ce02380331896599c00f804700662b143c280150336246c43380050cc2010c9a2825f068a0c94054804980c616ca019c0150026066c49188e5000a00cc02486eb1e320774083803117622d1401340498066066c00a8f1902aa0054009892311ca021c58c81588067001400a801303362464884891b11a6219c00f8661268a097c1a287390e120562016c005005a30143758d2500c6005a016c02d000a011c3c28033182a1bac44e8d528067005400f80050396097c016921f1236219c45f83450e72153422b8078805b0264002401d85d204f200ac03f000b0074005802d1ad6011c7088005051a3482002c01d001600b46b580471c22310c55380c70336246c48c88d3221245740198013100e1bac00a867107ba0f9470583370062009c80b85f307364e746f580cd000900ce005801d008e38440cd802d066e24648ae8d6b100e19c4018839b1c16009c01983dd273a37ac2d686030a62465c03740338f9e066c4928889134209aa016c01d001600b478c8d20805b27541ab8009016a3884016401d80fa0404036801d00e6166c00e807d024e01cc03f804f0d9600cc023800b19820f54024820b0442260c2f686b126ee1d3c3d840498016011c3c280a11246239448d88d3117e049ca24802700b2043414088c3009218ec455928e80ff02242cd82528067002c02380a1123221c48848925003e398469e80bd13aa362a00ec07d02aa19c400e84ab0d96066c48d88d3117e031c023800b0b360e6c04481111e6e434c4d390cf01e2115c27e94270a5e153200ec07d02aa01f42f5801d024e011c01980e70bd6066c49188e51236234c063800b07aa054c19b80270a5a030c9b386b1015600ac0a38783017e049408b4033824e01f42f5801d00de17ac0cd891b11a6002c1ea8153004e02c40198e290056267c0ea856700fd01f600f80470012002c03e810f00da04c42e68973179a02441cd80150ce20f745ea8137109e044a048c0090016025c0e8407d80da007c005813100fa024478c8b908123002c00f8131008e00244d7918d16be049c2d6806f00fa24648ae875d02560cdc2cb8bbb0a56024406d815b0ad6180c0ac40db80162eec29583370736031c1ab918d123245743ae81970abe082c5ea835524624d4ca66856d061e0b9c1f38607023902460058bbb0736031c8c6891922ba2484478875d00ea01440c3855f17aa0d540ed95151146052c5eb407d8b5a01ca036d57d003f04fc03e801f00162cdc0048b71012201bc03680db001600240cd8031004e00cc0a14091827e01f400f800b00122dc44fc84ab231a46c465080910b5a03aa0a1c5971995025e8d88096803f01f409f8009003e05dcb2686eb007e2fbc06dc0eb01b6056200fc1431e324b04330819b1246239448d88bf00fa04fc0238009007e4d143bb868501d6007c018845702320824af9918916d9050e09f8099808e026203ec0470012593c023800b00fa1984004813f198a28543428e1b08ae1f9c6698143066e04820a1c00b013201f2058d18d1246239448d88d3117e02c209fc101008e002c09f8b3700fa0024075918d1236234c45f815502a6063c013413f82aa1e1444e41378336248c063956d00090466140854d004e14a40b24113977604c46f540f987ca0f9c07c4111899a138c01386b11185043601386b10b7645cc4354105a66e57b41f88031072e0e0207bc5a7002d00ce48c91091236234c019860321f21b3caa540ed81fe009a06dd18d1246239448d88d3117e2162060c845004d026604c801681232494444892311ca08448c494d1082a106428081f10209022e547809e8033179cb7c8018802b066c48c9109018e09ac8d3955d0dde0242005c015001501162e78026806724648ae91091236234caa58603019a0bd48d3400b801600cc107819b123624644699109008a011c04585e30b2e1f3c01880270dda312c61e822f2a96180c2dc86ef099a3b94395408b8016011402381f700660024107819b124a222449188e5066e1bb406d808716ae312c8bb939f07ba3b3461e40458ce60114019808b0b22168c36585a700621bb4037820f0336248c472891922ba442448d88d3018e03040768c6f16ce462461440ed804e03048d38f2705ea03345ac8c1b2312313a066c5311596465c10b90f88183009cafb85f32d3d) (q (ReplayFast.packedGroup 6 0x35c44e800f0bd6007c1ea86ed00f201cc2f9941911ae24d4a7a804d066e19c406187651db21e941ee86ef078e3c0c4ee82cb005207eca28891100be0daa01cc6ed00f5007e006801e804700240d98022804b2bdc012401f8042022400f809b018a033c06880d3004a02841198a80803f0404044802102aa00e400f80950142027c28d8f1e80730f544ee83cd07961d3495c401f8112055404683d5020628940ea86af147e280401c83cd003e022c4bf8ab3013e1b742bb80fa811b0234048809e8143003404480a081c7002401540bd813a20d2027c04f0262010a043c087008902d605e90d280bb02d402c85ef00b9038604b812c81b7015c04b80a080df120c03740d5890e01ba066c4b300dd02f625a806e816312fc03740ad896e01ba055c4b900dd02a6257806e814f12f403740a5891201ba013c5d1004d02862e98026813f1754013409789c6009a04ac4e5004d02462738026811b151c013408b8a92009a044c5df004d021e2ed8026810b006c046408381ea384203ac3d5010d019e03381a8805701d401580818dda0ad400740758042013c040809100561bb4007803f01d601d42a7802701d60204330802308824b74045845722f24622040c0810009008e040802300090206375802a8047008c00786ed0055008e010889d004501d62f685f30bf2009c422809e80a71bac00240378262461a017c099042201e2010c6bb00ea008408a87710149008635d87c500421d34396802f05620ab48c88687001500c626393b2805f1f1403a86bb02aa281439680e1005e1a9c0e6402f8f8a1cb4190830b01c25a6404280210e9e022419f833d00ea1aec0aa802f23220ae40188197040606fc04b80a08063002424b814f1ead00be35d87c50e5a00843a694fb293e002a010c6bb00420bdc3e28a050e5a00bc04a809b290a5b52017c321155a014c20381b480431f143968321005e014c01080750d7605540568009006e020c3e2803109ea179c3928a05062a020405340538f8a1eec02987be814f00dc01083c7021627aa042c0750d7605543e2877d2776100caeb947f010a0e2c40780e4814b053c00540a1801e1bb4036409780ea002400d814f0162029c05080ab014a4d8c054408981aa053203ac5af007e003c1d28074810f0cfc35a4081880e04540df40758dd20012008c6ed001d001600880972362022403a80bd000a021c108800902ee05a409381290015004605e80810022002a05ec00500ea00240bb8155236202240028087012e02f4064c21102d1000e0019166801f000c007408d80060232051c0030145031e0018ad88187000c37940bf80061b9a05ec003103d02ee00188228173000c5cb40b5800638b2058c003141d02ae0018a388153000c4c640a780062c4a052c003157902860018a6a813f000c668409980062d9204bc00317c502460018ca68117000c66140898006367a043c0031ccd02060018b4280ff000c683407d8006312203dc00318d901e60018c2680eb000c63f40738006320a036c00313a1018e0018d4280c3000c6d1405d800638fa02cc0031cd501460018e1c809f000c67d404d8006304a021c00317cd00b60018c568057000c5fe402380062dd200cc003170d005e0018bb2802b1afc037400b80063b7a002c003007e3b7a001c00500062c04002800301ee0e6c00582b9000a005423c8467001600ac07b839b0bce0a44a1a8ab708e5005600280f70736002c06385a700de179c2c88015052e022a00ac0050006002c07b839b0571002e00280f7073602040c681870016155c01680188017061c002801701ee0e6c040818d0a7a168c00a8a0b0abe164402880750056169c0af89211142031c037800b08ae13041aa8f7b009900560158023002e0054005897914ba0844582402b8322001400b80f70736179c01585a7008611e4b2a8995008f07cc0374043800a000c07b839b0b4e179c0c88043151e0a5c15c4043802e00142f380f70736169c05d806e8047001407b839b018e416a001c043000a011c05c819b1236219c4168047018e0054005825f002e00240018127092e0d2c1cd824d16e232845fb821b213a0b54aba4003804600142d38031008e01840b680c7008e0014005839b0b22000c3be86290d62435a011c047018e002401180050bce169c2ab96f929d201bc3a38235094a0e6c04f82a303290136063839b1ff5011e0a78004805b0a4430240178202005c0aa401fa4a2009a00bc01f002e011c3a387450efa1e0c016800b02ca16343588629003e005c063839b21ad011e00280470aaa001400f8017008e11e4233812f144200142f49434808f00142c88043254213340238005009a1e5c2f480c8809b047c0024047800a007c0fe853b004e14a42c6800b002e066c48d88d30d6216e2021c5a3000900ce29d8026805b2c74002401f8b4e001200ac0051e3203da006c1a7004d0016002800d06ae072c12f9215003d0036002800d062e09e4138825f002a011c063813b0cc2254c00f802d002634a43ae8033068a1ce43c5891914f6442452f8026806700340638047241a34a2016c005001a01ec22b802d10da21bc46289250df900b6002800d062e097c03d8457008e031c00f8009014a0d1439c8b40801b007c016819b1236219c45f803300b2097c031802d0336246c433801f009e016412f80050086) (ReplayFast.packedGroup 6 0x14c2f6801300a227340068028802717b400485f300ae03840224011805e009400e80010026010c01e8011166e006c6f5401180125ae402180530bda17cc2fc8010803717e402940018042000400d804f009a1bb462c401b805e38d2000c01d00660154052876b004a00046a58d29013a1ba47f580591aa5000601c805b004a00ccabd8131064e0154052876b017a2f6c011801f00363fac05580008047001c2ae802280b700cc02a8025001233bc64b876d003a00bc6628cd3013a02943748feb02ee01662f6801b012e013c02b8747008901560198021007e00246a78e7119ea00740178e1703a614ac04e854d118e21bcb028c7c80a70c9c1f19525296e21e41b14037842200da028cd3d2af638a200dc5ef0c06006a001c3a90005013e8c88002809b1dd4001404ba3623632024d1b100a9010e8d881f6808346c45c8403ba362362a018d1b1194500668d88ca0802f46c468040118dda1ba462380c11879003e1d88002800f1f2c0014001800616c4001962b000627fc00191b10022061c810819120ae0784869949f001e429c0208043007600042d7859d002e129c86690c50a0a1a4ca758031000d0046007803b0575003e001803b002216742d482ad1e66434c00780a7217e318422180191569010e8d8800309f6429c02190b7228e0602021c0410076000417280690086036406587ed05e240840c3817f030a3ccc7fb807720ad010e0f681e32042061482b404181de03cc0c89056800f00ec00082e5023602dc00385890312061c799403b800646c4008859d05463ccc032803b0d1a0a5c14f90a701de527c869800f014e0eec85f90d5048a0a640c090d1033a42da01dc0030b3a58ac15180df001d004600189ff2c5601040c3818d032240847fb905703c204240088043054e429a008c003236201040c39021031a3fdc08490710096064482b81e12c5627fc01085af0b3a00041208017219a0044862843b0076019c85b80318ac6024c8684011800646c40008041030e434cb1589ff004216bc2ce93e50062129c86a90d103021a442c480108083010415c40178006167489690c521a6005c0248693030e06340c88fb703a640847fb905701aa01bc15f404980061674275912d217e02a48624043800603cc838804b21a616742d490fd01be426c862824305c602a435590bf219a1c0c27583051f6e02cc85b404180063ccc2ce85a92c56434c00780a701be42fc3b99091248a5a3c02d8795132900fe4ff80028037000c00d80e6807b000c00d86008073196c04140338b62000a017c59d000500b6193876d013a193c038402bac56000a014c03d00250036044800c804f1d943b381d2804b16bc0014023800627fc22a90c8803b16a4001400f802e003c864401980061dcc6ee94528023074c69f85f91a9d003e05890c48017006c001c00b029e000a005c00f003a00a4011800b00220262005c02b0042002c012800f00320044039807b0c465254565401980061644013400b8006008401580230bce16440058097175e0062015c5a3000500a63768078804b008c012800b0042003c37680030b4e16440168073005202943b388df018644247c882750f52017404b40298006169c00e859100f200b40398099014a188c061827500f5009e376802c804b007400185a70042003c2c886ed00f200b403983e3014a01340618671001500768d080028033025c0198086800b1334ab280968007008400c800f0dda01f4001802d00e6001403d91b1001e1bb4012801c800b006400786ed004a0264001802d00e601f43748005120e00ac35989312b261bbc91b80971dd100660018021007e006400286eb004a009c047807d005a01ec039809900ae17e41cf802b018e0b3c8cd86cf0c2d009e0128021007e006400286eb00fa00b403d8073003b0264017803701c5006601f8048802f005c05680cd1e65005e05a8f3680070094001400d801a009a001c5970006038c2c88017010202fa00bc0030b22005c040807c802f000c1e880af00ae038c027817d01020132001c59101c60d04027800301460064031807f01920132001c02101c60d042c8855d002e02fc05c802900061bb4007803904be0214a92837f0082214c73d812b0bfa007201cd34500a5005e071802122da219c441805f002e010c03080c900b1005e2c88021002e45b4433888300be219488487690dda1bac007800500a200e202fc09900e601e43f5807a80a345b443688c50aa21bb422b86eb001e4b740024017802e01f40fb80c90025013e19b80e30b22014402780be80a33c6419b80e30b22014404c807d00f20e6c2cb807b005e4e741ee84151106219c45f86b30696463c007825f17f1014619b804f828e1bac00286ed001e198496081208073030404b85ed146500a60278050804b00840db8023802204044ea815500da0f540108073003e00941ab83370046543c1c481a107ba04e403a83cd14520664b3480ba804b01b40aa802507aa543c0d08a21027204d408140258202008e4ea81550042227400780390042055444e800f0046007c014805f00f201cc2f98025009a1da41f183272a4a19dc0744025804201cc0128155003e0f5419b86710792030c1ee8ed9126222fc469818e80bf00840aa889d002100960aa80210332275444e800f00720094014c6ed00f90096010802502aa))) (q (ReplayFast.packedGroup 3 0x2747f54003809e1d1c0088001005e00cc0128009001a027400a80eb002601ac1f18a610dd205dc02b8003000a011200ac0330022003404e8001005e009400a801b0a56450c45e88c70dda302c884920b0281006e3768c4e802b00340198011013a000401780130dd21bb462a8001001a00bc01f80110066027400981d3002a1bb40278745000600143728c07007e43f4008800107c642bc53083c301b5004e0038a8a801b001c0088001005e0094004800d1a5a34f4647803701ae2e02006c011007e0004017802700660094004800d01d633a466580a50bf238ec90c941c801b00040278747002200bc012801d0f42) (q (ReplayFast.packedGroup 1 0x2c008803f000200bc0138033004a000c0248005000e012c01d802d002d001e0038013013a0e4c45f953701ae0102002c00901d600c400c85f9014a) (ReplayFast.packedGroup 0 0xf005600cc0008187007e011c2be84a5094e00d406e817a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41526 : (runProg 6 (evenMask 217) (s41526,get4 s41526 0) p41526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h86 h93 h102 h104 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,Z7149,(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4295,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1591 93),(R Z5209 u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2412,Z5768,Z2412,Z2412⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3614,(R Z7590 u28 28),(R u84 (R u76 Z181 76) 84)⟩,⟨Z928,Z4490,Z928,Z928⟩,⟨Z1765,(R Z5309 u86 86),Z1765,Z1765⟩,⟨(R Z2584 u58 58),(R Z5990 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3818,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z4650,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z5436,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2849 u56 56),Z6772,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u76 Z577 76),Z4105,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1388,Z4960,Z1388,Z1388⟩,⟨Z2230,Z5625,Z2230,Z2230⟩,⟨(R u121 Z3059 121),Z6905,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3441,(R (R Z7252 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),Z4334,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1643,(R Z5241 u86 86),Z1643,Z1643⟩,⟨Z2440,Z5791,Z2440,Z2440⟩⟩,⟨⟨(R Z269 u38 38),Z3656,(R Z7671 u116 116),(R Z269 u38 38)⟩,⟨(R u84 Z998 84),Z4559,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1813,Z5346,Z1813,Z1813⟩,⟨Z2637,Z6338,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4679,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2052 u38 38),Z5467,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2877,Z6822,Z2877,Z2877⟩⟩,⟨⟨(R u93 Z628 93),(R Z4202 u86 86),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u76 Z1432 76),Z4997,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2280 108),Z5649,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3211,(R Z6966 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z7333 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4423,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,(R Z5270 u86 86),Z1680,Z1680⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5817,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3710,(R Z7745 u28 28),(R u7 Z316 7)⟩,⟨(R Z1044 u29 29),Z4586,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1842 u44 44),Z5378,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2674,(R Z6622 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,⟨Z1288,Z4714,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5490,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2952 121),(R Z6854 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4232 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1485 93),Z5028,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2321 u61 61),Z5680,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3261 u125 125),(R Z7017 u104 104),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R Z7472 u116 116),(R u65 Z71 65)⟩,⟨Z869,Z4451,Z869,Z869⟩,⟨(R Z1735 u38 38),(R Z5288 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2538 121),Z5842,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3759,(R Z7798 u104 104),(R u71 Z333 71)⟩,⟨Z1129,Z4619,Z1129,Z1129⟩,⟨(R u102 Z1903 102),Z5398,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6738 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),Z4075,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1361,(R Z4932 u86 86),Z1361,Z1361⟩,⟨Z2204,Z5596,Z2204,Z2204⟩,⟨(R u57 Z3021 57),Z6884,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4265,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1559,Z5050,Z1559,Z1559⟩,⟨(R u126 Z2386 126),Z5703,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3326,Z7074,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R Z7164 u104 104),(R u1 Z7 1)⟩,⟨Z754,Z4300,Z754,Z754⟩,⟨Z1597,(R Z5214 u86 86),Z1597,Z1597⟩,⟨Z2420,Z5773,Z2420,Z2420⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3619,(R (R Z7595 u28 28) u116 116),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z940 u20 20),Z4495,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5318,Z1773,Z1773⟩,⟨(R Z2611 u118 118),Z6018,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),Z3825,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z4655,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z5444,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2854 120),Z6780,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4114,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨Z2241,Z5630,Z2241,Z2241⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6922 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3449,Z7262,(R u65 Z26 65)⟩,⟨(R u76 Z795 76),Z4342,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1655,(R Z5246 u86 86),Z1655,Z1655⟩,⟨Z2448,Z5796,Z2448,Z2448⟩⟩,⟨⟨(R u102 Z288 102),Z3665,(R Z7694 u28 28),(R u102 Z288 102)⟩,⟨(R u84 Z1004 84),Z4566,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1817,Z5353,Z1817,Z1817⟩,⟨Z2656,(R Z6410 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z446,Z3868,Z446,Z446⟩,⟨(R u57 Z1244 57),Z4688,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z5472,Z2083,Z2083⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6834 u104 104),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4208 u86 86),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u76 Z1436 76),Z5013,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5666,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6975,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R Z7413 u28 28),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),Z4434,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),(R Z5275 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2493 108),Z5823,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3716,(R (R Z7752 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u93 Z1064 93),Z4591,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u108 Z1859 108),Z5383,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6702 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z479 76),Z3955,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4720,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),Z5497,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z6863,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z683,(R Z4239 u86 86),Z683,Z683⟩,⟨(R (R u93 Z1496 93) u125 125),Z5034,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2334,Z5685,Z2334,Z2334⟩,⟨(R u126 Z3294 126),(R (R Z7029 u104 104) u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R Z7486 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4463,Z884,Z884⟩,⟨(R u102 Z1744 102),(R Z5293 u86 86),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2547 121),Z5849,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3764,(R Z7821 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z4627,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1923,Z5403,Z1923,Z1923⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6743 u104 104),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u76 Z520 76),Z4086,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1368,Z4937,Z1368,Z1368⟩,⟨(R Z2210 u44 44),Z5610,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3031 57),Z6888,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,(R Z5193 u86 86),Z1571,Z1571⟩,⟨(R u126 Z2393 126),Z5754,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,Z7189,(R u1 Z14 1)⟩,⟨Z774,Z4310,Z774,Z774⟩,⟨Z1614,(R Z5218 u86 86),Z1614,Z1614⟩,⟨Z2429,Z5778,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3633,Z7615,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),Z4506,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,Z5322,Z1788,Z1788⟩,⟨Z2620,Z6074,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z402 1),Z3837,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),Z4667,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),Z5448,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),Z6790,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4119,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u76 Z1423 76),Z4985,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5636,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3119 u116 116),Z6938,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R (R Z7285 u104 104) u116 116),(R u65 Z30 65)⟩,⟨Z799,Z4355,Z799,Z799⟩,⟨Z1659,(R Z5251 u86 86),Z1659,Z1659⟩,⟨Z2452,Z5803,Z2452,Z2452⟩⟩,⟨⟨(R u7 Z304 7),Z3689,(R Z7733 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),Z4571,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,Z5357,Z1822,Z1822⟩,⟨(R Z2660 u116 116),(R Z6542 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4692,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u57 Z2095 57),Z5477,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R Z6841 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z647,(R Z4222 u86 86),Z647,Z647⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5017,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5671,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3246,(R Z6992 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R Z7445 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4439,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5279 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),Z5830,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3733,(R (R Z7760 u28 28) u104 104),(R u71 Z325 71)⟩,⟨Z1079,Z4599,Z1079,Z1079⟩,⟨(R Z1894 u38 38),Z5388,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u54 Z2725 54),Z6716,(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z483,(R Z4055 u86 86),Z483,Z483⟩,⟨Z1338,(R Z4922 u86 86),Z1338,Z1338⟩,⟨(R (R Z2161 u46 46) u58 58),Z5504,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6868,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z692,(R Z4248 u86 86),Z692,Z692⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5040,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2344 u125 125),Z5691,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7046,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3572,(R (R Z7526 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z894 84),Z4474,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1751 102),(R Z5298 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2556,Z5856,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z341 7),Z3784,Z7831,(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z4632,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5408,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2836,Z6751,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z526 76),Z4096,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1374,Z4946,Z1374,Z1374⟩,⟨(R u108 Z2216 108),Z5615,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3045 121),Z6892,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4283,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1580 93),(R Z5199 u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2403,Z5759,Z2403,Z2403⟩,⟨Z3353,(R Z7128 u28 28),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,(R Z7217 u28 28),(R u1 Z18 1)⟩,⟨(R Z781 u12 12),Z4319,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5237 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z5784,Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3645,(R Z7630 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,Z4511,Z958,Z958⟩,⟨Z1799,Z5340,Z1799,Z1799⟩,⟨Z2629,Z6222,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z422 65),Z3858,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z4675,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2022 71),Z5453,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z6811,Z2863,Z2863⟩⟩,⟨⟨Z599,(R Z4191 u86 86),Z599,Z599⟩,⟨Z1427,Z4993,Z1427,Z1427⟩,⟨(R u108 Z2276 108),Z5642,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3205 126),Z6953,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3470,Z7314,(R u65 Z34 65)⟩,⟨(R u76 Z803 76),Z4364,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1669 1),(R Z5256 u86 86),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5810,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3694,(R Z7738 u28 28),(R u7 Z309 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4582,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1830,Z5362,Z1830,Z1830⟩,⟨(R Z2664 u116 116),(R Z6566 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),Z3899,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z4703,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),Z5486,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),(R Z6847 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z657,(R Z4227 u86 86),Z657,Z657⟩,⟨(R u93 Z1478 93),Z5022,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5675,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3257,(R Z6998 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R Z7450 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),Z4446,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1714,(R Z5284 u86 86),Z1714,Z1714⟩,⟨(R u57 Z2524 57),Z5837,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z329 71),Z3741,(R (R Z7768 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R u54 Z1089 54),Z4614,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u102 Z1898 102),Z5393,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2758,Z6731,Z2758,Z2758⟩⟩,⟨⟨Z491,Z4062,Z491,Z491⟩,⟨Z1352,(R Z4928 u86 86),Z1352,Z1352⟩,⟨(R u108 Z2177 108),Z5589,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6875 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z703,(R Z4252 u86 86),Z703,Z703⟩,⟨(R u126 Z1542 126),Z5045,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2377 126),Z5696,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,(R Z7058 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3606,(R Z7568 u28 28),(R Z163 u12 12)⟩,⟨(R u84 Z906 84),Z4483,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1756 102),(R Z5303 u86 86),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u54 Z2572 54),Z5864,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z361 71),Z3795,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z4643,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5414,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨Z2842,Z6761,Z2842,Z2842⟩⟩,⟨⟨Z538,Z4100,Z538,Z538⟩,⟨Z1379,Z4954,Z1379,Z1379⟩,⟨(R u108 Z2222 108),Z5620,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3055 121),(R Z6896 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4289,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,(R Z5203 u86 86),Z1585,Z1585⟩,⟨Z2407,Z5763,Z2407,Z2407⟩,⟨Z3372,(R Z7134 u28 28),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R Z7153 u104 104),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4297,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1592 93),(R Z5210 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2413,Z5769,Z2413,Z2413⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3615,(R Z7591 u28 28),(R u84 (R u76 Z184 76) 84)⟩,⟨Z932,Z4491,Z932,Z932⟩,⟨Z1767,(R Z5312 u86 86),Z1767,Z1767⟩,⟨Z2596,Z5998,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z368 71),Z3821,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z4651,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),Z5437,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),Z6773,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z578 76),Z4106,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1389,Z4961,Z1389,Z1389⟩,⟨Z2232,Z5626,Z2232,Z2232⟩,⟨(R u121 Z3060 121),(R Z6907 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3443,(R Z7254 u28 28),(R u65 Z23 65)⟩,⟨Z788,Z4335,Z788,Z788⟩,⟨Z1650,(R Z5242 u86 86),Z1650,Z1650⟩,⟨Z2441,Z5792,Z2441,Z2441⟩⟩,⟨⟨(R Z270 u38 38),Z3658,(R Z7673 u104 104),(R Z270 u38 38)⟩,⟨(R u84 Z999 84),Z4562,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1814,Z5347,Z1814,Z1814⟩,⟨Z2651,(R Z6362 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),Z3863,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1228 120),Z4680,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5468,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 Z2913 120),Z6823,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4203 u86 86),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1433,Z4998,Z1433,Z1433⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5652,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3231,Z6971,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7337,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4430,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5271 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2481 108),Z5818,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u7 Z317 7),Z3712,(R (R Z7746 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z1046,Z4587,Z1046,Z1046⟩,⟨(R u108 Z1846 108),Z5380,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2680,(R Z6634 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z476,Z3939,Z476,Z476⟩,⟨Z1296,Z4716,Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),Z6856,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4235 u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1487 93),Z5029,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2325,Z5681,Z2325,Z2325⟩,⟨(R u126 Z3291 126),Z7019,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨Z88,Z3551,(R Z7477 u116 116),Z88⟩,⟨Z873,Z4454,Z873,Z873⟩,⟨(R u102 Z1739 102),(R Z5290 u86 86),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2541 121),Z5845,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z334,Z3760,Z7800,Z334⟩,⟨(R u7 Z1132 7),Z4622,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1905 102),Z5399,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6740,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4082,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),(R Z4933 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,Z5597,Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z6885,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4266,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,Z5052,Z1560,Z1560⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5704,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3327,Z7075,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R (R Z7165 u104 104) u116 116),(R u1 Z11 1)⟩,⟨Z758,Z4306,Z758,Z758⟩,⟨Z1598,(R Z5215 u86 86),Z1598,Z1598⟩,⟨Z2423,Z5774,Z2423,Z2423⟩⟩,⟨⟨Z194,Z3620,(R Z7596 u28 28),Z194⟩,⟨(R Z941 u20 20),Z4496,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1779,Z5319,Z1779,Z1779⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6022 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z4658,Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z5445,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2855 120),(R Z6783 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4115,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1393,Z4981,Z1393,Z1393⟩,⟨(R u108 Z2269 108),Z5632,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6924,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7273 u104 104),(R u65 Z27 65)⟩,⟨(R u76 Z796 76),Z4343,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1656,(R Z5248 u86 86),Z1656,Z1656⟩,⟨Z2449,Z5797,Z2449,Z2449⟩⟩,⟨⟨(R u102 Z291 102),Z3666,Z7715,(R u102 Z291 102)⟩,⟨(R u84 Z1007 84),Z4567,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z5354,Z1818,Z1818⟩,⟨Z2657,Z6438,Z2657,Z2657⟩⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,⟨(R u57 Z1245 57),Z4689,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2086 57),Z5474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6837 u116 116),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z638,(R Z4214 u86 86),Z638,Z638⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5014,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 Z2285 108),Z5667,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6976,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3503,(R Z7418 u104 104),(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4435,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5276 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u104 104),Z5824,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u71 Z321 71),Z3718,(R Z7753 u28 28),(R u71 Z321 71)⟩,⟨(R u93 Z1067 93),Z4594,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5384,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2719,(R Z6710 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u76 Z480 76),Z3967,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4730,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2136,Z5498,Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R Z6864 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z685,(R Z4240 u86 86),Z685,Z685⟩,⟨(R (R u93 Z1497 93) u125 125),Z5035,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2336,Z5686,Z2336,Z2336⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7030 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3568,Z7487,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z4464,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,(R Z5294 u86 86),Z1746,Z1746⟩,⟨(R u121 Z2548 121),Z5852,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3769,(R Z7824 u104 104),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z4628,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1957 102),Z5404,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6745,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u76 Z522 76),Z4087,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1369,Z4940,Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z5611,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3032 57),Z6889,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4278,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1572,(R Z5195 u86 86),Z1572,Z1572⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5755,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3341,Z7104,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R Z7192 u28 28),(R u1 Z15 1)⟩,⟨Z778,Z4311,Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5220 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2430,Z5779,Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3635,(R Z7618 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),Z4508,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1790,Z5323,Z1790,Z1790⟩,⟨Z2623,(R Z6082 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z415 65),Z3840,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4668,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),Z5449,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),(R Z6791 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4120,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1424,Z4986,Z1424,Z1424⟩,⟨(R u108 Z2273 108),Z5638,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u126 Z3200 126),Z6939,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7295,(R u65 Z31 65)⟩,⟨Z800,Z4356,Z800,Z800⟩,⟨(R u1 Z1663 1),(R Z5252 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2453,Z5805,Z2453,Z2453⟩⟩,⟨⟨(R u7 Z305 7),Z3690,(R Z7734 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),Z4572,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,Z5358,Z1824,Z1824⟩,⟨(R Z2661 u116 116),(R (R Z6550 u28 28) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,⟨(R u121 Z1270 121),Z4695,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z5480,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2941 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z652,(R Z4223 u86 86),Z652,Z652⟩,⟨(R u93 Z1474 93),Z5019,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u108 Z2289 108),Z5672,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3247,(R Z6994 u28 28),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R Z7446 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4442,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5280 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2516 57),Z5831,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3735,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 Z326 71)⟩,⟨Z1082,Z4602,Z1082,Z1082⟩,⟨(R Z1895 u38 38),Z5389,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2735,Z6724,Z2735,Z2735⟩⟩,⟨⟨Z484,(R Z4056 u86 86),Z484,Z484⟩,⟨Z1339,(R Z4924 u86 86),Z1339,Z1339⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5505,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6869 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z695,(R Z4249 u86 86),Z695,Z695⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5041,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2345 u125 125),Z5692,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3317,(R Z7048 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3574,(R (R Z7529 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z4477,Z899,Z899⟩,⟨Z1752,(R Z5299 u86 86),Z1752,Z1752⟩,⟨Z2560,Z5858,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z342 7),Z3787,(R Z7832 u116 116),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z4635,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5410,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2837,(R Z6754 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z529 76),Z4097,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1375,Z4948,Z1375,Z1375⟩,⟨(R u108 Z2217 108),Z5616,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z728,Z4284,Z728,Z728⟩,⟨(R u93 Z1582 93),(R Z5200 u86 86),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2404,Z5760,Z2404,Z2404⟩,⟨Z3355,(R Z7130 u28 28),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,Z7224,(R u65 Z19 65)⟩,⟨Z782,Z4322,Z782,Z782⟩,⟨Z1633,(R Z5238 u86 86),Z1633,Z1633⟩,⟨Z2437,Z5785,Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3647,(R (R Z7647 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,Z4554,Z961,Z961⟩,⟨Z1803,Z5342,Z1803,Z1803⟩,⟨Z2632,(R Z6254 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1217 120),Z4676,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2023 71),Z5464,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,(R Z6813 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R Z620 u29 29),(R Z4192 u86 86),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4994,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5643,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z3206 126),(R Z6954 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨Z35,Z3471,Z7320,Z35⟩,⟨Z804,Z4366,Z804,Z804⟩,⟨(R u1 Z1672 1),(R Z5257 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5812,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),Z3696,(R (R Z7739 u28 28) u116 116),(R u7 Z310 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4583,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1831,Z5374,Z1831,Z1831⟩,⟨Z2665,Z6590,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z469 76),Z3911,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),Z4704,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),Z5487,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6849,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z663,(R Z4229 u86 86),Z663,Z663⟩,⟨(R u93 Z1479 93),Z5023,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5676,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3258 u125 125),(R (R Z6999 u28 28) u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R (R Z7451 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4447,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,(R Z5285 u86 86),Z1726,Z1726⟩,⟨(R u57 Z2525 57),Z5838,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z330 71),Z3756,Z7779,(R u71 Z330 71)⟩,⟨(R u54 Z1092 54),Z4615,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u102 Z1899 102),Z5395,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2761,Z6732,Z2761,Z2761⟩⟩,⟨⟨Z493,Z4063,Z493,Z493⟩,⟨Z1353,(R Z4929 u86 86),Z1353,Z1353⟩,⟨Z2187,Z5590,Z2187,Z2187⟩,⟨Z3018,(R (R Z6876 u104 104) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z704,Z4254,Z704,Z704⟩,⟨(R u126 Z1545 126),Z5046,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2380 126),Z5697,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3322,Z7060,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3611,(R Z7578 u28 28),(R Z164 u20 20)⟩,⟨Z910,Z4486,Z910,Z910⟩,⟨(R u102 Z1757 102),(R Z5305 u86 86),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u54 Z2573 54),Z5865,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3799,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z4644,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z5417,Z1977,Z1977⟩,⟨Z2843,(R Z6762 u116 116),Z2843,Z2843⟩⟩,⟨⟨Z545,Z4102,Z545,Z545⟩,⟨Z1384,Z4956,Z1384,Z1384⟩,⟨(R u108 Z2223 108),Z5621,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3056 121),Z6898,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4291,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1588,(R Z5204 u86 86),Z1588,Z1588⟩,⟨Z2408,Z5764,Z2408,Z2408⟩,⟨Z3373,(R (R Z7135 u28 28) u116 116),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,Z7155,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4298,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1594 93),(R Z5212 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2415,Z5770,Z2415,Z2415⟩⟩,⟨⟨(R u76 Z185 76),Z3616,(R (R Z7592 u28 28) u104 104),(R u76 Z185 76)⟩,⟨Z935,Z4492,Z935,Z935⟩,⟨Z1768,Z5314,Z1768,Z1768⟩,⟨(R (R Z2607 u116 116) u118 118),Z6002,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R Z386 u104 104),Z3823,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1172 71),Z4652,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z5439,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2852 120),(R Z6774 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4107,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1390,Z4962,Z1390,Z1390⟩,⟨Z2233,Z5627,Z2233,Z2233⟩,⟨Z3071,Z6918,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3445,(R (R Z7255 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R u76 Z790 76),Z4338,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1653,(R Z5243 u86 86),Z1653,Z1653⟩,⟨Z2444,Z5794,Z2444,Z2444⟩⟩,⟨⟨(R Z271 u38 38),Z3661,(R Z7691 u28 28),(R Z271 u38 38)⟩,⟨(R u84 Z1001 84),Z4564,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1815,Z5348,Z1815,Z1815⟩,⟨Z2652,Z6390,Z2652,Z2652⟩⟩,⟨⟨Z436,Z3864,Z436,Z436⟩,⟨Z1235,Z4686,Z1235,Z1235⟩,⟨(R (R Z2054 u38 38) u56 56),Z5469,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z6824 u104 104),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z632,(R Z4205 u86 86),Z632,Z632⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5000,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 Z2282 108),Z5663,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6972 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z7356 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4431,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5272 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2486 108),Z5819,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3713,(R (R Z7749 u28 28) u104 104),(R u71 Z318 71)⟩,⟨(R Z1049 u29 29),Z4588,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1848,Z5381,Z1848,Z1848⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z6646 u116 116),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z477 76),Z3943,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4717,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5494,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z6858 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z679,(R Z4236 u86 86),Z679,Z679⟩,⟨(R u93 Z1490 93),Z5030,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2330,Z5682,Z2330,Z2330⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7020 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R Z7480 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z4455,Z881,Z881⟩,⟨Z1741,(R Z5291 u86 86),Z1741,Z1741⟩,⟨(R u121 Z2542 121),Z5846,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3762,(R Z7801 u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z4623,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z5401,Z1911,Z1911⟩,⟨(R (R Z2770 u118 118) u125 125),Z6741,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z518 u12 12),Z4083,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1364 u28 28),(R Z4935 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2208,Z5608,Z2208,Z2208⟩,⟨(R u57 Z3029 57),Z6886,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4267,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1562,Z5053,Z1562,Z1562⟩,⟨(R u126 Z2390 126),Z5707,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3333,Z7079,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z7176,(R u1 Z12 1)⟩,⟨Z768,Z4307,Z768,Z768⟩,⟨Z1604,(R Z5216 u86 86),Z1604,Z1604⟩,⟨Z2427,Z5775,Z2427,Z2427⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3627,Z7602,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z4498,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1782,Z5320,Z1782,Z1782⟩,⟨Z2613,Z6030,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z396 1),Z3833,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1184,Z4659,Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z5446,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2856 120),Z6786,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4116,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1421,Z4982,Z1421,Z1421⟩,⟨(R u108 Z2270 108),Z5633,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6925,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,Z7275,(R u65 Z28 65)⟩,⟨(R u76 Z797 76),Z4347,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1657,(R Z5249 u86 86),Z1657,Z1657⟩,⟨Z2450,Z5800,Z2450,Z2450⟩⟩,⟨⟨(R Z294 u86 86),Z3668,(R Z7721 u116 116),(R Z294 u86 86)⟩,⟨(R u84 Z1008 84),Z4568,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z5355,Z1819,Z1819⟩,⟨Z2658,(R Z6486 u116 116),Z2658,Z2658⟩⟩,⟨⟨Z457,Z3880,Z457,Z457⟩,⟨(R u57 Z1250 57),Z4690,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),Z5475,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6839 u28 28),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4215 u86 86),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1438 84),Z5015,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5668,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3243,Z6979,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,Z7420,(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4436,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5277 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z5826,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z322 71),Z3719,(R (R Z7754 u28 28) u104 104),(R u71 Z322 71)⟩,⟨(R Z1072 u86 86),Z4595,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1871,Z5385,Z1871,Z1871⟩,⟨(R u54 Z2720 54),Z6713,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4053 u86 86),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1336,Z4731,Z1336,Z1336⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5499,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6866,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z686,(R Z4246 u86 86),Z686,Z686⟩,⟨(R (R u93 Z1498 93) u125 125),Z5036,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2339,Z5687,Z2339,Z2339⟩,⟨(R u126 Z3303 126),Z7038,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,(R Z7491 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z888 u20 20),Z4466,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1749 102),(R Z5296 u86 86),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2550 121),Z5853,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3776,(R (R Z7825 u104 104) u116 116),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z4630,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1959 102),Z5406,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6746 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u76 Z523 76),Z4091,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1372,Z4942,Z1372,Z1372⟩,⟨(R Z2213 u44 44),Z5612,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u57 Z3033 57),Z6890,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4279,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u29 29),(R Z5196 u86 86),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2401,Z5756,Z2401,Z2401⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,Z7199,(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z4312,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5221 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z5781,Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3642,(R Z7624 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),Z4509,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,Z5325,Z1791,Z1791⟩,⟨Z2625,(R Z6094 u116 116),Z2625,Z2625⟩⟩,⟨⟨(R u65 Z418 65),Z3841,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1206 u56 56),Z4670,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2019 71),Z5450,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),(R Z6801 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4189 u86 86),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u84 Z1425 84),Z4987,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2274 108),Z5639,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3202 126),Z6947,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7299,(R u65 Z32 65)⟩,⟨(R u76 Z801 76),Z4362,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1666 1),(R Z5253 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z5806,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z306 7),Z3691,(R Z7735 u28 28),(R u7 Z306 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4574,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1825,Z5359,Z1825,Z1825⟩,⟨(R Z2662 u116 116),(R Z6558 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z461 u12 12),Z3885,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),Z4696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z5482,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2945 57),(R Z6845 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z653,(R Z4224 u86 86),Z653,Z653⟩,⟨(R u93 Z1475 93),Z5020,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2295,Z5673,Z2295,Z2295⟩,⟨Z3254,(R Z6995 u28 28),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R Z7447 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4443,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5281 u86 86),Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z5833,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3737,(R (R Z7762 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R u54 Z1086 54),Z4603,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1896 u38 38),Z5390,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2745 u61 61),(R Z6726 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z485,Z4058,Z485,Z485⟩,⟨Z1340,(R Z4925 u86 86),Z1340,Z1340⟩,⟨(R u108 Z2164 108),Z5508,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6871,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z701,(R Z4250 u86 86),Z701,Z701⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5042,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2346 u125 125),Z5693,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3318,(R Z7051 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z7549,Z141⟩,⟨(R u84 Z904 84),Z4478,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,(R Z5301 u86 86),Z1754,Z1754⟩,⟨(R u54 Z2561 54),Z5859,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z343 7),Z3789,(R (R Z7835 u104 104) u116 116),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z4636,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5411,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2839,Z6757,Z2839,Z2839⟩⟩,⟨⟨Z531,Z4098,Z531,Z531⟩,⟨Z1376,Z4950,Z1376,Z1376⟩,⟨(R u108 Z2220 108),Z5617,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3047 121),Z6894,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4286,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1583 93),(R Z5201 u86 86),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2405,Z5761,Z2405,Z2405⟩,⟨Z3357,(R Z7131 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,Z7232,(R u65 Z20 65)⟩,⟨(R Z783 u12 12),Z4330,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1637,(R Z5239 u86 86),Z1637,Z1637⟩,⟨Z2438,Z5788,Z2438,Z2438⟩⟩,⟨⟨Z247,Z3649,(R (R Z7650 u28 28) u116 116),Z247⟩,⟨Z969,Z4555,Z969,Z969⟩,⟨Z1805,Z5343,Z1805,Z1805⟩,⟨Z2634,Z6282,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z427 65),Z3860,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z4677,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2035,Z5465,Z2035,Z2035⟩,⟨Z2865,Z6815,Z2865,Z2865⟩⟩,⟨⟨Z621,(R Z4195 u86 86),Z621,Z621⟩,⟨(R u84 Z1429 84),Z4995,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5645,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z3209 126),Z6958,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3472,(R Z7322 u28 28),(R u1 Z36 1)⟩,⟨Z808,Z4367,Z808,Z808⟩,⟨(R u1 Z1674 1),(R Z5268 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5813,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z3707,(R Z7741 u28 28),(R u7 Z314 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4584,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1834,Z5375,Z1834,Z1834⟩,⟨Z2668,Z6602,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z470 76),Z3915,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4706,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u121 Z2117 121),Z5488,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2949 121),(R Z6851 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4230 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1481 93),Z5024,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5678,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3259 u125 125),(R Z7000 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R Z7469 u104 104),(R u65 Z69 65)⟩,⟨Z859,Z4448,Z859,Z859⟩,⟨Z1732,(R Z5286 u86 86),Z1732,Z1732⟩,⟨Z2530,Z5839,Z2530,Z2530⟩⟩,⟨⟨(R u71 Z331 71),Z3757,(R Z7785 u116 116),(R u71 Z331 71)⟩,⟨(R u54 Z1095 54),Z4616,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u102 Z1900 102),Z5396,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,Z6733,Z2764,Z2764⟩⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,⟨Z1355,(R Z4930 u86 86),Z1355,Z1355⟩,⟨Z2189,Z5592,Z2189,Z2189⟩,⟨(R u57 Z3019 57),(R Z6881 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z705,Z4262,Z705,Z705⟩,⟨Z1553,Z5047,Z1553,Z1553⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5698,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3612,(R Z7588 u28 28),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z915 u86 86),Z4487,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1758,(R Z5306 u86 86),Z1758,Z1758⟩,⟨Z2576,Z5871,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z363 71),Z3803,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z4646,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z5433,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2847 u56 56),Z6764,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R u76 Z573 76),Z4103,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1385,Z4957,Z1385,Z1385⟩,⟨(R u108 Z2224 108),Z5623,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z3057 121),(R Z6899 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4292,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1589,(R Z5206 u86 86),Z1589,Z1589⟩,⟨Z2409,Z5766,Z2409,Z2409⟩,⟨Z3375,(R Z7136 u28 28),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R Z7156 u116 116),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4299,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1595 93),(R Z5213 u86 86),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2418,Z5772,Z2418,Z2418⟩⟩,⟨⟨(R u84 Z186 84),Z3618,(R Z7594 u28 28),(R u84 Z186 84)⟩,⟨(R Z938 u20 20),Z4494,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5315,Z1770,Z1770⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6010 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z387,Z3824,Z387,Z387⟩,⟨(R u71 Z1174 71),Z4654,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z5441,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2853 120),(R Z6777 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4108,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1391,Z4964,Z1391,Z1391⟩,⟨Z2234,Z5628,Z2234,Z2234⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6920,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,Z7258,(R u65 Z25 65)⟩,⟨(R u76 Z791 76),Z4339,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1654,(R Z5245 u86 86),Z1654,Z1654⟩,⟨Z2446,Z5795,Z2446,Z2446⟩⟩,⟨⟨(R u102 Z286 102),Z3663,(R (R Z7692 u28 28) u104 104),(R u102 Z286 102)⟩,⟨(R u84 Z1002 84),Z4565,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1816,Z5350,Z1816,Z1816⟩,⟨Z2655,(R Z6394 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,⟨(R u57 Z1239 57),Z4687,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),Z5471,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6827 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4206 u86 86),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1435 84),Z5001,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5665,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6973,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7380,(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z4432,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R Z5273 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2487 108),Z5821,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3715,(R Z7751 u28 28),(R u71 Z319 71)⟩,⟨(R u93 Z1060 93),Z4590,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u108 Z1853 108),Z5382,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z6682 u104 104) u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z478 76),Z3947,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4719,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5495,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),(R Z6861 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z680,(R Z4237 u86 86),Z680,Z680⟩,⟨(R (R u93 Z1495 93) u125 125),Z5032,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2332,Z5683,Z2332,Z2332⟩,⟨(R u126 Z3293 126),(R Z7028 u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R (R Z7481 u104 104) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4462,Z882,Z882⟩,⟨(R u102 Z1743 102),(R Z5292 u86 86),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2544 121),Z5848,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3763,(R (R Z7810 u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z4626,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z5402,Z1914,Z1914⟩,⟨(R Z2771 u125 125),Z6742,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,⟨(R Z1365 u28 28),(R Z4936 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2209,Z5609,Z2209,Z2209⟩,⟨(R u57 Z3030 57),Z6887,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4274,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1563,Z5056,Z1563,Z1563⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5753,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3337,(R Z7085 u28 28),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R Z7178 u28 28),(R u1 Z13 1)⟩,⟨Z773,Z4308,Z773,Z773⟩,⟨Z1606,(R Z5217 u86 86),Z1606,Z1606⟩,⟨Z2428,Z5777,Z2428,Z2428⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3632,(R Z7607 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4500,Z943,Z943⟩,⟨Z1787,Z5321,Z1787,Z1787⟩,⟨Z2619,Z6070,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z398 1),Z3835,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,Z4666,Z1196,Z1196⟩,⟨(R u7 Z1997 7),Z5447,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2857 120),(R Z6788 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4118,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 Z1422 84),Z4983,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2271 108),Z5634,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3107 108),Z6934,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R Z7276 u116 116),(R u65 Z29 65)⟩,⟨Z798,Z4350,Z798,Z798⟩,⟨Z1658,(R Z5250 u86 86),Z1658,Z1658⟩,⟨Z2451,Z5802,Z2451,Z2451⟩⟩,⟨⟨(R u7 Z302 7),Z3670,(R (R Z7725 u104 104) u116 116),(R u7 Z302 7)⟩,⟨(R u84 Z1010 84),Z4570,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1821,Z5356,Z1821,Z1821⟩,⟨Z2659,(R Z6534 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z458,Z3881,Z458,Z458⟩,⟨(R u121 Z1265 121),Z4691,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),Z5476,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2939 57),(R Z6840 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4216 u86 86),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u76 Z1439 76),Z5016,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5670,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3245,(R Z6980 u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,Z7428,(R u1 Z45 1)⟩,⟨(R u65 Z845 65),Z4438,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z5278 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z5827,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3722,(R (R Z7757 u28 28) u116 116),(R u71 Z324 71)⟩,⟨Z1077,Z4598,Z1077,Z1077⟩,⟨(R Z1893 u38 38),Z5386,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u54 Z2722 54),Z6715,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4054 u86 86),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1337,(R Z4921 u86 86),Z1337,Z1337⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5502,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z6867 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z689,(R Z4247 u86 86),Z689,Z689⟩,⟨(R (R u93 Z1499 93) u125 125),Z5038,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2342 u125 125),Z5688,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7040,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3570,Z7506,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),Z4467,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1750 102),(R Z5297 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2551 121),Z5855,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3780,(R Z7830 u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z4631,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1968 102),Z5407,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2825,Z6749,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z525 76),Z4095,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1373,Z4944,Z1373,Z1373⟩,⟨(R Z2214 u44 44),Z5613,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z3034 57),(R Z6891 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4282,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u29 29),(R Z5198 u86 86),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2402,Z5757,Z2402,Z2402⟩,⟨Z3352,Z7115,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R Z7200 u116 116),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),Z4318,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5235 u86 86),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2433,Z5782,Z2433,Z2433⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3644,(R (R Z7625 u104 104) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),Z4510,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1794,Z5326,Z1794,Z1794⟩,⟨Z2626,(R Z6194 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z421 65),Z3854,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4671,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2021 71),Z5452,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,(R Z6808 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u76 Z593 76),(R Z4190 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),Z4989,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5641,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3203 126),Z6950,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3469,Z7300,(R u65 Z33 65)⟩,⟨(R u76 Z802 76),Z4363,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1668 1),(R Z5254 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,Z5807,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z308 7),Z3692,(R (R Z7736 u28 28) u104 104),(R u7 Z308 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4576,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1828,Z5361,Z1828,Z1828⟩,⟨(R Z2663 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),Z3886,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4702,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2100 57),Z5484,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2946 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z654,(R Z4226 u86 86),Z654,Z654⟩,⟨(R u93 Z1476 93),Z5021,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2310,Z5674,Z2310,Z2310⟩,⟨Z3256,(R (R Z6996 u28 28) u104 104),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R Z7448 u28 28) u104 104),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4445,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5283 u86 86),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z5834,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3739,(R (R Z7766 u28 28) u116 116),(R u71 Z328 71)⟩,⟨Z1088,Z4606,Z1088,Z1088⟩,⟨Z1897,Z5391,Z1897,Z1897⟩,⟨Z2757,(R Z6729 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z486,Z4059,Z486,Z486⟩,⟨Z1341,(R Z4927 u86 86),Z1341,Z1341⟩,⟨(R u108 Z2173 108),Z5588,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6872 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z702,(R Z4251 u86 86),Z702,Z702⟩,⟨(R u126 Z1539 126),Z5043,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2347 u125 125),Z5694,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,Z7052,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3579,(R (R Z7559 u104 104) u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z905 84),Z4482,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1755 102),(R Z5302 u86 86),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u54 Z2567 54),Z5862,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z344 7),Z3793,(R (R Z7846 u104 104) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z4642,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5413,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2840,(R Z6759 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z532,Z4099,Z532,Z532⟩,⟨Z1378,Z4951,Z1378,Z1378⟩,⟨(R u108 Z2221 108),Z5619,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3048 121),Z6895,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4288,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,(R Z5202 u86 86),Z1584,Z1584⟩,⟨Z2406,Z5762,Z2406,Z2406⟩,⟨Z3359,(R (R Z7132 u28 28) u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R Z7249 u28 28),(R u65 Z21 65)⟩,⟨(R Z784 u12 12),Z4331,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1640,(R Z5240 u86 86),Z1640,Z1640⟩,⟨Z2439,Z5790,Z2439,Z2439⟩⟩,⟨⟨Z268,Z3651,Z7667,Z268⟩,⟨(R u84 Z997 84),Z4558,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,Z5344,Z1808,Z1808⟩,⟨Z2635,(R Z6310 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z428 65),Z3861,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4678,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2048,Z5466,Z2048,Z2048⟩,⟨Z2869,(R Z6816 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R Z625 u29 29),(R Z4196 u86 86),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1431 84),Z4996,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2279 108),Z5648,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6961 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3475,Z7332,(R u1 Z37 1)⟩,⟨Z811,Z4422,Z811,Z811⟩,⟨(R u1 Z1675 1),(R Z5269 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5816,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3708,(R (R Z7743 u28 28) u104 104),(R u7 Z315 7)⟩,⟨Z1023,Z4585,Z1023,Z1023⟩,⟨Z1837,Z5376,Z1837,Z1837⟩,⟨Z2669,(R Z6610 u104 104),Z2669,Z2669⟩⟩,⟨⟨Z472,Z3923,Z472,Z472⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4707,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 Z2119 121),Z5489,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2951 121),Z6853,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4231 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1484 93),Z5025,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5679,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3260 u125 125),(R Z7004 u104 104),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,Z7471,(R u65 Z70 65)⟩,⟨Z864,Z4450,Z864,Z864⟩,⟨(R Z1734 u38 38),(R Z5287 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3758,Z7795,(R u71 Z332 71)⟩,⟨(R Z1097 u30 30),Z4618,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1902 102),Z5397,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6734,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z512,Z4074,Z512,Z512⟩,⟨Z1358,(R Z4931 u86 86),Z1358,Z1358⟩,⟨Z2200,Z5593,Z2200,Z2200⟩,⟨(R u57 Z3020 57),Z6882,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4263,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,Z5049,Z1558,Z1558⟩,⟨(R u126 Z2384 126),Z5701,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3325,Z7062,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3613,(R Z7589 u28 28),(R (R Z166 u12 12) u20 20)⟩,⟨Z917,Z4489,Z917,Z917⟩,⟨Z1762,(R Z5308 u86 86),Z1762,Z1762⟩,⟨(R u54 Z2579 54),Z5954,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z365 71),Z3805,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z4647,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5435,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),Z6767,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z4104,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1387,Z4958,Z1387,Z1387⟩,⟨Z2226,Z5624,Z2226,Z2226⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4294,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1590 93),(R Z5207 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2411,Z5767,Z2411,Z2411⟩,⟨Z3380,(R Z7147 u104 104),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41526 ok41526)
