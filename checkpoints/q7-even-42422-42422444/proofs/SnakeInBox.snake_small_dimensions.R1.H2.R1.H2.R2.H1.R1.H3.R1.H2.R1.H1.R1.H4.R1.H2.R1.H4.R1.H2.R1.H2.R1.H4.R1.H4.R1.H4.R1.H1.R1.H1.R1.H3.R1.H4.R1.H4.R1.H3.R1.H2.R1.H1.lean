import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s38066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 7674728330355460833316) (lf 57349)) (node (lf 1351717) (lf 102261024309255) (lf 1351717) (lf 1351717)) (node (lf 105015911309487) (lf 963864884700430380) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967038159) (lf 891813890416492552) (lf 14967038159) (lf 14967038159))) (node (node (lf 900799099506311300) (lf 3293511) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 1117019160485757030) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646789) (lf 963870382258569270) (lf 1646789) (lf 1646789)) (node (lf 16712081637) (lf 828759097855049740) (lf 16712081637) (lf 16712081637))) (node (node (lf 14027071633) (lf 3506553) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 125351037239320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698504387) (lf 9150666030031676768320) (lf 14698504387) (lf 14698504387)) (node (lf 1974385) (lf 7453367392674450538516) (lf 1974385) (lf 1974385))) (node (node (lf 15944730714125) (lf 126453166161948) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 1053947873035026460) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761491) (lf 6124985639985762959368) (lf 1761491) (lf 1761491)) (node (lf 16577847487) (lf 936859778536783894) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1597573) (lf 3309867) (lf 7674737338654227218470) (lf 1597573)) (node (lf 15369412773) (lf 981890280943468608) (lf 15369412773) (lf 15369412773)) (node (lf 106115691421873) (lf 8855473077860397006892) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 666609712141336588) (lf 15369789603) (lf 15369789603))) (node (node (lf 11611021453) (lf 3277139) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510458404) (lf 126450682527768) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 98530627489893313900199942) (lf 8855464076158700388406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245323) (lf 1071938082556788756) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 945853788618653843) (lf 1879244811) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8855301943827497320592) (lf 864785690750451740) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 129756332376260) (lf 1117010363385905238) (lf 129756332376260) (lf 129756332376260)) (node (lf 9445818464107209818288) (lf 936833390257324054) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6375858207) (lf 94567328907308) (lf 6375858207) (lf 6375858207)) (node (lf 16711688377) (lf 1080981565829988380) (lf 16711688377) (lf 16711688377)) (node (lf 47834326425623) (lf 101164196741128) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 7305793455477668479024) (lf 4630618117)) (node (lf 15503515811) (lf 117656804655190) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 8486367063997741006900) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 738667307118805004) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 100062001020952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453641) (lf 9150566947541339553850) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974509) (lf 6493992585651732906004) (lf 1974509) (lf 1974509))) (node (node (lf 47832447000599) (lf 128651921014808) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 98962489376796) (lf 12550824083) (lf 12550824083)) (node (lf 14027448523) (lf 8855473103149164445786) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 792724797103849494) (lf 8121147479) (lf 8121147479))) (node (node (lf 53330676293661) (lf 981883683873701940) (lf 53330676293661) (lf 53330676293661)) (node (lf 102816351084699) (lf 1117018059967332380) (lf 102816351084699) (lf 102816351084699)) (node (lf 2040023) (lf 6125039683181291503624) (lf 2040023) (lf 2040023)) (node (lf 3326217) (lf 8191102054232423186464) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73735) (lf 3350935) (lf 999913478834339920) (lf 73735)) (node (lf 1450149) (lf 125353654517856) (lf 1450149) (lf 1450149)) (node (lf 14161600707) (lf 8486529193584326639668) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 828750301761896460) (lf 16577781959) (lf 16577781959))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1026926274868150296) (lf 16040468655) (lf 16040468655)) (node (lf 114912455598217) (lf 8486466149786613104704) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143398363182) (lf 828759098391920660) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 50031738724379) (lf 109955994845195) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 1116992771199516700) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 62128917192721) (lf 9150666049822886068324) (lf 62128917192721) (lf 62128917192721)) (node (lf 25233924214) (lf 104465953177622) (lf 25233924214) (lf 25233924214))) (node (node (lf 2617548835) (lf 981884783385329718) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244511) (lf 8486322023603420708908) (lf 35738356244511) (lf 35738356244511)) (node (lf 999919527894007962) (lf 828753600028393480) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277077) (lf 1071957877122252832) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548869) (lf 3195173) (lf 7305703377987562766374) (lf 548869)) (node (lf 55528894341157) (lf 1026922978682372154) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 981879283209945132) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 1071957875511640072) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 352267) (lf 3490121) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 1117021359777448042) (lf 129205167055019) (lf 129205167055019)) (node (lf 1876165) (lf 981884780768084022) (lf 1876165) (lf 1876165)) (node (lf 1876169) (lf 936849886958714892) (lf 1876169) (lf 1876169))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 136347495694360) (lf 12953460911) (lf 12953460911)) (node (lf 129207314768067) (lf 9150566955237920948296) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792661942320) (lf 7674737328758622568468) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214830093) (lf 131948911755275) (lf 2214830093) (lf 2214830093)) (node (lf 1107986675685277862) (lf 981894675969933340) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14698602707) (lf 7231790284410349322248) (lf 14698602707) (lf 14698602707)) (node (lf 140753999085758) (lf 6125039693076896153626) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 1335435) (lf 3457325) (lf 882806693443436586) (lf 1335435)) (node (lf 125905692565637) (lf 1026926277217255488) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197744825) (lf 819754094670823476) (lf 141300197744825) (lf 141300197744825)) (node (lf 15772442819) (lf 6124985642184786214924) (lf 15772442819) (lf 15772442819))) (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 864785690750451736) (lf 97318390292645) (lf 97318390292645)) (node (lf 113812943986883) (lf 9150666024534118629430) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407411765419) (lf 7305604288900155785236) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004465171) (lf 102263641554968) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187619) (lf 94564442800156) (lf 3557187619) (lf 3557187619)) (node (lf 129756332327052) (lf 8634112172065223917654) (lf 129756332327052) (lf 129756332327052)) (node (lf 811059) (lf 101165807435798) (lf 811059) (lf 811059))) (node (node (lf 12819095707) (lf 1080958476085461003) (lf 12819095707) (lf 12819095707)) (node (lf 1414164371814629418) (lf 1035947767908483100) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12618104422856248672326) (lf 909801896485765128) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326211) (lf 891813891624452122) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 909831590682116158) (lf 9463472261)) (node (lf 127005875298467) (lf 119853210615815) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 963869282746941492) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 101164465176588) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 3408231) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 963872580610506776) (lf 3288719399) (lf 3288719399)) (node (lf 1477224663142137864) (lf 1080966172667281466) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1941677) (lf 6272640663966070390804) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546404981246148614) (lf 94567060045852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347856932) (lf 1080962874132037660) (lf 169328347856932) (lf 169328347856932)) (node (lf 13893198023) (lf 1053967664244621408) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 891803990382395414) (lf 7986667575) (lf 7986667575))) (node (node (lf 53330676293649) (lf 1026919677798285323) (lf 53330676293649) (lf 53330676293649)) (node (lf 846779546229620890) (lf 1117021358502264860) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6107586587) (lf 7305631303900850290696) (lf 6107586587) (lf 6107586587)) (node (lf 3260685) (lf 7453250305681208459296) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122439) (lf 3473729) (lf 7674737355146901635140) (lf 1122439)) (node (lf 12416589961) (lf 131950455947360) (lf 12416589961) (lf 12416589961)) (node (lf 8338874188302428700867) (lf 837769592691966006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 828752500785184780) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 3539313) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 1116998268757737496) (lf 12819226791) (lf 12819226791)) (node (lf 14027399305) (lf 8486484164185122619456) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090831) (lf 7674638249566820237332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85232590957989897410068490) (lf 119855827861532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307680295) (lf 981886979388424220) (lf 34638307680295) (lf 34638307680295)) (node (lf 101553901350691461298454544) (lf 5682227753418909384712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039993) (lf 114361557975062) (lf 2039993) (lf 2039993))) (node (node (lf 2886000675) (lf 1026920777309929483) (lf 2886000675) (lf 2886000675)) (node (lf 96111964126363120197550110) (lf 8043618180232095678508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 191321466421276) (lf 6494019600652427411464) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277079) (lf 8191237162221244547104) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 909828290939273254) (lf 286739)) (node (lf 11611185315) (lf 1053944574500093963) (lf 11611185315) (lf 11611185315)) (node (lf 1581121) (lf 9150566939844758159404) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7674728314962298044424) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 3293515) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 100059182235672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1630279) (lf 9150566945342316298294) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122824) (lf 720657306387398676) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 3422740499) (lf 98965106622475) (lf 3422740499) (lf 3422740499)) (node (lf 16174686381) (lf 1117018059967332376) (lf 16174686381) (lf 16174686381)) (node (lf 14027415693) (lf 1080973869248675912) (lf 14027415693) (lf 14027415693)) (node (lf 16175194321) (lf 8191291198819703324692) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214846487) (lf 819749693805658123) (lf 2214846487) (lf 2214846487)) (node (lf 12416639157) (lf 1053952271081603100) (lf 12416639157) (lf 12416639157)) (node (lf 14698569875) (lf 8191020976244990836744) (lf 14698569875) (lf 14698569875)) (node (lf 2105593) (lf 7305631313796454940698) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597603) (lf 3244337) (lf 7453376411968333201450) (lf 1597603)) (node (lf 56628540137507) (lf 963880280480464968) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557171361) (lf 8043618184630142189620) (lf 106115557171361) (lf 106115557171361)) (node (lf 55531981545509) (lf 7010429357724455305228) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385035) (lf 3318163) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 1026915279751708696) (lf 95119232770189) (lf 95119232770189)) (node (lf 7896134315035445444742) (lf 900822186498523194) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071986469458493610) (lf 6493974571253223391252) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182836929063844724740) (lf 119855827861528) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282405043) (lf 1080958476085461020) (lf 12282405043) (lf 12282405043)) (node (lf 6376005711) (lf 1026940568519573594) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 936836688792256534) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 819754097288069172) (lf 1318945) (lf 1318945)) (node (lf 11584834533905444192282) (lf 125351037239324) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14967038163) (lf 5903651732698609958920) (lf 14967038163) (lf 14967038163)) (node (lf 3514795) (lf 7305793443383040573466) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 936856486981271620) (lf 10000375941)) (node (lf 1368229) (lf 1035947770391609434) (lf 1368229) (lf 1368229)) (node (lf 5570617411) (lf 8412697181293080428596) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219142) (lf 6051225687487578062860) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695879) (lf 3441003) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1035930175722176536) (lf 4228243499) (lf 4228243499)) (node (lf 110514274869385) (lf 8634112156672061128762) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897103) (lf 7305658332095684329492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13745439023113) (lf 100064618266652) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 900819985864507420) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040714439) (lf 1117019159478976608) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 101166478606358) (lf 2023655) (lf 2023655))) (node (node (lf 87046201075363972919787536) (lf 1080962874132037643) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12685107373) (lf 8412526040109193527340) (lf 12685107373) (lf 12685107373)) (node (lf 12765570287405265141786) (lf 8781370829800298774536) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211535) (lf 7453277327278972731424) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852209157) (lf 3178821) (lf 40133852209157) (lf 40133852209157)) (node (lf 828759099600830600) (lf 136348770959456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1459205866317692932) (lf 9150422830154240180278) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805189808295) (lf 828753600296828940) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731940489) (lf 3506547) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 1026938369496236056) (lf 35737416622125) (lf 35737416622125)) (node (lf 58829174300739) (lf 1035933474257371200) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175194319) (lf 891813891221798932) (lf 16175194319) (lf 16175194319))) (node (node (lf 837756402512576650) (lf 6442680331) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 65424633159703) (lf 1053944574500093980) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 6493884492663606050824) (lf 14027399313) (lf 14027399313)) (node (lf 17181802684) (lf 891817184522125334) (lf 17181802684) (lf 17181802684))) (node (node (lf 12013838499) (lf 1080963975187660854) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405495) (lf 864785692898099244) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690001951) (lf 8781415865796572561416) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424537) (lf 8781541979780278698016) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 7305766428382346068006) (lf 1106053)) (node (lf 12148121765) (lf 1116994971229945914) (lf 12148121765) (lf 12148121765)) (node (lf 1441187619047604256) (lf 1080958476085887020) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181459523) (lf 7674737322161552801800) (lf 7181459523) (lf 7181459523))) (node (node (lf 9887580933094851559428) (lf 3244369) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 117653515763736) (lf 26941055131685) (lf 26941055131685)) (node (lf 56630151028807) (lf 1080963973644025910) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545429098538) (lf 891794094777614356) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 9060483083) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 1117024657037197336) (lf 12953460881) (lf 12953460881)) (node (lf 15906513093) (lf 1026938369496318038) (lf 15906513093) (lf 15906513093)) (node (lf 132507057660081) (lf 101165404733462) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228112411) (lf 963864884028997643) (lf 4228112411) (lf 4228112411)) (node (lf 16711622839) (lf 117654187327516) (lf 16711622839) (lf 16711622839)) (node (lf 1613973) (lf 738665108095549448) (lf 1613973) (lf 1613973)) (node (lf 17248952513) (lf 828753601236353050) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 891813893100847152) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 1026930675263766600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197630113) (lf 7379562419573154644020) (lf 141300197630113) (lf 141300197630113)) (node (lf 1603336999258325028) (lf 7674512144379207122956) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 864790088797028376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466157489704943750) (lf 981886979791339578) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726117) (lf 7674566191972782178324) (lf 15906726117) (lf 15906726117))) (node (node (lf 30238247673875) (lf 6442647563) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 864790088797028380) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 1117012562409160794) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 792723697592205334) (lf 1728691) (lf 1728691))) (node (node (lf 53328528793625) (lf 864790093561856052) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399583387) (lf 136347495694364) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577650887) (lf 7305604282303086018568) (lf 16577650887) (lf 16577650887)) (node (lf 3211529) (lf 7305649331493499338784) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3244351) (lf 936857586492899398) (lf 13221666949)) (node (lf 1515687) (lf 1117012563684425818) (lf 1515687) (lf 1515687)) (node (lf 13624713411) (lf 1035926877187604532) (lf 13624713411) (lf 13624713411)) (node (lf 15504007335) (lf 7305604284502109274124) (lf 15504007335) (lf 15504007335))) (node (node (lf 7600842271574581133446) (lf 3244399) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 900825483422728216) (lf 7449600047) (lf 7449600047)) (node (lf 1646791) (lf 8043681241621995257920) (lf 1646791) (lf 1646791)) (node (lf 13503521126143666995278) (lf 6494019607249497178132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1261021641035644936) (lf 105562176487452) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973625493) (lf 1026920777309929500) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843434569) (lf 8634112179761805312100) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 101166881308694) (lf 16577781943) (lf 16577781943))) (node (node (lf 105563922088080) (lf 837769590141796363) (lf 105563922088080) (lf 105563922088080)) (node (lf 864795044787683500) (lf 7379517379178834346028) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 122060489244874) (lf 7231862342004387381256) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 891813892027105312) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205138888510980100) (lf 3162439) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 1080989262411497483) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495683) (lf 8486367065097252634678) (lf 13490495683) (lf 13490495683)) (node (lf 16712081639) (lf 7010528436916257636364) (lf 16712081639) (lf 16712081639))) (node (node (lf 10805715081) (lf 3408249) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 119853210615832) (lf 62125695672337) (lf 62125695672337)) (node (lf 99740291233317385788735498) (lf 8486529200181396406336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 1071957876316946452) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043618172539877081226) (lf 125351036682251) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091763) (lf 981890277923356700) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107619411) (lf 666607513118081032) (lf 6107619411) (lf 6107619411)) (node (lf 17248936159) (lf 999906875724562454) (lf 17248936159) (lf 17248936159))) (node (node (lf 15235080355) (lf 900822189115768890) (lf 15235080355) (lf 15235080355)) (node (lf 106115691372719) (lf 8855301941074556616748) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099727) (lf 7674638242969750470664) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244315) (lf 7453250307880231714852) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3211553) (lf 7674737337554715590692) (lf 90117)) (node (lf 29140078338083) (lf 102263641866298) (lf 29140078338083) (lf 29140078338083)) (node (lf 105015911309471) (lf 8486466138791496826924) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967038111) (lf 909828288926007304) (lf 14967038111) (lf 14967038111))) (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 102815948431523) (lf 1080992562489983082) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490495621) (lf 8412679167994082541622) (lf 13490495621) (lf 13490495621)) (node (lf 16175112393) (lf 7305703363693911605260) (lf 16175112393) (lf 16175112393))) (node (node (lf 14027202705) (lf 3539321) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678096) (lf 126450683084824) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15772246211) (lf 963880277863219272) (lf 15772246211) (lf 15772246211)) (node (lf 62129856716849) (lf 7674728321559367811092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1946378261) (lf 128651921014812) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552530086) (lf 1080969471201902620) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1794259) (lf 6493920521460625080328) (lf 1794259) (lf 1794259)) (node (lf 16577716415) (lf 999913472794427414) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1204359) (lf 3375405) (lf 8781541983078813581350) (lf 1204359)) (node (lf 15369281669) (lf 981890281211904064) (lf 15369281669) (lf 15369281669)) (node (lf 106115691421857) (lf 9150638997438796218412) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772475619) (lf 5682263784414951669772) (lf 15772475619) (lf 15772475619))) (node (node (lf 11610988677) (lf 3342675) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 128649974218776) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 98531217785703672605851654) (lf 9150611981338590085174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245291) (lf 6125012668180596998164) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1220629) (lf 94567328481304) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 900814488306286620) (lf 1466419) (lf 1466419)) (node (lf 114362766885004) (lf 8486529212276024311894) (lf 114362766885004) (lf 114362766885004)) (node (lf 974947) (lf 738678302235164694) (lf 974947) (lf 974947))) (node (node (lf 10805829787) (lf 1026915279751708683) (lf 10805829787) (lf 10805829787)) (node (lf 1116998273120780468) (lf 1117010363385823260) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65427317907527) (lf 855758700152012808) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 7305703371390492999706) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 7674728336952530599984) (lf 2483200005)) (node (lf 12282355879) (lf 1026938369496236043) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933327044768) (lf 8855301945472603127860) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15369543845) (lf 747674506507763724) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302673) (lf 3506533) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 1026920777309929496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120437257) (lf 1026922976333529146) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 7231862348601457147924) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447049751) (lf 131950455947288) (lf 47832447049751) (lf 47832447049751)) (node (lf 6863008549520194945170) (lf 1026919677798285340) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14027448519) (lf 9150639022727563657306) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 101166210138134) (lf 8121147447) (lf 8121147447))) (node (node (lf 35736342700049) (lf 98965106982964) (lf 35736342700049) (lf 35736342700049)) (node (lf 855787295844221098) (lf 1053968763756265500) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2040009) (lf 6493974564656153624584) (lf 2040009) (lf 2040009)) (node (lf 3178765) (lf 6494019613846566944800) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3375425) (lf 7305793463174249873470) (lf 188423)) (node (lf 12416491657) (lf 126452897726560) (lf 12416491657) (lf 12416491657)) (node (lf 15235342531) (lf 8855473082258443518004) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 7305631306099873546252) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 3441009) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 1035933474257109016) (lf 11745452199) (lf 11745452199)) (node (lf 1646789) (lf 8855401031261475225664) (lf 1646789) (lf 1646789)) (node (lf 13503516619794991923246) (lf 7231916391796985692180) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 50031738740763) (lf 109960491499548) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 864793387331960860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12396644407632502259728) (lf 9150666053121420951658) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 25233924214) (lf 107764488110102) (lf 25233924214) (lf 25233924214))) (node (node (lf 2885984291) (lf 981884783653765174) (lf 2885984291) (lf 2885984291)) (node (lf 35738356211759) (lf 8633895976193365557292) (lf 35738356211759) (lf 35738356211759)) (node (lf 794715) (lf 7231871349203642138632) (lf 794715) (lf 794715)) (node (lf 3162391) (lf 7305766425083811184672) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 855785095410728998) (lf 155659)) (node (lf 55528894275589) (lf 1026922976333217803) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819292335) (lf 8412697176895033917484) (lf 12819292335) (lf 12819292335)) (node (lf 6510223393) (lf 7231979435594699227144) (lf 6510223393) (lf 6510223393))) (node (node (lf 614411) (lf 3162443) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 1117024658043895920) (lf 129205167022243) (lf 129205167022243)) (node (lf 1613957) (lf 8412697182392592056374) (lf 1613957) (lf 1613957)) (node (lf 2040049) (lf 999900281742016524) (lf 2040049) (lf 2040049))) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 1035953265466703896) (lf 16174686383) (lf 16174686383)) (node (lf 8634058124478159274122) (lf 1026930672914923592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723467824) (lf 8781541973183208931348) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10477894764999764770828) (lf 136348502523932) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1107989974287311014) (lf 109957605818396) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430134467) (lf 7305577260705321746440) (lf 14430134467) (lf 14430134467)) (node (lf 140753998954686) (lf 6272613645666841002010) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1597579) (lf 3522861) (lf 891813892698193962) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1035933474257108999) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 8412535051706494795828) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442787) (lf 6272559594774731063308) (lf 15772442787) (lf 15772442787))) (node (node (lf 385041) (lf 3178845) (lf 385041) (lf 385041)) (node (lf 103915728511147) (lf 963864884028997656) (lf 103915728511147) (lf 103915728511147)) (node (lf 127007486189767) (lf 864793389479493690) (lf 127007486189767) (lf 127007486189767)) (node (lf 129207851638955) (lf 7453178241490100633620) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004497941) (lf 105562176487448) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 1026915279751708700) (lf 3557187603) (lf 3557187603)) (node (lf 1695823) (lf 8855473100950141190230) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 855771894291628054) (lf 679987) (lf 679987))) (node (node (lf 14966579355) (lf 1080958477897957420) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371814629402) (lf 1053962166686400540) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12618104422856248672278) (lf 936823494652641288) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 909828290133966874) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 936853188446388286) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 119856096346202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033730115) (lf 8486466143189543338036) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 891789696731103244) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695883) (lf 3457383) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 981886979388424216) (lf 4228259887) (lf 4228259887)) (node (lf 114912455614661) (lf 1116994970223116346) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 6494001592850987663380) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 94560953008139) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856916) (lf 1116991671687872540) (lf 169328347856916) (lf 169328347856916)) (node (lf 14966972619) (lf 1080989262411497568) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 936839987327189014) (lf 2040055) (lf 2040055))) (node (node (lf 87045020344130017658339344) (lf 1035926879402246196) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855786745484361882) (lf 1117024657037197340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6107521051) (lf 7453205256490795139080) (lf 6107521051) (lf 6107521051)) (node (lf 3293453) (lf 8781415878990712094752) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3522881) (lf 8191246189211708604484) (lf 1368199)) (node (lf 1515697) (lf 131948912312331) (lf 1515697) (lf 1515697)) (node (lf 1613893) (lf 8412553067204515938358) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7010501415318493364236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 109957605818392) (lf 16040452263) (lf 16040452263)) (node (lf 14027399305) (lf 8634058116775067467840) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090799) (lf 8781442893991406600212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008776339) (lf 119852807454731) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638307680279) (lf 102261024309276) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448521) (lf 5903588682303826657288) (lf 14027448521) (lf 14027448521)) (node (lf 2105581) (lf 122058139484182) (lf 2105581) (lf 2105581))) (node (node (lf 3422871587) (lf 1035927978913873974) (lf 3422871587) (lf 3422871587)) (node (lf 11732417495893935505438) (lf 837764095133827116) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1826911) (lf 828755799051681800) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 8781532972581023940640) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 936849888703545382) (lf 548883)) (node (lf 12148056227) (lf 1053944576715079738) (lf 12148056227) (lf 12148056227)) (node (lf 35738356162593) (lf 1026915279752134700) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 8191237149027105013768) (lf 7181475939) (lf 7181475939))) (node (node (lf 1663115) (lf 3342667) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 102258473926680) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 47833655337027) (lf 1026920777310273590) (lf 47833655337027) (lf 47833655337027)) (node (lf 1925227) (lf 747678904554274836) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 102263641554955) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 1053968763756265496) (lf 106114751766673) (lf 106114751766673)) (node (lf 15906463941) (lf 1117002666804510792) (lf 15906463941) (lf 15906463941)) (node (lf 16175194289) (lf 8781587009179482718228) (lf 16175194289) (lf 16175194289))) (node (node (lf 4228128799) (lf 837764097751072812) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297269) (lf 1080973869248479260) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728709) (lf 8781316786604770230280) (lf 1728709) (lf 1728709)) (node (lf 2105585) (lf 7453205266386399789082) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7158066364012550996100) (lf 3260721) (lf 7674737340853250474026) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 981894678989979720) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557105825) (lf 837768493180338228) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848542276) (lf 7231790286609372577804) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 647179) (lf 3342687) (lf 647179) (lf 647179)) (node (lf 103915460059277) (lf 1053936877918584856) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486430125394151096454) (lf 963872581281824826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062978719843958954) (lf 828750302298767380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12147925139) (lf 119852807421963) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 1116987273641295900) (lf 12550840499) (lf 12550840499)) (node (lf 7449747535) (lf 1035947767908532314) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 999887084514967574) (lf 2023603) (lf 2023603))) (node (node (lf 18144022470681) (lf 819754091852234763) (lf 18144022470681) (lf 18144022470681)) (node (lf 105016045559979) (lf 126450683084828) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430134471) (lf 6272586614173472079880) (lf 14430134471) (lf 14430134471)) (node (lf 3547567) (lf 7453376403172240179226) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 999906881764573252) (lf 11074117765)) (node (lf 12416589991) (lf 1053962166686400523) (lf 12416589991) (lf 12416589991)) (node (lf 6644359235) (lf 8855419039062914973748) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219110) (lf 6125012663782550487052) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433759) (lf 3457387) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1053944574500093976) (lf 7449468971) (lf 7449468971)) (node (lf 14027399367) (lf 8855473085556978401338) (lf 14027399367) (lf 14027399367)) (node (lf 62129856897071) (lf 7453232284685629177876) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143619768329) (lf 100059182235659) (lf 18143619768329) (lf 18143619768329)) (node (lf 103915996995733) (lf 963870381587218460) (lf 103915996995733) (lf 103915996995733)) (node (lf 16040845519) (lf 1080992560946430048) (lf 16040845519) (lf 16040845519)) (node (lf 2023639) (lf 882798990016725014) (lf 2023639) (lf 2023639))) (node (node (lf 105563922088080) (lf 1116991672695062580) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953559221) (lf 8486313016404165951532) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066955) (lf 6272631650169745866760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 8781442900588476366880) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 1035953267949748324) (lf 1400875) (lf 1400875)) (node (lf 11953940559313576148996) (lf 7379562420672666271798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 7305658327697637818380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3539315) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 1035945568885194776) (lf 62126769446959) (lf 62126769446959)) (node (lf 12175256455500754599946) (lf 1053947873035288640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 909828289731313684) (lf 16175194287) (lf 16175194287))) (node (node (lf 981871590588432522) (lf 9328918556) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11437512784544503578662) (lf 1116994970222805020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16174948497) (lf 828739306377019400) (lf 16174948497) (lf 16174948497)) (node (lf 17249001711) (lf 936853181466918934) (lf 17249001711) (lf 17249001711))) (node (node (lf 15235063971) (lf 1080963973643681803) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405487) (lf 8412580083304722071596) (lf 106115691405487) (lf 106115691405487)) (node (lf 105784551419033653416149022) (lf 828759097586614280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490073) (lf 828753601907441700) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 7305793449980110340134) (lf 1138821)) (node (lf 11611185285) (lf 1116994971498381370) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047604256) (lf 1116987273641721900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 7674755336560062316552) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887652990688889487364) (lf 3260753) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 119852807454744) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687899719) (lf 1116992771199860790) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545428901930) (lf 909808493555531796) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161191059) (lf 131950455947275) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 810742494416699420) (lf 16174817457) (lf 16174817457)) (node (lf 14027366541) (lf 1035945568885276758) (lf 14027366541) (lf 14027366541)) (node (lf 17248952529) (lf 855768595756695574) (lf 17248952529) (lf 17248952529))) (node (node (lf 6375596059) (lf 981879282806915083) (lf 6375596059) (lf 6375596059)) (node (lf 12953526453) (lf 1026938369496236060) (lf 12953526453) (lf 12953526453)) (node (lf 14094467220) (lf 747672307484508168) (lf 14094467220) (lf 14094467220)) (node (lf 3162371) (lf 7305658335394219212826) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 909828291610361904) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 1035937874518523976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7121298999747529801888) (lf 8043645206227906461748) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 195719848296484) (lf 8191020978444014092300) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647215) (lf 3375461) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 98962489376792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 8412697184591615311930) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 8191075026037589147668) (lf 1941739) (lf 1941739))) (node (node (lf 47830433718291) (lf 9328918552) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 900818886352863260) (lf 12282388643) (lf 12282388643)) (node (lf 6375989319) (lf 8486529214475047567450) (lf 6375989319) (lf 6375989319)) (node (lf 135255098540210) (lf 882795691481792534) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143888220177) (lf 900818890580885556) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015911276715) (lf 1035953265466703900) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631495) (lf 7453178234893030866952) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 828753601639006240) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3277119) (lf 999907981276201030) (lf 13221798021)) (node (lf 1368201) (lf 125351037239303) (lf 1368201) (lf 1368201)) (node (lf 14161584323) (lf 1053941275965521972) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 7453178237092054122508) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 963875879145439256) (lf 11879702699) (lf 11879702699)) (node (lf 13490512009) (lf 900825485033406528) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143666995246) (lf 828755799856988180) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1261025489527685128) (lf 105557411463179) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 103915996881045) (lf 1035927976698888220) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 8855473108646722584676) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577650871) (lf 882802288551657494) (lf 16577650871) (lf 16577650871))) (node (node (lf 105563922088080) (lf 864791193073483830) (lf 105563922088080) (lf 105563922088080)) (node (lf 1564735) (lf 7896026213243641315372) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 7305649318299359805448) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178773) (lf 909828290536620064) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205143286557491204) (lf 3211591) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 1117018060974129252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 8855301946572114755638) (lf 1614019) (lf 1614019)) (node (lf 1974503) (lf 7305676342096147333132) (lf 1974503) (lf 1974503))) (node (node (lf 11879456905) (lf 3424633) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446929) (lf 1026940568519524376) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198019) (lf 8634103152771341254720) (lf 13893198019) (lf 13893198019)) (node (lf 16040911055) (lf 7305766418486741418004) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143888236565) (lf 125353654517788) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091751) (lf 105559559241756) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151171) (lf 5682263782215928414216) (lf 5839151171) (lf 5839151171)) (node (lf 17248936127) (lf 1071964470836232214) (lf 17248936127) (lf 17248936127))) (node (node (lf 12013887651) (lf 963872583899070522) (lf 12013887651) (lf 12013887651)) (node (lf 12953575607) (lf 9150449846254446313516) (lf 12953575607) (lf 12953575607)) (node (lf 14967070935) (lf 8781442887394336833544) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 828759099465662500) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 828755801064947750) (lf 155653)) (node (lf 55528894275619) (lf 102261024309259) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325111) (lf 8855401020266358947884) (lf 12819325111) (lf 12819325111)) (node (lf 1004422578034032798) (lf 936849886690279432) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 106507) (lf 3424585) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 1080992560946429963) (lf 129204227498147) (lf 129204227498147)) (node (lf 15369576645) (lf 8486466144289054965814) (lf 15369576645) (lf 15369576645)) (node (lf 1974501) (lf 891813890684928012) (lf 1974501) (lf 1974501))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 128649974775832) (lf 11879702701) (lf 11879702701)) (node (lf 15772377291) (lf 8412679177889687191624) (lf 15772377291) (lf 15772377291)) (node (lf 202317723713616) (lf 8781532965983954173972) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 18143888187405) (lf 128649974218763) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 1116998268757737500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 828743704423596040) (lf 1728707) (lf 1728707)) (node (lf 16040845503) (lf 1071971067906097174) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1335431) (lf 3391789) (lf 828759099868315690) (lf 1335431)) (node (lf 99517413499013) (lf 105562176749632) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 9150666019036560490540) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363))) (node (node (lf 774698310208405636) (lf 3359063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351104630041640972) (lf 131948911755288) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 98531217821735768226848774) (lf 8855473083357955145782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 6493947549655459119124) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 15944596496403) (lf 98965106622488) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 963864884028997660) (lf 3691421747) (lf 3691421747)) (node (lf 129756332376204) (lf 8855464093750886432854) (lf 129756332376204) (lf 129756332376204)) (node (lf 974899) (lf 747685501624123414) (lf 974899) (lf 974899))) (node (node (lf 12819112095) (lf 1053936879865249836) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 119853210615836) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 882780298318888968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7453277323980437848090) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 7453376415266868084784) (lf 4630683653)) (node (lf 15503581351) (lf 1080981567373705302) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 7896107282434980642868) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307497435301) (lf 765688905285681164) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433745) (lf 3539301) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 1477224663142154308) (lf 1035930175722487866) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1941733) (lf 7305649324896429572116) (lf 1941733) (lf 1941733))) (node (node (lf 84022336846697872777953286) (lf 136348502523928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 1035926877187244060) (lf 1482805) (lf 1482805)) (node (lf 14966989007) (lf 9150666044325327929434) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 855775192826560534) (lf 7986798679) (lf 7986798679))) (node (node (lf 53328528744465) (lf 98965375418420) (lf 53328528744465) (lf 53328528744465)) (node (lf 855787295844221082) (lf 1117019159478976540) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16644751560) (lf 828750301493461000) (lf 16644751560) (lf 16644751560)) (node (lf 3195149) (lf 828755800662294560) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3408193) (lf 7453376422963449479230) (lf 319495)) (node (lf 1515685) (lf 126450683084811) (lf 1515685) (lf 1515685)) (node (lf 14161633475) (lf 9150639001836842729524) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 7453205258689818394636) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 3457393) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 1053947873035026456) (lf 12819226795) (lf 12819226795)) (node (lf 13490495625) (lf 981890278326222912) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090855) (lf 7305703368091958116372) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85231410240267290920763402) (lf 117656804573212) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846777897163456660) (lf 900822184887795740) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12396716465226540187664) (lf 5460866824533992112136) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3080313) (lf 108863999754262) (lf 3080313) (lf 3080313))) (node (node (lf 3422855203) (lf 100064618610742) (lf 3422855203) (lf 3422855203)) (node (lf 35738356211743) (lf 8855256905078282829868) (lf 35738356211743) (lf 35738356211743)) (node (lf 745501) (lf 7305658325498614562824) (lf 745501) (lf 745501)) (node (lf 3211543) (lf 7305793446681575456800) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 882806693175001126) (lf 286731)) (node (lf 10773348923200854310916) (lf 1035930177937129530) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 8486484153190006341676) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457250336) (lf 7674701293364533772296) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1155211) (lf 3195211) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 94560953008152) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15369543813) (lf 8486484158687564480566) (lf 15369543813) (lf 15369543813)) (node (lf 1974473) (lf 7305766414088694906892) (lf 1974473) (lf 1974473))) (node (node (lf 3422724115) (lf 9059893259) (lf 3422724115) (lf 3422724115)) (node (lf 12953460909) (lf 1053967664244621336) (lf 12953460909) (lf 12953460909)) (node (lf 14027415749) (lf 1035937872303882312) (lf 14027415749) (lf 14027415749)) (node (lf 16175194349) (lf 7674755343157132083220) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302559) (lf 136347495137291) (lf 1302559) (lf 1302559)) (node (lf 1107989974220161190) (lf 1026930672914726940) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14430134419) (lf 7453151213295266594824) (lf 14430134419) (lf 14430134419)) (node (lf 140753462083774) (lf 828750302701420570) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1335443) (lf 3178801) (lf 936849888971980842) (lf 1335443)) (node (lf 1368103) (lf 1116998268757737479) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 8855256909476329340980) (lf 141300197744817) (lf 141300197744817)) (node (lf 8634112179769926238370) (lf 6493920523659648335884) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647185) (lf 3162463) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 981879282806915096) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023044291) (lf 8412580091001303466042) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071986469458690250) (lf 6125039689778361270292) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 29138736029701) (lf 109960223064088) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959873587) (lf 1035922479140667420) (lf 3959873587) (lf 3959873587)) (node (lf 5436465227) (lf 9150621006130030886998) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 882793492458504214) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14966841503) (lf 1116987274648551468) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371814563866) (lf 1080983764853276700) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12618104419007622332438) (lf 999873890375352328) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3449251) (lf 936849887898239002) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 891820490707484740) (lf 11074084997)) (node (lf 11879637157) (lf 1026940568519524363) (lf 11879637157) (lf 11879637157)) (node (lf 5570601027) (lf 8855401024664405458996) (lf 5570601027) (lf 5570601027)) (node (lf 61029808136231) (lf 936825693675896844) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 3359083) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 102261024309272) (lf 7449485359) (lf 7449485359)) (node (lf 13490512069) (lf 8486529196882861523002) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 828753600833699860) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 84023517546408279781031942) (lf 98965106622492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 837769590141796380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040714443) (lf 1117018059967332448) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 999890383049900054) (lf 16712130775) (lf 16712130775))) (node (node (lf 87046200935750735069642768) (lf 1053941277911760948) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953559227) (lf 7379508371979579588652) (lf 12953559227) (lf 12953559227)) (node (lf 52232909840411) (lf 7674566185375712411656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 828759099197227040) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3547567) (lf 8781560015069509140550) (lf 1630343)) (node (lf 1450121) (lf 136348502524000) (lf 1450121) (lf 1450121)) (node (lf 55530236715075) (lf 8486340043499488362550) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941351) (lf 7453223273088327909388) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 981902372551442456) (lf 16040583343) (lf 16040583343)) (node (lf 1646729) (lf 9150566950839874437184) (lf 1646729) (lf 1646729)) (node (lf 16175194343) (lf 855785094202769428) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073901723) (lf 119856096296988) (lf 120409073901723) (lf 120409073901723)) (node (lf 30239992635415) (lf 1026922976333217820) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948559) (lf 6051162634893771505672) (lf 16174948559) (lf 16174948559)) (node (lf 2105533) (lf 130854232637462) (lf 2105533) (lf 2105533))) (node (node (lf 6644097059) (lf 1053942377423388726) (lf 6644097059) (lf 6644097059)) (node (lf 11732417495893667069982) (lf 8486340038001930223660) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034775) (lf 7305676339897124077576) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7674737335355692335136) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 999900283486847014) (lf 548899)) (node (lf 15369281699) (lf 1080966174210916410) (lf 15369281699) (lf 15369281699)) (node (lf 175926223028272) (lf 1035922479141093420) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778806339) (lf 8781532959386884407304) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 105557411463192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 56629748359235) (lf 1035927976699232310) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 765693303332192276) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570256915) (lf 105562176487435) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607917) (lf 1080990361923141656) (lf 132504104607917) (lf 132504104607917)) (node (lf 13624713357) (lf 981902372954128470) (lf 13624713357) (lf 13624713357)) (node (lf 132507191877809) (lf 720660604922314774) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375612447) (lf 837764092583575563) (lf 6375612447) (lf 6375612447)) (node (lf 12953526455) (lf 1117002666804314140) (lf 12953526455) (lf 12953526455)) (node (lf 1728661) (lf 693629111150755848) (lf 1728661) (lf 1728661)) (node (lf 2105537) (lf 7453223280784909303834) (lf 2105537) (lf 2105537)))) (node (node (node (lf 872488965) (lf 3309873) (lf 7674755355251759988778) (lf 872488965)) (node (lf 10846928735012479320070) (lf 109960223260744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115288670369) (lf 8412553066105004310580) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542244) (lf 7305577262904345001996) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385031) (lf 3440993) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 1080958476085461016) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 8855401027962940342330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071985919098699946) (lf 7305631310497920057364) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12147925125) (lf 6442647559) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 819754091852234780) (lf 12148170915) (lf 12148170915)) (node (lf 5302214727) (lf 1053962166686449754) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 747687700647411734) (lf 1859795) (lf 1859795))) (node (node (lf 35736342749213) (lf 837768495797583924) (lf 35736342749213) (lf 35736342749213)) (node (lf 105016045559963) (lf 128649974775836) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967038151) (lf 828747002958528520) (lf 14967038151) (lf 14967038151)) (node (lf 3383707) (lf 7674737332057157451802) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 1071964475802632260) (lf 13221601413)) (node (lf 1450151) (lf 1080983766665396314) (lf 1450151) (lf 1450151)) (node (lf 97322144410151951708749891) (lf 9150566944242804670516) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16040911075) (lf 6272586616372495335436) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695903) (lf 3539307) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1080966172666970136) (lf 4228243495) (lf 4228243495)) (node (lf 14027399367) (lf 9150666026733141884986) (lf 14027399367) (lf 14027399367)) (node (lf 61030076833871) (lf 7674593213570546450452) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 18143619751945) (lf 102263641554972) (lf 18143619751945) (lf 18143619751945)) (node (lf 99517816152213) (lf 981884780365135900) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 1117021358502264928) (lf 1712209) (lf 1712209)) (node (lf 2023607) (lf 909820588183601174) (lf 2023607) (lf 2023607))) (node (node (lf 10805821584) (lf 1116991672963498036) (lf 10805821584) (lf 10805821584)) (node (lf 12953559213) (lf 8855247897879028072492) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 855785095008075808) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 1053967664244621323) (lf 58827831877675) (lf 58827831877675)) (node (lf 1459221259681832964) (lf 8043645207327418089526) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15504023753) (lf 6494019602851450667020) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 1053959967663112216) (lf 35737416605713) (lf 35737416605713)) (node (lf 12175328513094792527882) (lf 1080969471202164800) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943847) (lf 936849887495585812) (lf 16040943847) (lf 16040943847))) (node (node (lf 981886983952621706) (lf 125351036682247) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 11437512784544503578646) (lf 900825483422728220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1080978823360086160) (lf 7305541231908302716936) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17249001695) (lf 891820483057057814) (lf 17249001695) (lf 17249001695))) (node (node (lf 11476983971) (lf 1116992772206690358) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405471) (lf 8486367059599694495788) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393488019486) (lf 7231916385199915925512) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162395) (lf 7305658340891777351716) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 7674728331454972461094) (lf 1204357)) (node (lf 15369347237) (lf 900825487650652224) (lf 15369347237) (lf 15369347237)) (node (lf 175926222913568) (lf 8486529189186280128556) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 8191291192222633558024) (lf 15772459235) (lf 15772459235))) (node (node (lf 9887652997286160605194) (lf 3293521) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 24741897609229) (lf 6442680344) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687883331) (lf 8486529194683838267446) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630361895557480490) (lf 936830091722407956) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013756563) (lf 136348502523915) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 819749693805658140) (lf 16174686353) (lf 16174686353)) (node (lf 15906513037) (lf 1053959967663194198) (lf 15906513037) (lf 15906513037)) (node (lf 16174948529) (lf 891797393312530454) (lf 16174948529) (lf 16174948529))) (node (node (lf 4228112407) (lf 94564442800135) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184565) (lf 1035945568885194780) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761367) (lf 765686706262425608) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 6494019610548032061466) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3473717) (lf 936849889374634032) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1080973870792310856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 864790090944610356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789637) (lf 8781316788803793485836) (lf 15369789637) (lf 15369789637))) (node (node (lf 81605370723245044590002182) (lf 3391845) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 864791188308672536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 8634058113476532584506) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 8781370836397368541204) (lf 15906726061) (lf 15906726061))) (node (node (lf 30238650343447) (lf 125353386082328) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 963869282075574300) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 8855464095949909688410) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 936838887815544854) (lf 2023543) (lf 2023543))) (node (node (lf 35736342732825) (lf 963869285364187188) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911276699) (lf 1053967664244621340) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568553951430) (lf 7674539163777948139528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260681) (lf 7305658338692754096160) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3309887) (lf 1071965575314260038) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 125353386082400) (lf 12416589989) (lf 12416589989)) (node (lf 15235326147) (lf 1080962874132398132) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 8781343810401557757964) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957193) (lf 3309935) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 981890277923356696) (lf 11879702695) (lf 11879702695)) (node (lf 14027399365) (lf 8043744292016778559552) (lf 14027399365) (lf 14027399365)) (node (lf 110620845065368920025317422) (lf 7231889370199221420052) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1261025489527668744) (lf 109955994845191) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846777897163571364) (lf 1053942375476805660) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53331750363153) (lf 8855491123045232099428) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 891809487940616214) (lf 2039929) (lf 2039929))) (node (node (lf 12886220944) (lf 900819990092513334) (lf 12886220944) (lf 12886220944)) (node (lf 35738356244535) (lf 8043600165833586163756) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489179290) (lf 7674584199774221926408) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195157) (lf 936849888300892192) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205143287027277830) (lf 3227975) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 1117018061242564708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15369543875) (lf 8043681236124437119030) (lf 15369543875) (lf 15369543875)) (node (lf 2040039) (lf 7453250294686092181516) (lf 2040039) (lf 2040039))) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (node (lf 11215908654132681342992) (lf 1035947767908483096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698537163) (lf 9150611986836148224064) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 7674701299961603538964) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888236557) (lf 126452897726492) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802102669479) (lf 1026926274868150300) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151123) (lf 5903624711100845686792) (lf 5839151123) (lf 5839151123)) (node (lf 17248805055) (lf 909835981346619414) (lf 17248805055) (lf 17248805055))) (node (node (lf 15235113123) (lf 963872580610506763) (lf 15235113123) (lf 15235113123)) (node (lf 12953575599) (lf 8043681230626878980140) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 855785093397463048) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 7305703376888051138596) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 828759099599880230) (lf 286725)) (node (lf 29140078338053) (lf 102263910301754) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819325103) (lf 9150548925446248644652) (lf 12819325103) (lf 12819325103)) (node (lf 6510338081) (lf 999900281473581064) (lf 6510338081) (lf 6510338081))) (node (node (lf 221195) (lf 3457353) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 1117021359509012586) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495621) (lf 8855401025763917086774) (lf 13490495621) (lf 13490495621)) (node (lf 2040037) (lf 909828289194442764) (lf 2040037) (lf 2040037))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 131948912312344) (lf 132503030849709) (lf 132503030849709)) (node (lf 129207314800843) (lf 981894676372734024) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713584) (lf 7453376399873705295892) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 2214830101) (lf 131950455947292) (lf 2214830101) (lf 2214830101)) (node (lf 1107989974287311026) (lf 963880277192015900) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1728659) (lf 7010429355525432049672) (lf 1728659) (lf 1728659)) (node (lf 140753999085790) (lf 1071978764487606294) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 1204363) (lf 3440941) (lf 7305703380186586021930) (lf 1204363)) (node (lf 125906229502117) (lf 105559559241739) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389089) (lf 7896026217641687826484) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 3490135) (lf 139275) (lf 139275)) (node (lf 1351106279510409228) (lf 136347495137304) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 98531217821735768159698950) (lf 9150620988537844842550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962027) (lf 828747003763834900) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29138736029715) (lf 100064618266648) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959857203) (lf 981879282806915100) (lf 3959857203) (lf 3959857203)) (node (lf 129755929673868) (lf 9150611998930776129622) (lf 129755929673868) (lf 129755929673868)) (node (lf 811091) (lf 792721498568917014) (lf 811091) (lf 811091))) (node (node (lf 14966595743) (lf 1053936877918584843) (lf 14966595743) (lf 14966595743)) (node (lf 34638576050203) (lf 1026940568519524380) (lf 34638576050203) (lf 34638576050203)) (node (lf 65426780905495) (lf 891787497707847688) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 882806692369694746) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3424567) (lf 7674737344151785357360) (lf 4630814725)) (node (lf 15503646887) (lf 1117010364392734806) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 900818887963639860) (lf 1597507) (lf 1597507)) (node (lf 1062975421309026468) (lf 792710503452557324) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1695889) (lf 3359079) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1116992771199516696) (lf 3288719403) (lf 3288719403)) (node (lf 1477220814650114056) (lf 1053944574500405306) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15906676909) (lf 7674584206371291693076) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517438318590189256710) (lf 94560953008135) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 1053941275965161500) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730831) (lf 1035953265466703968) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 882796790993436694) (lf 7986798647) (lf 7986798647))) (node (node (lf 53330676293657) (lf 1026919680147488820) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844155546) (lf 1080992560946429980) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 7231844327605877866504) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7305676353091263610912) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3440961) (lf 7674737351848366751806) (lf 581639)) (node (lf 1351817) (lf 128649974775819) (lf 1351817) (lf 1351817)) (node (lf 15235375299) (lf 9150666023434607001652) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 6272631652368769122316) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 3482023) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 1080969471201902616) (lf 16040452267) (lf 16040452267)) (node (lf 1712329) (lf 8412697187890150195264) (lf 1712329) (lf 1712329)) (node (lf 16175194347) (lf 7453277320681902964756) (lf 16175194347) (lf 16175194347))) (node (node (lf 85232590831888008332066826) (lf 117653515763723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1499191) (lf 963872580610506780) (lf 1499191) (lf 1499191)) (node (lf 12396716473473078771728) (lf 630578716099051528) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2040055) (lf 111063023042582) (lf 2040055) (lf 2040055))) (node (node (lf 6644080675) (lf 100064887046198) (lf 6644080675) (lf 6644080675)) (node (lf 34638576148527) (lf 9150404810258172526636) (lf 34638576148527) (lf 34638576148527)) (node (lf 794653) (lf 7674593206973476683784) (lf 794653) (lf 794653)) (node (lf 3227927) (lf 7674728328156437577760) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 891813892429758502) (lf 548875)) (node (lf 10773348927598900822020) (lf 1053944576446644282) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7084410014100092207262) (lf 8855419034664868462636) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1859683) (lf 7305793433487435923464) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 3244363) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 98959536390168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15369543813) (lf 8855419040162426601526) (lf 15369543813) (lf 15369543813)) (node (lf 2040009) (lf 7674737324360576057356) (lf 2040009) (lf 2040009))) (node (node (lf 1812127763) (lf 9059926027) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1080989262411497496) (lf 11879686289) (lf 11879686289)) (node (lf 15906513099) (lf 1053952271081799752) (lf 15906513099) (lf 15906513099)) (node (lf 17248952559) (lf 8781559987581718446100) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214846491) (lf 810742494416699403) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719541) (lf 1035937872303685660) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569923) (lf 7674512142180183867400) (lf 14698569923) (lf 14698569923)) (node (lf 135255903944894) (lf 7010483408616565243930) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1597587) (lf 3211569) (lf 1071957877793341482) (lf 1597587)) (node (lf 30239724199971) (lf 1116998269764829248) (lf 30239724199971) (lf 30239724199971)) (node (lf 141300197744801) (lf 9150404814656219037748) (lf 141300197744801) (lf 141300197744801)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 3244383) (lf 253963) (lf 253963)) (node (lf 103915460059301) (lf 94564442800152) (lf 103915460059301) (lf 103915460059301)) (node (lf 127008023109831) (lf 8043681238323460374586) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071986469458690218) (lf 6272613642368306118676) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10182728842672787832836) (lf 117656804573208) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691405331) (lf 1053936877918584860) (lf 3691405331) (lf 3691405331)) (node (lf 5436465223) (lf 9150666042126304673878) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 891800691847462934) (lf 2023651) (lf 2023651))) (node (node (lf 999903581619609754) (lf 1116987274916986924) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1414162721943142426) (lf 1117012562409111580) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12618104422856248573974) (lf 1071931485487022088) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3482023) (lf 999900282681540634) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 909834889216999492) (lf 13221568645)) (node (lf 12416508069) (lf 1026940571136852058) (lf 12416508069) (lf 12416508069)) (node (lf 5033746499) (lf 981883681256456244) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 1071933684510277644) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433735) (lf 3391851) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1026922976333217816) (lf 3154468903) (lf 3154468903)) (node (lf 13490512069) (lf 9150611983537613340730) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929871) (lf 7231871355800711905300) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143619768341) (lf 98959536390155) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347742228) (lf 864791188308672540) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966972615) (lf 1080990361923141728) (lf 14966972615) (lf 14966972615)) (node (lf 16712130743) (lf 792726996127137814) (lf 16712130743) (lf 16712130743))) (node (node (lf 87046201075363972919820304) (lf 1080962875676033076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12685107381) (lf 810742497369554988) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 8191075019440519381000) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 7305703374689027883040) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3457347) (lf 1122313) (lf 1122313)) (node (lf 1515657) (lf 136347495694347) (lf 1515657) (lf 1515657)) (node (lf 55530236715013) (lf 8855274924974350483510) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143297191) (lf 8781388846397831544844) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 3473779) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 117654187327512) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 1026926274868412480) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 882806691967041556) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073868947) (lf 9060483100) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638307581975) (lf 1035930175722176540) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948553) (lf 6272523563778688778248) (lf 16174948553) (lf 16174948553)) (node (lf 1941693) (lf 882809985133166614) (lf 1941693) (lf 1941693))) (node (node (lf 11476967587) (lf 1053942375476805643) (lf 11476967587) (lf 11476967587)) (node (lf 11732412989545260630046) (lf 9150422824656682041388) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690001999) (lf 7453250292487068925960) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408153) (lf 8191246169420499304480) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 1071957877524906022) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1080966172666970123) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926223028256) (lf 1053936877919010860) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 7453376393276635529224) (lf 7181492323) (lf 7181492323))) (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 109955994845208) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 1053942375477149750) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098570) (lf 101165002047508) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 109960223064075) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1117021358502264856) (lf 132503030833297) (lf 132503030833297)) (node (lf 15906463885) (lf 8855419057754612645974) (lf 15906463885) (lf 15906463885)) (node (lf 16175177937) (lf 765696601867108374) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080595991) (lf 900814492534374444) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184567) (lf 981902372551442460) (lf 136902151184567) (lf 136902151184567)) (node (lf 14161584277) (lf 720650709317632008) (lf 14161584277) (lf 14161584277)) (node (lf 17249018049) (lf 6272640667264605274138) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 882806693846089776) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 109960491696200) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695649) (lf 9150422829054728552500) (lf 141300197695649) (lf 141300197695649)) (node (lf 1603336999258325028) (lf 7453151215494289850380) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 3490145) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 1116987273641295896) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489772093574) (lf 9150548933142830039098) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177963) (lf 7453205263087864905748) (lf 16175177963) (lf 16175177963))) (node (node (lf 98966046916740) (lf 9060483096) (lf 98966046916740) (lf 98966046916740)) (node (lf 12148170899) (lf 837768490630152220) (lf 12148170899) (lf 12148170899)) (node (lf 6375989323) (lf 1080983764853325914) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 765702099425329174) (lf 1859763) (lf 1859763))) (node (node (lf 35736342749209) (lf 837768490630152203) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399648923) (lf 131948912312348) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577716439) (lf 7231817306008113594376) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 828752502127362080) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3162431) (lf 909835988728627270) (lf 11074183301)) (node (lf 12416508041) (lf 1117012563415990362) (lf 12416508041) (lf 12416508041)) (node (lf 13356277955) (lf 1026919677798645812) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 828747003226963980) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695919) (lf 3162479) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1116994970222805016) (lf 7449468967) (lf 7449468967)) (node (lf 114912455614601) (lf 7896107289032050409536) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030076833839) (lf 8781397857995132813332) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1261025489527685140) (lf 102258473926667) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916265447573) (lf 100062001020956) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750412361) (lf 1117024657037197408) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 1071950177184858134) (lf 16577781975) (lf 16577781975))) (node (node (lf 12886220958) (lf 837769595309211702) (lf 12886220958) (lf 12886220958)) (node (lf 12685058221) (lf 9150395803058917769260) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 882806692772347936) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 1080989263955099748) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490495683) (lf 864791190456238134) (lf 13490495683) (lf 13490495683)) (node (lf 1892581) (lf 828755799320117260) (lf 1892581) (lf 1892581))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446957) (lf 1080981565829988376) (lf 62126769446957) (lf 62126769446957)) (node (lf 12175328519692063694858) (lf 1116998268757999680) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943823) (lf 999900282278887444) (lf 16040943823) (lf 16040943823))) (node (node (lf 981886983751221386) (lf 125353386082332) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11437512780695877238806) (lf 963875879145439260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 17249001663) (lf 936856480001851414) (lf 17249001663) (lf 17249001663))) (node (node (lf 12013854883) (lf 864793392096739386) (lf 12013854883) (lf 12013854883)) (node (lf 12953575611) (lf 8633941012189639344172) (lf 12953575611) (lf 12953575611)) (node (lf 12913148743045081579550) (lf 7305703361494888349704) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195163) (lf 828755800930730020) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 7453376409769309945894) (lf 1335429)) (node (lf 12148056197) (lf 900825483422728203) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421881) (lf 9150611975841031946284) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789635) (lf 8781587002582412951560) (lf 15369789635) (lf 15369789635))) (node (node (lf 9731940485) (lf 3342673) (lf 9731940485) (lf 9731940485)) (node (lf 26941055082509) (lf 125351036682264) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687948871) (lf 8634103147273783115830) (lf 56630687948871) (lf 56630687948871)) (node (lf 13355938164155175485482) (lf 999880487445118996) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161240211) (lf 9059926040) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 837764092583575580) (lf 132504104607889) (lf 132504104607889)) (node (lf 15906414733) (lf 1080981565830070358) (lf 15906414733) (lf 15906414733)) (node (lf 141303419117745) (lf 909811792090447894) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6375596055) (lf 94564442800139) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 1053959967663112220) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470535) (lf 792708304429301768) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 828755800259641370) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 7305766433879904206896) (lf 2483134469)) (node (lf 12282290339) (lf 1117002667811340360) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545760) (lf 8412580087702768582708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789605) (lf 720652908340887564) (lf 15369789605) (lf 15369789605))) (node (node (lf 1187979) (lf 3424613) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 963870381587218456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 40136939708425) (lf 8855419042361449857082) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 6272631656766815633428) (lf 16175177957) (lf 16175177957))) (node (node (lf 47830836387863) (lf 126452897726488) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824099) (lf 981883680853491740) (lf 12550824099) (lf 12550824099)) (node (lf 7449862223) (lf 9150612001129799385178) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 1071946878649925654) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528777241) (lf 963869282075574283) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911211163) (lf 1080989262411497500) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761481) (lf 6051252706886319079432) (lf 1761481) (lf 1761481)) (node (lf 3293449) (lf 7674593220167616217120) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3326271) (lf 936859785516154954) (lf 1105927)) (node (lf 11879620745) (lf 125351037239307) (lf 11879620745) (lf 11879620745)) (node (lf 13624729795) (lf 1116991671688233012) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 6272613637970259607564) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214731789) (lf 3342703) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 105559559241752) (lf 12819243183) (lf 12819243183)) (node (lf 14027399365) (lf 963875879816708160) (lf 14027399365) (lf 14027399365)) (node (lf 13503521126143666798638) (lf 7453250299084138692628) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1269787) (lf 109960223064092) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 1080963973643681820) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 62127843385361) (lf 9150639028225121796196) (lf 62127843385361) (lf 62127843385361)) (node (lf 25233924214) (lf 936845484885409814) (lf 25233924214) (lf 25233924214))) (node (node (lf 1335331) (lf 963870384875814966) (lf 1335331) (lf 1335331)) (node (lf 35738356244527) (lf 819749696624312364) (lf 35738356244527) (lf 35738356244527)) (node (lf 120410617757850) (lf 8781388844198808289288) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227925) (lf 999900283084193824) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13490069641) (lf 3260743) (lf 13490069641) (lf 13490069641)) (node (lf 102816082665643) (lf 1053968765970890854) (lf 102816082665643) (lf 102816082665643)) (node (lf 15369543875) (lf 900819987475267638) (lf 15369543875) (lf 15369543875)) (node (lf 1892553) (lf 7674611223571009454092) (lf 1892553) (lf 1892553))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678124) (lf 1080983764853276696) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15772278987) (lf 8634112159970596012096) (lf 15772278987) (lf 15772278987)) (node (lf 8855513644349823500462) (lf 7305793440084505690132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214830107) (lf 126450682527755) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841255) (lf 1035933474257109020) (lf 105015642841255) (lf 105015642841255)) (node (lf 12470404365078690807826) (lf 6051198663690790535176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577847519) (lf 936857579513495574) (lf 16577847519) (lf 16577847519))) (node (node (lf 8338730055520019054755) (lf 981886979388424203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575583) (lf 900814489917128748) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 882806691161735176) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 936849888569327652) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p38066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c0d591da89c3013c270423780ca08da05ec7d50179452606f9148a3bb040c2a180d8a3b7040c8ecc54501b1475e898809aa3ab0c2406c430b861603623f0c8db0fc1474e26091b68fc71f8c48287db025d47460449162a39f21e43db51a780c2022c3d591a6a39b23a4436886b0839472e3fb887aa35701848d551c980d6135433184b6a38f194447688c8a26f113c89b47d1817a22343e85137817a44dc3e851c5811a024c29251a1889e468289ad13501794436167910ca387040c8e0488d920e22328e0c09105b603623e7c061017a1f3c48287b700f2001c8884317862e03628dfc0ff03a944de483888d09e521f605e9137028d1f4e05e87cf0fa6241447a87b710fa01dc00484a0a36b02f43e787d3120a23d43db887d236a1282285c0930a1546f644a8562a37701ac16e80d8a373130c2b151b18332021c8d851b78e0615928dac00900f146ce1b7911ca363043c1b79162a35f00d404d51ad8f7620728d5c303217244328d3c52d00c2113c8d351a980c2469e26084a28fb31f6405e51a5817a1f3c48287b700f1468e0308153028d468634a84f8a31318248c4519f8f7622628cec7cf01794446888823691db2424476872ca29b453440a519780c2465a8cdc7bb10614666072807d80c201f28cbc03900e946560a980e5059244728c9c061225146462098302a27f18242b4511d80c244fc4588815046a0044003911ca27f01843df87eb227d44d689a823a90b7236c42d511f817a447c0e8518f8fce1fe2890c017017a44843cf4821916220828c6c0d70ae921d647a8874910721844415131a26202f28c5c7d10179423e05e908f0ac5462605e8569211f423c3e75187a2f610728c2d1670395460e3dd87c6a303043c0a24279874e09e28bfc08904f121464848850903f236c40f517d913e21843e6514d91621f2a15ac08d01ea0ad48a6517b91f6219a3d3c7a7113d1e9645887a49153242445448fb91fa23ea3ebc7d7017945e60a7834a909f0c9c1a547b5882a1ed4427424d849a0e128bbd0fd069145d61938348a2e711148b8c0f3225d45be427890b11ee1d828b6c54701b12036078880c91cb030c06488e4a2d703e40e9515f864e457a40cc905103145a60f4864d0479204647a8810a2cf20143ddc8f50f7545960bd81caa29f01948a7516380c602f489b814ca2c320b4181515f869243b41d5515d9216213a8adc10103b5456622c8528a2af021414f809aa2ab0d248a9d0fd0ec1454602590aca29f00dc03a47c5920e1f12884d1090601445639691151175453602980a4a287022403281e9228609ec407881b920e206a89ad1351021452e0329142a293063c0be80bd013244c63e789050f852036046804901491eae44187a7817a1eac3ec479d901a20543ce87a70f6e220489851478fa602f2898d13100f1451647a887ca28707a411b4cd384ea334a8a0c44f0b4a129a89fc075000a051289ec7c5120e20ba89dc0932273150406c5133a26602f23f3c8f50fcd44de3f3913591ea1f4a899c7d52152051241ac7a7106944c600484a2a25f0234472512d920a1f8a895c063007203940a9912980ea441e05e91070f6d449e46d87faa23344644065125832e0512891c90510191fde48387f690f3241443c5121920e1f42400c8010399447e883880082eb023c0ba47e98fd2236c409511d828a01d488dc7e3223324143db5117920e1f7288ac90b11d5443e048910ea2271e9c40a48cf9212233a888c815017a1e9c3eb510f85ca0a42886c1e90469442e17e9109817a20b4883c9050f9d239602880a48f5f1ebc47251058aaa14820bcc08f02f121363c986ed0f111ece3d9884ca1db43b442741f783ee07e439d51038e7e1d7a872d0e5109d440619390ff8ec60d2c87ec8f91073242441c47ad91f61eb44338414a1f70bbc20a50f986620d7a87bc123069543d684f80328f6b1ed443150f3838e105a878c41706ea43be43188439216210a41dc83b082e1eb443350ed921620da875c325069543a60a08374a1cf15cc39047f38e961e223d8c7b10fe5439648588f6914b242c45250e3878a0f1c19f828ea1c3437439d50df91fa20ea386c70d0ee14376016802f0c59436e0fe82e7051d43663a481410b55435e172828ca1ab0bec0e1841ca1a70b8c14750d18d8a122429050cf88e2005c43889050f35433635d90cb8a0a1482864c8fb11fa22d2863c3c5079202440f782e5051d43160f782af0519430e1fb83c4a1830d5408c8136a17f024c2a4845f0a1542f61cd90bb87a60d7285cc80d120a20b285bc3d10791215e4828856a16b1e54859c3d50ee142c606380d503a942be03684b30eae12c2856c06901f20202855c87f2153236c3f450a78966429632b86610e75428e1e7833306b9428606580d10065427e0f881f30e75427603685490961426e2a980d8a133151484bc1a70c09425607c909380d2139404048ad920a22b20eec0c1019a07620ebc1dd0186075a848c5450ae9423e4828894a11b069c0ea508b8a8601b42658457096542262a1908889c301a407e84e10101135e2a184d70961422626b8574a10f07d414650858ec218d4841c8f9117b242445e50818d921dc283fc7410ec541f608f8172a0f71d0c3b150798b0a161c01950778ec61c941a4507585ee1c2a839c32d07ba0ea2838c1f505c6092a837c2f70541) (ReplayFast.packedGroup 6 0x1aba95cc28707854ade19383aea56b07bc14752b381160224955497f8bce25fa958c75f255f23ec46852ad861a10f2955c6130d394aa63a9878e9103019444091452226451c953c00d046d4a96045853911714a8e04680f301b14a863b78520a53f115c26684b0a2b34564285529d8946473c03c529b834e04048ec529980c6169447790ab02994a5e89687c2a52b188c35652938596104c3eb844307d14a4601d84bf094639968e780769aef35dc6e580dd1cc935de07280df1aed17e62fc928f8b121762946c6c90a4d4a2e2ea907ca51306741b78144a35346a416781e9006e47dc08487b70f72448c40c9117221a09f41b7915f02614a1e08b9285834605c291cc6b924714a0e0b88175023e1762940c7c5013549fe3db80788f4b1e9411b51fb8c5647ea93ec6650cd61cea93dc5830bbd49e6316873aa4ef118c230873aa233446411b44398a3a075c219c43908661dc293ac543096549ce2a2842d89d215d2210c421085a1dc2938c4d3096149be3788786a4db17b40e6526b81fe076a934c1e1232e446411a526786620d72932c4db0101498e26784b2a4c305f40e5525f8a6222e292ec0f5225d496e01a84c3232a01da92cc43503a5495e35d86b2a4ab10942074801a25a2002929c6b724a31b9c358471f861a203238cc71f0e321dc2927c0dd006a01d2926c7950f11492e38e8574a49306b420752478d8249163c9877087eb0fd406c524385be06b48ed52418d821dc284dc1ad213548fe31186b2a47b112425046e98dd2036291dc4490f3d228601a817d2309115622a88a0a1370bb484d52398c3a1aca91bc6b70d65459e8b381cca46b16d42a784b0a46703c4024923189da0202917d19500e948b619383a8a457150c2585229828e42a43d152278e361c5c3b8442988521dc2912c5b50961488e2d2814ca44322e4400521f805a08aa90ec77d0ee1463e0a3918f02cd486e45586dea40b481420752198d661874315822aa42f115c25c5215874a103a909c297014948462ce86490971483e1d28164a41b427c115520b8f7601e2904c55108ae12ca8d4c0e7058e0a648d452079106128a902c2ed0f0d477e06b840e857b1d4c3c342b9857a1dbc15c51dd8ef61ac215bc2b70149475e35d8770a3a706948dcc42703b546c61d28411081d46be3dd807ca357063c0bd8037230946a60f1803904f646b403a47dd806e1f7403a51a78d7a0afa8d1c7df025d468688d807488b7117422d873aa33b066c45c51958f7246463e28098a2d3136425b514382a644921c5c81104690e0e1c187330715450604291d6a2230194888513580ca44d2853c06d214d44fe07791d2a25714d48d3490b859246aa3cec0670f3924260c8912a84f3022413c490781d246e2482c531227d23f6165919091eb022c8d048f385aa46c2478c06722d123be29b914091d706448ef48e780da477246fc191234523760c8919491b714bc8d448d7810a46ba469c2cf228501e6030807880eb018403a407b80c201ea03bc06100ed05960438164846b019411a409b810a026a13dc08904f5059e043816682d3021c0b444a380ce128a04bc085012d13d604584f48943019c25044a780ce129a252c067094908e60328238847b019411e423b80ca08ea0a6c0630299051e03181468293018c0a4414b80c6052a0a2c063028913ce04584f289ef022c27b4099810a026204ec085013909f6044827c89f3022c27c488591fa2212423c8fd108d1fc647e87f0917f23f445f4825921220923ffc9090ffd1e8647a87a0901723d440547df91ea1f7a45cc90523391e6e482879a9117241446b486d920a222a435c86d10d521064368840905721b441548b7917222da453c8b9114d222645c888888ab239c22a48cd91ce234a465c8e71195221e47388869183239c460486f921621ba463c90b1199218648588c68aff21842bf48b390c2237a458c8611165227e430889e90ef218443b48ab916223723d4c8db0f51201e46d88068f3f241c3cf4873920e21ca404c90710111cb6479872c914723c439648a191de1cb2437c8eb0e5917a645585e88aff228c2bf47a9914215fa22ac86f08a9005e3d480168f471e8c00b47a18f42005a3cfc79f002d1e6e3cd8016a30b03940309184a4070e9c0cc82d107d14436032910ca24b043c0319124a3fb063c8fe51c98a86472286dc09121b5434e04890d2a1af024486b50c180ae4302862c0912189135e03684d6a11303f4844520182024242125c06b04950a560488294851b0244146428f81220a3a148c0910521421e04890868527024414944b380da12ca040c0690101029604680a4a0fb023c83e4173811e05ca0b8c08f02e105de0478176896b01b425a44b780da12da258c06d0961427622f909ca12b013c84a507180d641c28ffc6c50ee146168c28074a3fb021c085817b02c947ee3148032a3f300dc8a7c0e7229e1f763dc89070fba04ba414c8e7105147de073914ea3eb0f5c36482baa3e70b2c075841305f947c61ea9080a3df1b242905181833201941b79180a3db178c0e651eb88260faa8f4c41103a5479e3888574897301b425c51e58fce21628f1c3d1078d47863b6878a90bb1b9c40fc7930f191fee40f87fa888722c442e443b88861db421d489390c2224a40ac56f0a411fd648287f48f4b005c3d28814a3bf04240a781448fab)) (q (ReplayFast.packedGroup 6 0x51862f18a32948b1da4a0c8a4528c21304261806d1eca41340a885991de151862e185c10ed227745188141146a033406081d512be517e0df8f28a8bb09d47a84a458b86170452289dd28be28c2522c5c10ed25064036806928ba156c522945f13e219e44f5849b1c01517e0a0945e948b1a2c522545f8ed201a46d0545d93ca290403481411b41448609e81392241516e26084c3209951663db88790941515e3638770a8ab24dc2ad8942a8a7465c3db8233117151463a7839328354a462249290a89f4bd4984544da3360c02a24d44728923614034944b829e3682a24d44700d23712a23d44702a6055474b54479d6605447945445847a1fa40a65345a68a059aa21d43f0ee151060a98fdea87f034406086c10ae950f606680c103a950ee9138574a86f01a46d694371b9d50e61d081daa86f053c6c84ef79c0e3dac0a88ef6a86b178c49854198ed25062a19c019004a1b14364822aa86320e41a5542f946a24b40e38a1ca85b054c0aa8e9ca8570f3c3b8542987ee509e1e68440a84b01aca11c40528430ce41c654198d1e170406880cd018201b4034867d0d1615d47b490591c0a5074a0c81511dea166482881db097e5054518814113b9507e03680691eca38040a98fd8a83b24fc496849b125d506e0358331071150660348f691c0a054c7ee541781a203048f3541580d60fec1c154138f7a21fc26084a1001201daa08c2c91101503e16491108f3b1e7411b50f1832e066487850efa1de105aa06c7350e7207faa05c295051e0ce4a04c3d10789501e0f0940585ae08daa01c56324162262a00c04901e202029ffc52d27fb13cc23893fb90ea223a850d0a109654fe62a884b2a7ef188c35a526f8f2649ba9fac0d5018e076a9f9c7550f114fc616680e1228d4fbe2ea8178a7db13d436e88ab11214fae2e68168a7d3068416c83eea7cf065c087814ca7cb018c0cf87d6a7c703cc05253e18b164f7e233873aa3d70b3c11e4e0d8f0a47ac70653dd833a05322fcc4fd0bf1463e0cb810f02f6053c8c742f98c9a022c34a81e9222208dc469881705f222cc36e53db838e4b2e9658764a2b34564292530b879a4c2a9ecc8f9117a18ca9ebc3cd0ee14f5637693d38ea21e1a9e8c5810eb61cea9e7c6130c654e7e3aa83fb273d4f362c485d925f216f29e5c1a526714f262828526a5ef184c97b8696a78f0cdc0998362a78b1b3430b8696a47f024c048923ea0ab415470484bf20b94f0e6f0900d097e403a9e0d00520221a5480b53bf917e238a9dec6130c6a4bd697a88c4a777023404886c7044e0b029dcc21905714ede10c8364a233446403c53b587b621363a8884ca7670f6c3c453b1853e39da450c18f11414ebe9d789730bca4ebc5388a4aa4a31adc92853af8bce29c42f1896ca75b3acc753817d1c5d4eae47c8839109d4ea631a93a7918220f24f3c32502560d2a4f1c9e714e2178c4f153a58a724e8e37088ab0fad45869529160a743032405f81d4a4f7184c31a50e98e9243a2538c093011e49ea52cc093011e29c42f1927b14b14e7e3ca878aa73b195439d539787ae4e5a9cdc275075e1a649ccc8cd10a94946049809124a14e5e10c82c0a72b1d0c1ba93938ec61ece3d98902a72315d4292538f8126023c2c485dea65700d49958076a71b1d0c19683dd21e14c161ea9304a7171b9c390538983f607f439d53878e7607f41e4538581120b1c3eb538380ca07843cd526388ae498a9c0c539089e1934253537f8c9a12929bec10f10f94dee97f850aa6f3022c29b88b8a6ef03840758d6aa6eb06a49b9c3bf02e14dc6349828ea6df03fc9b6c1a501b14dae07f9369834e03629b3c551096d4d9616d82a926c707bc1465361809a02029afd0830ec14d763098638a6b74ce406c808f07914abe9578698a6b31c1c9abc7af11fd4d56965907a9ccb399425053538aa21e1a9a8c10101e638e29a7c2c9059a3b5a9a6c5b508c61e1c33284b2a697173427953498cde092a9a3c4570a454d061b38427034a076c062840f06664d029a2d1270f9202629a1c197021e05929a0c5c107454cfe8d187c6a67b460c04b533ba342051a99cc09105ca036299bc6bb0d5d4cd608e83bd0bf605e2999c109021e388a998c11d02f14cbe3cf87b8a65b01d4995c7b90f8a235a43ec06310f946b68d6917ea6530a6c993c1e922fd4c9602d8032a6471894990c7590e754c7e18983d50d92028415f531d88961124822531b8d8a191a98cc2c703c60a6413d513da27a0c0298bc5b5262b153c25b52f98a924be2989ce9f0b6a3a62988c1a9077e0b94207530f877e435a986d0df10cd4c2e1f8833907854c263088634a60f218445d5305861a1112981c21906b94c063cb8770a5ff16242ed52fd822e05c297dc6b70ee14be622f84b2a5ef18cc45f88d0a5eb21041a452f386660f22978c5830b354bbe2c192ed8912166a975c75b0b794ba63ad8386a5cf0f4c3b852e586620d82971c3d306bd4b864638822a5bf14142ef52dd8912191a96dc85321be213a96cc287216d4b5e28285d8a5ab1e6418d8444a5a721cc44b52d188d618ca532c6210c3e00ca4bfc5830bb11a6e4bf8a64862f022c044869a860f0c1c18b52cf8de60362966c763259745ec20b52c991f61d8a963c2f705454b162bc85d0a5871b24960c3d10ee14afe41582a4a57b0ed43b852bb850e) (q (ReplayFast.packedGroup 6 0xb5c74c860d1212178c29c86d514ae3c1c2828a869d4300e4035806d1da20b5c74c8f0900be1d9448088b70c1a054c0c885e7232e1edc3dc92a50f8a3c1c04c8e9b8a2238d274ac06d28e526b646c81e7097612fc38d8f03091226b46bbc2651d8d26b64d2806b1daa00e47888e9d1fbe0b246bb84111d2a3a6c1cd89ac9d371d9448088b70c1a50b40c885e723093a5620880e7052e1b241ea82fd0ee220c421b87bb1d7250b403a4d7780d63b5416480e703c23a740ee8eb9285a06448cb91b30f6e3bf48918785046e193478949a584d63ba238dc0d1018215d438e871b0e02505ca1f806b134a3b3c7828ee30a7a35dc74a8f010a224f5c719808503ba3a6c14f82651d853a560358ecf0c9a0b5c29e80d1018215d4380943f019e009422793ed0d261a5476e92c1051d35de0358ecf1e0a193416b853d0e02033c0128d771e02113c9f686930d2a0a5476e4d7780d63b3c38e8ee301ce3c1416b8701019e009428892271c660214750828d1dba0a6c8a5914d11ad269638e87010a1a146c9138e95134a3a8c71b8f0f010a14f46bb4ea39d2a022c29a8d779d4250f46bb4ea1819a030402f8023052e0f540b881d91d363ac47168eeb1d4a00d416b91489d37017c07382c922120c0441787c511ae38940c88e20934b0334060806b00be008c7658e931da638a4073934f0a6a00d44d2829707aa45040b881d9032e06447c449a580d63b5c76980cf004a0a343588ec905361a544d24e95819a0304035805f07a20f340ec8d771d5a3b2c7498ed31c5203940c8934f011614d401a914122920a6c75183b91d9135de02f8d771d423bac75e8f0f1c7a039c16481530322022c29a8035225135de034805f0a7a3a546bb8eb71d363b9c71b81530322021401a8eda9d2b193416b853d019e017c012808b089e4fb43498695051e3a547158ed91d5e00d406e815303223b6e03a87bb27e123660f384bb01a2033c060806d00d6009446c8ef51de23b342ba84bf0e023bbc28694171de6489c77c8535089e0b5c32693ed0d261a5476d829507a20a3a46cd43d11b2507c25f947f8b3251f67b192a782a63f5a46cc59900d201b425d81e728f2505c82a80d1018215d438e870100d6017ca3d904d201a3d8c7eb853d0c9a0b5c07281910dc223644598811254e1f62a3dc06d00d6017c25f803b201e3d947ec903905ae03940c880750f6e1ee43df92a50f8a20d482b83030a22070404c8e84a8f34164a3bc4bf20a151d6a08800f094d51ce1328ec4a67f061499f4f91a8e63e440c08e62a8e706140bd8e5883cf079c989c4bb15173f7c2e241e78aba130c0f3806d12362a2ca1e85991eea054c7f24a8b83ce157448d8a8b287a2a0a545c15502a64c4a541c06d1e5e054475a4a778d822a0c5458a7728e3184c9ec8764928323e445e8940a85f160497649418bc624c42c0859b091224f4319860f0c2618444a0893f0dca29ee28286ac9237179c48f455d80da079c03480cd0182182c0ea8dc883cf50bc2ad8a7b097a13042ab855d097651547ef891b15161d9448087b128e2079c2e2547180d601a46cd8da502b612240dc869104d609943248d9f28de36620f3cfdf15161d9448087b111f222f40f3860b02b93766348826b04ca19246fa8dd928df0784a0741e78b02167448d805f024604242cd84890d2229dc31d86330c92079a89bc4bb0b8936de045913694f712f426085570aba156c25d80d1019a01a40118a7b1c2651bc302859d28e205cc6db547180d236940358de300be021c0cb88f31c161e1470a82d70c9a4e8aa37c0691c263f7c2fd85c4a8db113c279546b8c9a1b829bec19726f94eae066802302e529ee25e93aa935b26b44e9820914f5519e41c8348a7573f7c2f3898b0eca122447c8977117a19ec4be8db18c2218ca6bdd3ab0ec935a63b880cd018201a4011801927ae4b9c21883d5014a05c4a338d691afa35940be8d7a9ad335a46b581811b6135a60c2817b1ad1519e4c5894d12921d9424488f912ee22f4a24c2090c7550be25e84c10aae157406680c100d601a402f8023003237846d08dff0b323614a24942f28ce1e64a0e86c127ae1dc41ea80a502e235cc6da803d030202640cb9130a8cf130425e80691bfe1664a248da11b0a04242ab855b09763f7c02f8a8b0eca122447c869114ee22f432485c50b3a18cc31d81e783ce114c02180171106129aa17c5570aba156c25d8fdf28ce250ca33806b00d23784a0e942ea8cf033406081db282950be0348da11b0a042406680c10b8a1674a1781db0322371299fd33f013151260348085011635cc28a8e02a85f243443e541d85ae0b2470487131be53f7e06680c100d2506452287691fbe12ec2e081db285e130425e8dff0b325054a2a8679283950be3b4941f28914dfea2d8e009fbf519c3b38769148a0334060806b03b650540918fdf28a20e0c1c483db0672170c4fc8a1d285e26ec41dc83b109d3f7e34780cd148a03040ed8769283201b4035806900be245ca1789dd1fb23eec6e28f291fbe14bc1b780e9027a05047ea87851fc20b5c3d5937ea53b0054003929ca8d3170c5184a838d821aec54154678b8624b2522ca4528cb5124a0c5463807601dc23988730f715126347868b28aa24b26c4c06d1b1213042618efe9b1301b40348d8b097a3622a0ac069289129163b494151489) (ReplayFast.packedGroup 6 0x3f7c53680b314c61cfc3af89010f6201cc48c820709760344060806b00d2008c00c81ed0b3224dc0ac815d0c9e12f43688eaf1bcd1b4625e8499092a3f7c25d80690c9a22d402387ab282e1b4470e47ab83c2064406880c100d2387c2ba871d1bf603ac08846d1897601a4a0b88848c9f06447ef8a6d14c61cfc3af88ff110e126448c806900be243c70984c90c9a03b470a826b1bea0b2405e885b059206443c28e0b06de104c1f641ed822602cc5318073040e12ec03580691bc2193470494171c0a12f46f140b3840e1664089820700e607b425d80d1018201a40598dff097a2a1c70240b38226081c03981ed1fbe29b448c84bb00d224dc059890f1b4a11bc708852f0cf629a42af876512021ec40ae81910cee3762237c0d101822a1a059cfdf0976081c2e2806d0eae16542de8113126e01cc0f68a6d0cf61d9448087b102ba19dc5368a690eca23fc3d780d1018212ec2ba8449097a24640348a5d08de099438580b31bb907b62cc84bf098212ec06880c100da19ec2ba94791eee24dc0a98eac80e71b44103864f022601cc52e8685126e12ec06880c10aea36440608937019a01b42618f7502a607547f24073926e361c0398fdf14da246425d80d1019a0304036806b0f5615d4534876511f222f46c884c30ab2406c7ba863304d6054c30881ed20823f94a0781db033a109c8314d91819a03040368f7f02a63ada6c3d43d283d1eae01180190d821e4c75287708da3081c32781131fbe01b403489370da21eac360943d127a372451281bd12dd1eae036806900d637946d38e0114da246425d80d1018215d453486911c32157c2ac864904ca09ac3b28ddb1bee24040f0940f0f6206440ae46d180da01a453684bb1c02034406086850aea29a470c876511fe1b14465826504d619dc3238df714c6183c381873f0ca1193e2cc8207840e01b40348d8b1d32044c06680c1126e054c0ea8eb488a301b47548eb508a238d2103c207097e044c25d864f01a203040358575282e1c6c77c8ecd0c9a19ec531464f89820334060806b1d3a3bd476a893702a63ae40ed8427072a3bf41b789e48b63446c46f445182fa247a103cfdf022601a46c893130b3a16c42db806900d636046bc8d8500be246449b8a6d0f56363c2978eb11b0e3b2470687d71b2620d4228864f092a1d7c48087b102ba09ac6c182651afe081c51284130da1081e48c805f08220e541cd82fd13ca270c10182072241114648c845114c53b2606680c100d203b40778d7d24b2360a6c3c0691af20334060819d0322361c8dc8d7c88a301a46c28eb100d636046bc805f1c1a11446c9832327393b0e042808b1aca14546c64eb180d201ac6c082c904d6360a0f5c1ed03d621ba70dc64b1bf111468a39145094e004c229845122c60dc46fc4e0d8c9a0b5c8a39145094e004c229845122c60dc41b68df98ebe21bc47b46d18f0a361a089c06903ce1b447ef81130f56363a6efc87f228a42a48a3800b028d1eae25d80d1018215d4034806b1b0235e40368d8b00be17142ce8581287a166c6be850d0a3606446c68d65011614d406f871d282e360c6c9934f0f564e02089c6d103ce12ec06880c100da01a40898e191d86380249ec02300321e649738136916b12ec0348df900d2505c1328dde822722d40f386d1022612ec06880c100d224f42ba8df8927b01a449e8df984ca377245acfdf03ce1b4445a84bb01a2030403580691c0a37846d08575032217142cc859d282e1c746ff8e091be6112429e864d01d650442534de38b3237fa089c6d11fbe079c08988b58c1a22d43f8815d11f636f63b28944921f01ac03485991bc5044e25d80d101821b4408985750e3a489c4878023003204da487c20100d601a41ab827091b31d9426488891201044e03481e71c3a38147ef85991c2211240238113110b02cc1358df8816701a46d5819100d6379c0f080eb01660442089c90d037e243a088c2c900be462c3eb940f0f3e444c327864b0222044c11a886f224223dc3af8944816701ac0348de7059236ac0c880cd00be008c059853d093214d470f82371c36203c409879f10b6043c6de85d702f20e9470646d183ce12ec03588d9110a166475886d1097e3ab40728ec7203a3ddc0f08153232e24343db826b2246410c1648909093208da763c0d101823b0e01180191d5d3af604391489d5b166401180191d7a3ab44a1c0cd0182250a75ec0d1019a03042ba894383aa3f9a368cfdf0b8a167406880cd018201b436889430aea3ade0ea8fec928701b449e943d1fd924f601180191d591b467ef802300321b4475680e500da3dfc0a98945232e1d943db86850cf623dc896893d127e237c308873f0222044c43746d181ca3f7c06880c100da01ac2ba90211efe07840a98945232e24344a187650f6e09ac47f9123208e1ebc1648909046e1b443824eb1910a12ec46c81e71d6212fc13280d1018201b401180191d5e400a758c885097623642cc81e71d62099446c4eb181a20304011801920023abe2ba8eada44e3a961ab81369d4722344074ea185aa46ca74ac5e713152a1e33d857495031e649eb4a578bce25f24d6c839069d221646c81e709763f7c06880c100da26b47848575282e3c2c74a806d1e121c7477280e71d4219ec5408a87116a2214262846b0b36178c2c18a56950f2474035806d1da2)))) (q (q (ReplayFast.packedGroup 6 0x12ec2ba820700e6055407280370032146c28880750f6e1efc41a82b70e3a1c04072803700da01ac02f87111aea363c80f9023059a4a926c7c0e5018200641649213060135d60369045011601b403590091eba41047fe8109263a4e0a103c06900da369c0398207287a37240c88109029e051c3f388050fd620d43f284bb1b26386407681e7039a06146c78d7483cf18240f34d8f81da01a40368da7032204240a781470fd620d4854806b1bca030402f8019014a0a5c6dc8ded1b1e0ab42ad85591bee246416480bc9b7303b4034806d1b4e0644084814f028e1f9c40287e5103601ac6f280cd0046022416781e910fa45fc2ab83a5039a05c40bd8db89b2701a40368dc901a203042ba87011b2600f40228d750a36383a6c9c7c500d201b46d3810900d6379402f8d891aea146c70785111b1e385c6f6844b1b15363e0608019014a0a5c035806d00d237941568df7059203ac1804d89830a36226c6c0c100320ac40524d8b811207a43cf4d8981be02626c1c0cd004635fe1da8170934b00f406f933e840f01cc034806d040e380249fc7350b350be647f875e841f1bd433942078b3a01a40368da70976033406085c51fbe081c70c820f28723722107c14f0c1224da103c59d00da01a42e28fdf0bd6369c091943d1b92053c49b85ed1262160c2ec850d0b3501ce039820f127e0be425d85eb0ed2081c3d5c5c508df16042cd42f981a2030425d893f0aea11bc107807300da01ac034805f1c0237846d08dff0a76067c2d28449282e1c74a0e90551be6193425388831afe35cc28892271c061eac17c82b31bd524fe237820f00da01a449f8e011bfe12f4702493f841e11bc4d2893e9b03371c6e684bd1b9135fe04282c901c21f626bec76b0a51250e0348da5097a36aa49fc0691b12363a237c0730bd612ec036806b08de24fc2618943201e3b4410390209287250c23780730bd612ec6be8d7f00da50f41038eb49aff11bc036943d1fb135f60688943018212ec2ba8701127e00ec237807300da017c0d880e5032a35f4a0f94170e3a01d482e947b0f6e14fc16b8919117135f60ca80e500da017c6be8e9902a6382ca0b8f0b0a7e01d43db937911723c1c0428e9a9afb17ac1034943927e130c23780730bd612ec03690591e121da44a14d7986de23726bbc1531ad3459c03a4a778f6e01d24d2c76900e612ec2f5806d128717142ca8de2927f11bc1078073127e01b48348f75287a02cc3048153126d24fe036820f08de413477f80730bd612ec103471b91fe1d92237c46f098212fc10780730bd612ec49f871b1286054c1038f769287250c103c0d1018215d43b482070b8924fe7b1943d254d11be26084bf00e614ec10784bb01a20304036806b00d2017c237819f0b4a24fca3c900d0aea505c38e9055206e193407394751bb124fe03984bb041e12fc260846f0b4a067c29d85eb127e2434035805f0e36269480e8dd904d6410a4d2c92f040f01b43b485950b7a081c913875b06ae0e8a38dc71b1e0524fe25d820f097e130406880c10aea3c0c10784bf098212ec039846f0b4a17ac4978de7134a01b43ab85950b7911be06880c11eee15d40358f470e223dec326846f127d26963b484bb0d22099498d420f8b32083a405c069032a067c6cb44518f720a7c940420f88a201a41078ddd097611ac039880b0b4a35e438d8e9c90171144039820f0a76377425d846b00d6202c3b4871b1d3a3b540cf89a51c721454786844f04d63ba404582c901ce017c6ec914700e2451408884a7002208c48b149a5897611ac38d89a501ba00d40358ed500be1c5c6bb480b80d214ec6c78d791d86143428d819f1b1a359406880c10aea01a40358d8100be505c38e8d931b064e048a293f088a3122422847a78f4e159a228c20f098237740348eb10ed201cc6bc85a5033e01ac6c0853b0976114440587010abe1a443248265110235fc25381e1001e4442405c0691d6235e40cf805f287a35f40768567112a4de445c8d8d010a14546b244519bba083c03484c10ed211ac03980cd018218242ad8a771afa076c21b8d68841f3774039806d08a21664784820f0c1250f475a420f80da01a46c58e0b0ed23a640cf853101d201ac76884bb00be37ec8a387d91016204444f820f0ace1c04348864904ca08dc0f08ec4841f18bc3218ec5007207841078909046a0d1475a836706de0e8c2138efa9c1b078411a4e0b80d601b476882c904d63b926fdc06d010a022c71a85151e0d37d613a90729bcf01b439a872f0b79114603985eb0b3214342c985d90a3611426f1c7530b7911460368e9900d2362c9d5943d08a2054c75a4ddd9bba12ec039806d0b323bc474b853b033e16946f1943d1d65378e0358ecd1d2e01a46c280d10182017c0a9890d1bb2492c7704ddd80da01a42cc8d851de2130477a4ddb8e721ccc2de4dd981ce0b2445c887d0f6e001403a4d918c9a501a6c3c1e922212a1e104834f127b4e9c31d490f859e452a45ac6f525292216073806d00d63fd47398039053e4cb242dc3d102e11c5e16481e1053e1c5a3d5c0c10032029238bd141013612643e386d1902208da327c74322a643aa103c717127907b63aa942482273f742608fd881673f942608fe680e7081c08980730166130425f81ed126e50f4a3f41ed8976166449b8ec71eee054c4a140b38226) (ReplayFast.packedGroup 6 0x8bc7028db91b8908be098822f08aa1fac45580b700d201ac6f084bb01a203040368575282e1c04a0e90550a7a51aa22ac069026212ec22a80d1018215d40358de11b4201cc08492891bfa0334913842303b111560348131016e01cc6d08109097637140c881470b3a1694545422f80e601a40988da1021201ac6f080b709760344060851b1ae600f42868e030a6a113c2ba84550fca4a241178dfd032e36d46c1922688ab021403580691bc2033c02f8025111a1f143cf8d8b09ea07846f586931bae0a3c14b82a9013603846f9422f826201a402f807300d637846d084bb0a3635cc05b850d1c0614d4227822f1b8a042494481471bfa16742d28e072132160c2ef877d1b06510a117c03d010a04240c88d8901be1f1c3e187e70f4222e41178144826304c407380dd016e130425f8455207a40dc28d8e8088ab12ec06880c1249601b405b84c128f204c406e8e8901ca044c28f843303b904c6039803700ea1edc89687b9016e1304039806b08aa124c24b8f6920260424944904b026201cc05b84c10f8a00dc06680230a2614547448099030207747d6842f06e104c603980b709823da4084806b20261ee488b87b7006e017c82f808b089e4e0c6c58fff205a04c41a28d8d2866149224bc45509261ee43e287b7111601cc01b80b70976034406780c100d6009428d84971e8639242ba94170a1a1c0438e8f6d01363d9c7ac853d0c9a0b3436e8695052e1a4c1478f50892f12ec3dc911701a203042ba871d244e01cc084803700d601a400c8025091204c41a281dd07aa08ac13844938ab201cc48687b7225a1ee405b84c1006e01ac02f8fdd1ed2404c47581910212051c249849709e21e7a2acc073024612ec05b84c1097e034406085190aea24dca0c8dbd128217122abc19f0b4a051a278c22f1171115605b84bf00d6403426090510f7e20d43db888b224612ec06880cf018201b403480250aea505c380871d20aa40dc29e864d059a0c048a586dd052e4dc48144371a7ae05c215bd17b0ec9083614f8096840f067c0a240b7a87a02da0dac12309761da43d5410d85ee107205bc06d016e3f64086826b1f9d0436039806d016e3cbc084806b1f7a048c1038a83019a008c8fb82c90f6e206489692891fc604340da8e631f224dd40b88fc7074a4ca20dac073040e02dc0368fd91e5e04240918a8300d63ef48fb87b7225a4a247f187bf106a1ee440491230592039c01b84bb0182006405282970d920c0417e841100d601b47de8a83036a09947dc41b58e020a5c06780cd03c249a4106823706ce18bc324840f0d220f443c88770821b01b4797810902462a0c03591f91f7902de0398207006e01b40358155056e06d41b88455016e06440c98f651e923d748fb87b70f721da48919117025e00440868235272a251222ac20700e6055401b806d00d611548108f7f208e04248a74455840e01cc0aa80e5006e079c6b44371836a081c0728073006e01b41b881e704d635dc7b24371836a0adc103807300da3dfc084815501ca1f720dac2b7040e01cc0aa80e5019a0304036806b004600640c2817b036a40847bf8e8f1f6a06440528171052e0e941b882b5055a400c819919703c20b3c8d64371804603340b883a500da3dfc0359021208e37948fb91b30f6e419c40c9375264e40ca0dac073030a081c0aa80e500da0304035805f0032130c6ee83711eca3d247258f75014a145414b826b1efa3d746f2808b0a5a47dc3db87bf117220d40da82fc86e3008c0668073040e130c6ee8171030a369c03680c100d600641b8900f1ce6406c052826b0a2a147c804901f011614b422a8d8d077e3fd480c82cb12111156135826505750dc60c880730212008c10384c31bba05ec0c2815501ca00dc036805f0aae3a141358e831bca47dc46e91b30f6e1ee41b8836d1d1a44b49ba88df1cf602248d48d8b117215ec278861908a9155e6d3820700e6155c1358dc68aaf155c6f280cd004605cc261806d0a2a175c83586090a6224646f145579bca030400c80a50d920334011819102e20554072806d0ee2379c6f185570a6614b42ac906d0e1e29a26f3c089011640c41df91b320c93796036802305920b54167903f26ea409a6f1c19102aa039401b805f225137760bd815501ca01b4035805f1f223e6c7d48f1d1f62064428a8fb304d6022c2968fa323ee0b248834d77832235da6d3c2b71b4e081c039815501ca00dc06780cd00da01ac02f80750f6e44b43fa8ddd20423dfc7da88eb02f64d0c8d5918106ce0e94208840f20cd3776103807302aa36e26d3c20700e60554036885b1b4e36e47474dc7856e081c039815500da41646dcc1e7126d369e039818510b6369c0c8820702aa039401b80cd00da01ac0118db903ce40840b883b9076a40cc83382cf236536e60c880e51aed369e039806d1efe392c6bfc1e71afd216e06680c10046006442d80a49aff06144b742b7819a01b401182b70322063c0c98f1d1ee235fc4424d9381a20304a1d42b7856e22126c7cd891aeb460c8fb488581a2030425d943a856f12ec06880c10aea081c039815500da01ac15b871d1aea403c8048265110935d638e870102aa039401b80cf019a01b402f80750f6e1ee43df912d0fea1f1441a8d891c963a0c47588fd05920c0c1b38e8d0822103c1da83a523fa396215bc0d10182)) (q (ReplayFast.packedGroup 6 0x185c39f8df89dfb1d543c74efba1ca48b2777c54d05ce3bba77cc7510ce53bbe14a80310a153bae39f92b127893ba608085749dcf45dc3b24e9b87ee3a6a772c8d11dc723ec3b24edda7c2142a76dc7691b893b5e2ad87049dab437c1a74ed3856e10724d6c9ad11f13b4601983411d9f163439d4ecb8b1a4baa764d0eb1d8f4c3420e47e38ada15343f14e9b8f2a3a6a762c05705853b0e24d86509d730c341614eb7891a08a43234eb183460362757c85120e53ab603989ba9d5306fc5704ea580e6257a74ec1c7151d07d60fa82e305293a6e3c6878b0ea235d274cc74b0f153a3e0d181d89d1b0c3c1614e8384fe05b406c4e7381d2500a731c5b92699393e07494129c9b112c9ff4e4b810a4fc2721c19f253138fe299913e9c3f03a4895490b81ce242a106c6bd0419387601f91569b1701946c54e1983364faa70bc0e30131385616f936e9c27038c92d4e1182aa46aa13cc2d104f12416076890491eb14d447a48f185a623c2477c06711dd1e9629687a49c1f06ac40441e781ea079a6c4c03d1b11382e175934891d7018c47548d781ba235a6fdc3cd2185367e3ca8d9e9b3b0ccc6ce4a8b83562a2a3eec2e50fb937de1eb93ba9bdb1e4c9ea4de783564a2a6f2c6a721b51fce3c887f29bbb0b8c8434da99bba0214044899f14be36a453348d5810a02244c2894b11aa25e26f1c67b0d1a12ca6eec99f0412297a6e5cdc31415371e326879c9b87021c04492b69b83154c17380d89b7f153c2da929e9b7b1ccc1e14db984120a926d5cdab13461ae44d34dab8d8e1af453a48d5a566082495f88d49b530a9497092b29b4f0ce41c24da587ee1e226cfc3fb27e536761e783c28fa71f4c001800f1cc936663a9924c9b2b054c7504d918e16363e9ab87649b1b1ce41c44d83a23601da6bfc333079e0f126bbc29923e535d62a682e70d521bfa3ced29d0f3935ae0f491ea9ad317ec97f4d6787920aa48634495806a1252545c11f27dd2a0e27494009287078416a823491fb160c2ed48d983564bf2442c73b08b6216e31380329017115c91547e38f321c823d2c44b09e51c5e32e93f8899307d4869449581ba4cf403a438b8d7618a428186ac841b0a1c15d41e7855a06d602a80a482cb11c496985628263013c84941118e7e18449ec8760816f1934a02407380d2044405b80cd01820594039813103aa365a098c4bb01a20304a1d84c1019a03040ea8f3080e705940888131016e01cc25d806b03ce00dc2608155036a364c7a58e4d04d636246ba8f5e836b12ec06880c12876055407284c100d6017c0da8f4b0a3e145413587711f023d7c0458535059247dc3db88b9032606547b9877d1f05079e034811102ca01cc4428dab03ce061c4b74165822204c405b807309760344060806b00d2017ca1e816508d612fc02289431b36365c264857504d6505c3808d9f1b5e03ac164853d0c9a083442d85111b2a36a40c793a4841b01a40358d9b04d6367c1648d9701d613243b7805f1ace149c0c291490e2e365440593ab0bae36b20b2c131287a01a408880b700e6033c035805f004a08346cd8d97099236941c58dab0a3614346b38da9007a061429a844f1b121f0c3fa886d09e613d42e3869327563654085818f2292059416783a5052a36721c5c069022201cc0f3838b1ace216c6ca817b12dd0e2e6bf8072841b50f4091803709821e941328f3d1e6250b407291970f6e1ee43e2838b224601ac7a581e1059208dc24a820d1c9a216c790808702164e0a106c18504191e9601b84bb01a203040358575287a1c043d2851b0fc63c9471f826b04ca03747938f23053e0b2489e91568fc712ec28d826b04ca505c3f1815501ca00dc03580750f6e1ee489187c51b12390c6c88e4e8fc7055401b806b1c823cd46c78f388f4b034406085750e0250f4067806b1e5a3d1c072815504d6505c7ad8f7b059247dc32687b70f7e448c41a914b280e23f47a98f3b0fba3dba38bc06900d6366c02f826b1b3e0b248c587c5041a09946cc44c9819e01a40128089010a021c6ce8d671b2a0acc1dc828c871709ac7af41b5928612fc2608f76822301cc0988111036908be091846e822304c4039846b02221da4117814f128a2364098876900e608bc0a78191021212ec01b80e50b8a167499d422f82621da403980b7022250f41c5846b045e132444388ff1b7908be039803700e602dc0988111287a0e2c3b4822f219236f2117c109045e24da1c5c06b00d2017c0a88dc11b9a146c1358d6b1b8600f49bb838a8abb176c285411180e604440a78db8822302dc26084bb00e604c409180690e2e50f46b5876904d617146e18515285e372c045844f0fc602dc260806900d6370416480ef02621da42978073021212ec02181e127061e9408888950e02067c2ae85669283203c11a47a580d201ac6e0805f0d22192413287a51b7d243640782368e2f01cc05b813101c600f4260806b00d250f46e0826b04ca370c6df82c90e2e0a7c8ab870122791c5e260806900d63704071805f28aa0e2e3f181e10592455c38b87c7027a0e2a445c18703991e960f087a49043171c30248098bae05ca3f1c2651b7d1f761d990c48ab30644075887c89e31e4c3c34497a2fe20849c2449386ce4c4222ac9bd0936272a117c60d0aae179c3f14131826201cc091943d282904c6a1e813100d2) (q (ReplayFast.packedGroup 6 0x4c8636583db0fe54c762c58f72947b01cc51e510589de441298dc12306c54c4e2c5873aa5ff15e42f690d8a5eb0bdc38350e387ee438a970c1c708394b4e3a99176a57f186c99052bd85ee1eb2957d2af0ec14ade192874306e54ac6326940ea54f13f4290529d811a024c05f80cb27214a66039892ca51747dc1e152818c420854323525b8a9615347f352598c2e1b3434c4c278e861d04613524b878a0f1c04891f6a427023c04883c6a3fb16047b951f9818e18128fbc33f068200ca871c3c7078a024439990e29f233e448bb51f387ee10fa8f5c55b20e93cee79d8526a367149c07b8574a35b0bdc20a51ab85b60a3a8d4c5791901438e3ca83f721c60f1c8c3c2e70f1146163a08743190146063b58788a2f7035c3024de58786379439d51778f2a0fdc3c551678d7e491287bc5770e5643da8abc5510961454e09190fea1ef43dc2cd514f8d12171276aced5104d453619c84050789452e1399149867210141e1513f85ee156c6c8513d90ca1072895c751110943f63cb93d6a05304ac1a74fe78f223f9a74dc3cd1d361e5481450fb9e960d3a816d08511f21ca4a334c9f8e4a4bd240ec6c50f2a4f5a1dac3b5103a2f8e5f18c5b8bce40b25f1cd350bca2ed2559cbe313ce2aca5a3cc9f13ce2c324cecb470bce316a40ec99d10393c4e36192c0903b160c2ed86c1103a1d4c2c185db1e2617125aec5e716b9436e2f38bc8876b1a2c1da499d8b06176c3a586c110390ed61da899d2189434e3ac90c98c4e1cea862d0c51a7217945dc50c58bc6179c5d7499d933a0ed482550c389920f0a849c48b0a51421e1e483c505ca0a3a825d04b16821794627504b8bc63f8e2f38b3e933b3f8c1da86c12096184c3c98ded2582421c2f18b27133a2ea2843cb29133a2eca825c3b51fc61a14825506d96f2178c5bd506986724f42833c7630b3623e40919430a0972e9c2f18bb09fc71b048258613076a1e4c6f68f89258217942f38c0919123f8c699504b876a412a831c7370785412e2f285e70d0a34c27bac6c115013a0e86f88bf069a3dd431c4bc188d6166a4cec73f041242121dac6850769253667b85e71709251e2f3894c903b1e4c95e878a876b3a0c1da8f77103e251c277858316660824309899d0d2e2074468499d8d82418a4a3ce83076a3ddc40f85e71836082436086130b0613bc40e88d120cd207e5e085e71a99207686f88bf103d0ed674183b5133a23542c185db1e260e94277906920d6184c2c188bd1072233c82592ab0d2e0814104820b05a6251c591917f103a4f3c235846d0b361e84091832b069541a6836910320d141b636084ef11f2233c833861720d337b45dd499d8bce160c2ed8e83076a3c4c1d284ef133a41a26d4c7570e7526766d4899d0412412c835c8f90ec9412e2c1904a933b184c2c1899d17fe1d9447c88bd1072233c31a863325561a5c102820b08d611b4169859b22fe048c40e834b06561e82834c5e70d8241a430b906aa0d313bc834506b9bda351a834c76511f2233c833504b917a20e440fd35d1eea0d3a1dac5830bb61b04789904b16862cec30987931bda207c3b88b450d960ed439f90211679412e2f3904b18ad419e34b90638d96207a825c5830bb63c4c3608613188e1e4c6f6881f0ee2316436583b50e7e40846244f9b89363df60a08f649e271b042408f130ade166c02885289eeb11ac091859a9d07160c2ed816d1f36024c36183d10a0213f47418f7d0bce262c7ba4f7d89fa140436183d102da024c5368f749eef317c2f38b4a9d07160c2ed8f9b09fa140436183d102da160c0498f7d0bce412c74183071eee418c15d861320cd412e00c80731e26257a7bec4fd0a021b0c1e8816d0b06024c82586131efa3a0c1838f770576419e100909f0e7a42127bec0191e263df2825c4fd0a021b0c0b6809314ba3a0c82550659672179c61e4f759d063dd2831c6c307a2024c4bb8f74a0971b0c1e8809314ba3dd2823c583208b016c821c0570b35410619c874f0e7540fe86f8fc68f5b1eb43b0503786720f2a819d35f279d40b62f18baa9bf30c946fc4fb3848e3eca814c3f71b79408624d9020a04f05b420485db0e621e2a810d0210ec5408e43088f6a04323fc4658650876b1d4c6b483b50f15407e308873f21094076192874710dd207e3c9881f0f0e1cc495e85daa0370f6c87d5019863610f2801d3a7069d40063ac83889ffb08247bdcf7b20f50c2e18e830a9feb07040de8aba9fcf1d2c3c34fe384121d1c8424fcf84123f1e19283489f7311949ef4fb5879a0ce41f883c49f671d646d34fb185de0aea7d1c4670c593e6e2c8816f0bb53e463998dfa9f1310143aa878a9f030ce49914dbd9b7a1e2a7bec07314693dee19291769eef0c1c01980a3057d3dd618382bb057e028c10880329ee71d4c39d4f718a8215d27b7c84f06960c946354f5f838206f45804f5b8eae19ca7a9c5e315f53ae61ea8eb8935b26b43b14f4ba1fa1d9279ec55b1fb93cee28585410a513aa67548b7c9e6b07045514f31872a0e0a790c3d526013c7608b81369e27120476281170b353c461ee93549e1f1e4474c4f0d80e628fa785c07314393b1624081370b353a0e0b7828307a2160c74180330142122c294859b02063b12784c57101b13c1e2c580329e0b461c3b14f0388ce142a77ec4051df93c063ca87869dff) (ReplayFast.packedGroup 6 0x7944f294d114da1d040398a350d12297421a8369138515de193886e886b01ac1c8833108371d541c44369a9a229b43b088f9117a1844319846b11ee07b4501832f90720c9c87b886e83cb07940a0893683cb534453687410ebe240c43589010f6223dc45288f9117a07940348937086a26b453182311b36192c24e8e930aee1cac1918369064a0cb419785ab1386280c2f59177079e289420d8da102b2099498d441b80e628d448c805f1e8e039c072841a8aef26b45318d9b093a0794326864b086a08c4a68893714da1d043af89010f6223fc3d788f9117a01cc51a88ed0aee15f44b78f411e9a039c384868d14d13d360398a351232017c7a34f4180e628d448c805f1e823d1e7a2932f007618dc3448a5c9e8b00e49c1927e92df0564091896e9e8303a4076815a9d2726b45318d9b093a0794326864b086a08c4a688a6d0e821d7c47f87af11f222f447b8073146a2464034805f0d1a1a245348a5d261204443838705008e03bc6d18daf00f21edc3cd857d26ed368e421807300d2017c3c0877f1d263d041ba8da3065e4cba7a0c36910dd3a4e034857d0b3e4e0c93f8dac935b01cc33f8a34886b01cc51a84350cfe298a21ac9e529a229b43a0875f11f223dc0f289ad1b36192c7498f410722270c21a88ec9e8301ac1c4832310dd3a4e0f28d9b0c9a01ac2cf8e9307063dac3c28f6c9d27534453687410ebe23e441c8073146a0e444e190f7090a507452e4d9ba9a229b43a0875f11ee229447f88cb00e628d40368f650b5a09ac273868d0e4e3d747bf8a690e0619424d6c75513c910d619381ed1405079603594d114da1d042ce80d1019a171425d8f4303ca10d40918f4d0c0a160c4b7c4e30b3510d6036806b1e9214ec2ce94d114da24dc2e284bb00d2366c3a0891900be079401b81551e4a077421384351e8a3d040d080e7059646920f2c06b126e01b47a480691b3603340608e930b323d1c224803b03ca270c1cd8a2503b625bc0de8f2483cb24dc034806b1b3653445368919019a030402f939313ca0e5451281db1e4a26b487f81c303ca0cac997d32f00f14e4e192939306ed534603985c31469533e2d28e64a99b1e4c9f954cb865a0f741b954c9a6be080413982baa98f1cec2ca8362a5730f4495c52bb8d7a4aea727c52f1c9d53160a794c4a3e71e548f9548b8d6e522a75bc6c91d6d3bbe3548eeea5bb1b1496e420d87a2083270ec0e11c394f2635d93c89d331e4474c5483879e520aa29c06528a544860319120a74b022c9d2513380c644ca878c18f21e14a4e0c992929bbf018c6ef54c583225202a61c4c3007601daa60c8130f7a01d400382369ccb054c72784c12152237c00980051cc94df6043937ca97f16542ec4ec79d8e213a74cc74b0f0e0bb474c54bd80960202a5dc7d911661b8a981c3d7260552e63a886fd0f1152de1eb9080a96b0f5c3b854b38432428aa58c78905ce461c1e3811d02e5106617b8418a95f0c9ca56c12b21fd4b3e37892cea95713f42ec54a9887a529e170936aa94b0ffc1fe80d8a3e70f348f954a38d5e377433954a1811a024c293549f811e024c2ef549da5f249d4290549b870e093c1c65499a0123b3aa4bc3dd0829525622c85dea9271cdc3978386a92308fc0ff548f8fee1ee2336c66d0e75512e0d181788b17162c23453138eb64c4a150c2750541511ea238dc528963612a46c47f0b0a166aa45c6e50d5d4ec604780910791409681293b11fed11660498458a91306b41e254878c2e09d434e548584ea0ea270bc0411c2d520e199835e88b31164019485f8dbe22cc42f54818212051a8d4d1a9191151fe172829498cb31945eb547b8b4a4df2a3cc5010a41044e0898dc4a8eb1d64804873a98cb30dc13a8c649d9f1d6c7675473866a0cdc019500986760cf40194f41a01216947a04dd980ca3762a35d3c706c60cd401954678eb6163419e873aa8ab0d0c39d47d380ce1f4aa21c11902361ceaa1fc327064a31a2a1ec7810e750fd61f983f4a877184c10490850e4a4ef2287c50f0ee124f649e834899af335c639814115b1265e0398996892b0a7c24a47a78e061e9aa1cc23f071150ce22b84b4a863184c34b542d92021d92a12d3ed06b9507623581109d871b34761517da2fa159a633cc250412319a8c3c407230e0f0aa0cc26b087d327e64f8634a82f1d5c39d885b8c4a216a40ac6c109022052a09c58527e150469ef8634a1bf0e5480cc799203122fe17b90750c16107231cc8bf21be0d3c1a481230e5218e42cd5405838e500e0a08f28a7ff41e49f8c47b0b354fbe3a985c4a7db084c10f8032a7d71b0429453e1a2fa158a9efc8c10e354f6614c935ea107420c3b24497858e125a9eac6c10a4d37e63a18df8a78b09cc3658698a7771d7c841d08324f54eae45288f6a1870ce48618da6a643231445e886b11c210549908706a723170c62353878f223a649a18604a07f082481f532d84124cb2444c88911854dde19788eca6e31844476536f8246055a31cc46b0c7139360238e4ca6bf184c34c4ed59daa0a929aed387210d4d3e10493bca39b4734385534da65210529a4c61718394c36879930d06951fbe41c87eea6871e443f985531d314cfe2fe84fd0bb94cf62a586049e1315347dc850a8ad715ac784533b880e1fcc1738d9ca65b0c94a2753298f5e21a2993c5530c09))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac4b240a7909e27ec0f6864f13bd017e012807328d1009602f80a7004a170c7564025a8ca05043c880251fbe17ac3c583db03ca17b43a48073064a0dd4422884710a2219c2e18a330b06176c0af89cb13f245dc8798a1c814f017c3a485c5014e24944a2832509c6079487f81230b36160ca1a412d8d8642d2053c0a70b5503460738078814f017c0a0898b00be0c94053879502821714012907f272a23e447b83db107222943c585eb21b2120487b40a782820d9c03981e5019a0304035806903b60e8ca0a874d1e5236847a181230b320c940e381b9038a3d8c517803b272a1f8416a83eb2416216202fc0cd01a2017c30285eb1fbe160c4d685c480bf01cc01281e5039217b402f9177273e26c44ee89e113ae170c03989dd0b4e27d202fc1c903ca181c0f2802503921f6c06080cd03b617c40538f0b13b607b44fb812d0b86017a096c06d00d2365c2d28dc880bf3c2c48a81e50bda288406080cd03b6244c2f7807300da017c517907f0e821f842be88f902a2121441c8f2f145245d42cf82050ac1029e0e480c1019a076c3ed806d00d2008c00c80a70b4a37240a881371d69029e0e480c1019a076c0368f2f0b3e168c0348d971e52079401287db0be2244c2f7807300be192c879886710c61fc40f58157025a049c05380790f6e448c11a82390162127499740a783d601a46cb806d1e5e017c05580a701ce08d4793880f04ba1e7c7918453068e21ba325c069018203340ed8d9700da3cbc7948073004a01ac1ed82d51e1e0e8c2e2838d0e720c8c325879d01ce3c144c5464b8c96228c27187b126de166a2f8c5ef00e601b40358069136226e40f681c7136a244c2f88f2f1b2e20dc2d1859f082e10741ed83df01ce3c3c1c6879d13a60c8c70d45f1838e24442f785f100e601b4034805f0b4a37240a888371d6a105c20e859907be039c7f291470076482a489c06d00d63c942d28fbc906f3ab443388fb20fe170c4e947e18e8244023edc1e5124e07b449481c90bda24c4039892d124a51944a285a78e8212042bed10102464bc20e4c07303ca033406080691fbe169c4a28925124e1d0483f939f03da23e447b81db125624a441c88a5039244048ba85e70afa010c09787db0fc244b43de80771b9e23ac6d645a79fbe01cc0f280cd018201b4035806900be273c48989f5123a4e7c0f68a2f03b6260c50c81c7024616647638f331b9e3f047f78fe9109e039c2d0813b0b4e00ec224883703d64cba489c9cf03ca41fc3a085e712a223e441c81e500e60334060806d00d601a49cf81ed03b6264c0918599220227dc48981c703920d2c1a78dcf1f823fbc7f4832b08923d124e7c1e51fbe0334060806d00d601a402f89d3122226c483f8741273e07b447b8901120626e40ed89b5116e21ac0e389931e0a105c799860d1b9e3f047f785990596039c1f085a1027614bc7f4918b03d600ec91d49c38c464aea4c9d43713263aec0a98e9e932705440aa8f329307079406680c103b628bca1b81c71d76054479949478bce0792012c025138516ae4a381e48393240c4358901116e072430680ef083915f6084857d0b5525a6119865292933daca208e06804b1d540f28025018203340ed891b0eba0e8c0118019026e50523a6c9b9280a26c21b8c5e712bd0db676285c4846321444e5402593861d340f280d1019a1e541b68605004a0dc43998dfb0e7a1d443b188f9119e1cc42ef84ef0a0a42d42f3895512fa260ca438948804b0db43c189c304621d443aa874d019a0344302876f0e7a1ccc39880cf019a008c01286c10d761b2414783c302e2177c277851312d20c94833496993d627c477589ec86db1cf44e181e504621d443aa876311f221443ca8731139e25a42ec85db06e213bc360815f06da1e341ed89cb141a275c50a8eeb141e1af435c89931ffa28224b4c5e30bce25a24e7c0cd00463e440b987950e6217649eb86c11d35273619294ac93970c9c1d549c78bce25924e0c12b1d2d158641c832722ea213c4768039024e192c2299207002d11562f3895086db034406786a10dfd08c60f289c30e9a1cc44de87510f2a272c11885eb0bda27042ec85db06e213bc36089cf1dd614144e642318eaa26c44e181e50e9a26f4036806b04620db45018f4886db07943a689c304621d544d889bd0e7a1d8c47b884306da1cac2d0837686db1d344de873d13861d544d8876311ee229486c892484631d544d88751139626f4488873d00d208c45128455093a193432589bb0ebe23e447b88bd146a0db46d68f870d121a3427384e3138e273c7c18f790c6a158401d8da2946b22943a889cb0c961d544d8873d146a0db62d0836d10dd28d63bf89bb0ea2272c326849d12221cf40348daf0b563db434684e70afa09944e78f851e7e15847a24a258eaa26c439e8a030b5e229ca164a03828224924e1c74b1385262e4a281e5019a03040118019131604dc0ea81bf02563a424f2c4e709c643324e1c073147e1cc44d6c02300323b121b8c0cd00460dc23a6c9ad0e9a16fc78649ad8eae01cc4d685bf147526b63ad89ad00e61cf42df89dd064a270c8a9846e938716fc23580730912044451c49ad8b7e3ab24b7c799248124de3a9806d1233162448c41e580e628d40f285bf148124662fd85bc8e134d5c3b041e583ca26b4531436980d61cdc397838883cb) (ReplayFast.packedGroup 6 0x386c3b088f910a2240c4358f1b159a0ccc1b188cf1e4609cc34e84ef153a179457c85fb297d3c96748876d0cee2c04309867d16120624785839115821d0c84282011c361e5456f876111f22144481886b1e362b3481988cf08d63c8c139869d09de148427385c49e470aec80d8d9c9e370f74839841504e63ec2785c6771602184c33e8b0915763c2c566871b118218cc235876511f223dc41c884f02460cbc2cd87410b022bba785c1890cfa3a443ca83a30672091c3a8840507193a4633b8b010cfa2c240c48f0b072a0e6c7488aba9e1719dc580867d1612062470d8f0b07222aeca1d8aaf15764b045668a9d1b461d04577906b0c2622f441c85e50c66213c57c846b024616242cd4da38c26368c3b04f0b95be2c2456083a30e861d843b888f907ae0f3c4288aaf1bea2b3276bc1ad0c093b1626d84b09d6b0bbc3254e9785ee4c820c4c1890cfa2c2249dc37f0e75174e2da909c870b11942e9850a8313386c3a8893b03ca062458286230dea1abc94a838515763a5c56083310e761194762876d1d693b1693390f900ae07bc75dd44300653ad6311875106621cec70d86f5252a1e243c3840d193e174c9e886049d2f0e1455d8e1b03122c1437a86230d5e19ec5838ec50e8609cc3b088f9104a21448398acd050e428c557820120dd0e160c48b050dea188c70d86af04e619dc5808751070a2b046e483251caa23e45578851050e2b341d4907307b6493456f438583122c1437a86231c361abc1398677160239545578287159a0e141ed922d1dc6214a1c2c247070506260c48e97157506260c48aaf29660e1274bc3850cee2c0474b8e918c262b046e48743064a23e447b903310de20e4431c46b21ed0e1633b8b010c262b341c28abb10c62b046e487431b4723e447b890da066231e235832e90c70e1455d867716021d449ef824707124f3c2358acd0e72166c411c1231af510663ca83d507f64ab21c2c189155e0e14560833126050e160c48aaf07ae2b3433b8b010c26386c324838511824f3c31a8201008e0d7420c90b515bd1066196874307ba1d8447c88f712062144476884310d641cc4da844d299636bc16381e9022a24321c2c74305f10a8e1fb843c83133ad433b8b010c2619ec58387511276079475d8acd04ea3b5c39287430e822b0457788c71176208c431863504122aec12383311b460e1456f8a9d07b60bdc20c81890545231e8ae88c71d213b5e23586771602184c33d8b071c361d7c9dd88f911fe082446787af15761a7427785210aaa41d4762cadf0f2a4b9a75dc2970d2619dc5808751153a179457c8ebb2776080410490a315753aee3a1874115822bbc20285fb23c2430a75ac67728e22c0274bc4051f653a4613a83af0d3a057c2e58d6915f123662ef88d90bb1386e3648aaf0d762c143b7876b0cee2c043a88e971d6a2aec33e8b091c36080493390a306ba2b0456683230e8609d43af88f910a2233c1d48e9126bd3ad63648aaf0d762c1433b8eb516013a5e3648aaf0d762c1433b8b011d2e2aec75ad34f0d921aec3b7876b0ea20c8c1938325159a2b047c4914d2292461c6f38e9fa7120a3a74bce97073e2c2274bc6c9155e1dac33d8b070ea21d9447f89030f5e21ac1cd8adf1d270bdc38384151d231b2c9d94e558412247270dc67716021aec8418b049b9f0a0c85b4dcd8dea367a6e4d07b1581371e07c81d49b5f0cc41998ac1292e2b326d6d4990065368e1e9879507f64e7c6cf843f087a366e2a994a69b171d4c301878a993f154c2a5929494fb06aca444a6d8f121b2c76b4a6981ce03ac0778dcc839f18240e74a6380c2039c16380bc93af275c8cb4a5d8b064b7a520cfe724861fca51ac44b09ea4fec2394a338d7a0a1c1e383c30e6e047470786b2943b015c860813702de0f12501c62329151c2e50e870b14051c4e3898d74945f14cc2d14a29901e1f1470e4a25822e046c2ed4a218722499a372c6e5252928760c28a02943314f46e34a1581ba01e2507c6ff0aa61e2a506c2e7052928262a184b68f6b41cc1ee87b4940739840bd8e568e1706047c647098e121c2a4eaca7d135e08244ea4833900e20ca4fdc02d026d27de087814693e3510c09b49ed821e059a4f5d389051927860d483bf25051ece3a1875f0f660dca4edd38921ad275e8cd82fc93a70b2c88f49cf83263c6a265c4cb101526f62278535094526e601a8076936b0cb41d549b1835605c24d6c089010e39524c9c6411221262e0a78e2e93072ecc55081c716fd254600e80809263152422f84b8925f003c00a9110925724ac0e381c1153124ae56d81bf16ed072635c81c88dc714fc371492980c601941bb490d9b162432493d40104e10fd61e683f51b3a470421e491d923a24963918c9e923b40b43b0491581ce513403c49138a5a1592488c05b045523ae1e7836291471aec98048458e0a4efc31947db87a61f6a41bc38f21f11f6e1c792668e9b03bc298910a8c97184c46088cd299218d22f8c3d5062a1e6422045ef80b611622d5c5fb251d169e0d1808f020244e22d1c0ef236d167e03091a48afb198c931456181fa01a40d691d8890b14d422784a088a70a4414681fd0d5908e621784230ee108c60cf922283d7362494b88ea8393187435740a78462219202fc6e70d5d009601289bd00be291c3b288f91072029c01289bd125e)) (q (ReplayFast.packedGroup 6 0x38b2a6fc2571c5d537671694db84d638baa6cce3d0e0614cc0778649058a16747108063033a08f471482e31c564e14a6bc8ab0dc108f60ce806306de51148a391631022004411e544580160034a2250b98e0603bc16282e905ca38a471593971c4e243c85c93b2a9ab02240f4940ea9a70b1416e82df1c5238c40f4836f27cf08f43f493e6a9a338f429e853f1c6a53262da8e3aa97f1694a5dc7851c7552ce0a98e20a3630b1c14c89d7236245fa8c4c531231152a62998e38a94f0a54a4cc6bd21690c063818300a4ab495471754979c5e093c71353818d260a52131c2631c4d4ab69c092ad27074e0c71b548b802208daa44c06901f60362a43c3a502e151f60c982cb11711c4e6ba87130e220412a38c08905a2451a8e1c2c9059e38b48e18e2aa8d34d44a32c52f0a5a14cc71a8e371c7a1974498542d88be135a992c45b26493c9e164852f00ce03bc06385530a9a38ec71b808b285a38940ca86091172225479384bd026238caa16c08b0a5e019c9df942d228a451ca26c19f1c4151069df8e2d01de00e403c87b710f2168c71e85530a9a38ec71b9415090950ee14c8e2aa86f03e49a88d65277e00e49fd45618a76158471d542d889e14d424284a3285a38f4326943584b638a2a16d42d1c4216742d28e3b212a4bc484b542d8aa638eca0ac5a51c41501600e90aca7f703a403c53f7859638c29efce2d04d238ba9dfc4c1097a359484a8e329e271e4c78953b385320c029d8c37b1c5d1f7684e8e348db70eec06387dd05ca0aa46b383210d261bdc38086db1c79361e0448d86a75b38ac9ced3111c454e5e995939381de0b5c2608a1891a70a6446945618a6a14bc71b8e39012615829c1c50d1c654dde2eb90bea6af0b2403291110fae51bc88481df03d222ac71382971c561b743ee930f21ae1a4c1dd9086a6573594131c2631c5d4466001800d2231168e71682cd01de130450c8e290b464c6e1278e2e8b4738b4260852f01de389c01c80790f82227c2d1530184b238ba979c7851c794abe1378e2ea55b1934224853d094d4a3e32d939c899f133c38b50b78d860c447c6470b8e164eb279cc5b90b661cea723c3d1216d3906720829d0532391a720ce4105363ce293fc3d90ee149b62c492d6a49b51f46ff524b88c2166a91dc7931b15488e06e932aa417293c1605127832e42a48938807028e49b40b3520782da35fa8f1c87d1bbe478600984a0a16f42dc0d483c2a3b304740b851cf81fa52f2764c12b1d913f7e2f58fdea39716046d451c18126024491b51a58126024404783cb0e72177a8cdc27505ee1ed288fc6c5223d461e83d90e520e545be04680910d864e5a8a9c08d01224e5a88fc4892941293e00d8029223d25ee52785e512f544e60468091234d447e188822aa22b0234048876b0eda0b02760c29d05363b02880c3cd276143ce01a91cf14293f56049809127ed3bb67ea81531ec137560a88eec9ba715e480e4d718196032453885c10c091afe35f8a809adb374c6ea8d6d053235c26eac29b053a375286cc79925cd4326048808f080a40da861c17d03990f1e048808f078d424e048808f23c50f1e1e683c69bd3024404783cf25e523be47791cb1c31374e6b78dd3053e37a2836c031005e0d0a49fc489127e4b72835c7512191419e3b48f28a05b00bc2c789b18bbe26c42ec4ffd81420f4436482c105860a0c081909300653fbe7f48cb90bce2da27f4c5e50bc62daa7f2d06d0bce17946724fc187a23f04141928a9f8300cc0b7924a9f7b02440499238842f188410b92dc9f63087496e4f8d87ae086415d4f898bf60af2094c32b02520d2a7c3c67f21393e168c188d69f0713bca184f7f8ce61a42622cc4d0ab631127bcc54d0bb13d76084819f028d3d362eb9096829304240a44f498e520d220c1c183160515fe143930a802f15fc00b4f47a22a18ca7a2c2551eb53d0616482369e7f1ee4799c7c51b113c9e297856290e321e44384f25849609c2785c19d29013bee07494c29d5f18049374e918eb20e3270dc3271b9309d41d74daf8c2e1b349574379873a0de249ac1a703463e421bcc3f726863c3c3f983cd0f2a0de2232c3c11bce37921bcd4a923e5062631186f50d5d060e33e8b090312386c33d8b070cee2c043a886491b5e2c1431186f5252a24d45578dc915be060c3b683d70f121e1c1d1837906f6327c39d867308ca16ec33f84b09b932c1437a86490cee2c0433d8b07031219f45848e1b0c461abc1398935155e270c56687510f2a0e541cd878915760f6c77d8dc8830736bc58286f50c9219dc580867b160e062433e8b091c36188c3578273126a2abc4e18acd03060e447488ac11d5e21920c1c67d16122aec8358daf160a1bd43248677160219ec58381890cfa2c2470d86230d5e09cc49a8aaf13862b34193883910a2213c1d7818315393a461c8821915823c6c3a1916e926b24d449c8e5515760e441cd8ac115be1d0c17b876111fe240c3d7886b021a41d43838415032603b429983e3297536be33b8b010cf62c1c33e8b090312386c3a886131d221db43ca8adf1e160e4456087430ec240cc84288ff120611ac10087af10d63c9455782f720ea1c1c20a8daf0aaa1b2c1ed83dd06c61e3c56685211afe045c7074f259e163a443ca8adf0eda3c9433b8b010c2619f4584818907222b043a190850402) (q (ReplayFast.packedGroup 6 0x19b26b3c6a50efe1cea3fec023004e019406d912501b2151c71c467184b635942d1c2550b4519a633486710e7519b627c83a527010b5e9b585a281630b1416b866d1c7a00b405887fd0dea092a3fec0b129d638b41659168897300bc0168e0b0cde1a9419e84b88cdb53c405844b99d9e12e218ec6bb25290b5e05882d729e238f216bc0b1058a041c01682d70a8e15442a9854d1c7238d471d8e37063a092c1b386671c42169411890ab0909199e26094ee863b1bec16bc0b1058a008c013802d00ca036416b82951c560b1c716865f063a1bfa16bc027058a008c03280d9016200bc00e802d23ee0b5c1d9824b0dfe0c7420293f71c590ece333866c85af00bc0138023003a47dc1d280b1058a041c0168591023e38842858e231c6e0b5c324866f1c6a0c4c47794ba8627502426483ca85af092c202940b206d02c605582c5020e00bc00e8023004e00b40328e2905ae0b5416482cf1c7a38c47168e2b238638e40588e15291238946b28313074a47dc1df83b31c461ff41478d67060e389c3c286ff007238ec30492890b22388428581531c6e465ca478e18a51302ec93e8e35098239ca3fece2905aa38c416b8e3d297638a41678e2b05ae38f43548e370d260b547188313077e388c1d280bb020e173470c87fd112613da189ce29059238b40328027058a02c4a448d6505aa38c40118e151c4a03648e18e39059e38ac16b8e3d017602ac017802d052a435c3538313081e0cf476787850dea38ec25c8e21299e38d2058ce2905ae38f42a68e370aa238d422785531c760b3c71582c91c5a0b5471880b501620b14083802d0dee0a3c14a82a9074a0efc7138e2303c238643fc87a1007253ba8e1c2d71c7a01942a391c2a46b1e1c39786aca31306548c4516d807639ca844c4d524553b1616b85a50c9a4f9a42cc5330a7a14e471c8e351c6e024c47343ed9c4a06441b380db017e38b4032806f02a60414717837b1c62539420983ed10b21eec12794ec9bbf14cc16c91469b2b0b848b64d839bbe1282370d23508be115c291923508ae117c9ea908884671e1471840bda22635aa032c0bd1c761b846b282330976019471a80d5018602040109224817b1b846b28233097602f471c912500ca38d49808e29031a0354061853126c2020471380210966192476292888dc308cc25d80bd1c7244940328e35260238a406a84c31c66498c94f8dbf0c9219742ce8e3b1c7a38846ec86e105ae08f49be8e310352388a119c0bd1c72449411985311c76360c6ca8d649b0702f471c82330a5a38dc2988e3b00ca38d426d85d28467360c6b280651c6a136c05e8e39224a08cc76293011c52063406193611c4e4a26a3793dea24f00840404ec5817a38e489280651c6a4c0471480d50116021c0588e371c46117c0d48e211c6208f42ce8ec49b074d1c71280bd1c7244949808e29224e021c001800b1c4606a47108e3102a6360c9445127a68e389405e8e39224a08cc9808e29031a36543e78e3b05aa38c40d495011c42388c999807d0f7a05fc8935347817a38e48928233260238a40c692af034606946b28e231c62021c16a87cea24b03a4a7742338c92019471a82331aca136c0328e35017a035425992f9268d08ce32480651c6a063406a82332a0a12cc97c84571c6e38cc045912484674c0471482d5046638c4a8095032761541603284d91c69449601d859e80cb019471044df897a48f2032c0bd1c7214bc9808e2900ca06348928e2501da54142d28e3b035a06ac7188e2326660b541b78087228e44cc40881531aca13b49808e2901864d8426f550784de262aa82c0bd1c724494712852f01da3994a775125817a38e429793011c524abc0d181a7034a35947118e3b1c6203a42d288f29bb314eca838e3489bf250c71340bda9de4c047148065031a449471881a5035206b4a808e251c42388c9998e3b01ca021c26f8dd91c6a541c05e90a911be38bc2ce826b101638b471982c9007644a205ed1251c6206b471d95011c4206a499981a51c4a039426f8dd91c6a541c7118087260238a4032818d0f7a465c71395050179541e29f85371c7a49a471b5505a60238a416495049bb3449471881a91c46021c0d28e2501ca06b471d8e21266654049808e29031a14ec2d285571bb242a471687bd232e542a26fc4bb09be13547198e350076360c2ab526988be1c5a892ce2101aa030c89286e11c7a139c8f35125a60238a41b782d52a12449471280e51af249a4a83550b84c2389aa84c7eb22264c04714836f031a3a844a180e72a0f389ca82c2611c59540e88d807caa030694a7fd4b31c491c5638a8574a9fb4e2414a4d95a60238a40c681ad034e38846ca8e30a9f7134c84e4d959b2a3892a7bc4d325f153ce07394efa55e3592892c1a31c42449471153b1834a06a471294ef1c4145a69d88e308dc353e403094b31c4a068c0d381a51c42388c71d8e31260238bc71494f704d653cc16c8087031a03543ec88f3116616742d286e11c6a19248b454f98a7a14fc29985391c6a38ec71c8e3709a6174a252c5a5094953de06a80c30e0209ac71687031c7253d62738574a9bf537c6b254f381ce38b2a78c2cd29c153be8a18e22a9db465c71354eb84a638baa74c0e90b3d12e62a884b8a9cf00e4a4b54e585960b647168e3d0206151c8dd54e38a5a112c27a54e184aa) (ReplayFast.packedGroup 6 0x4c0471481e9070a38d471085a5002a38f40cb80b1005e01943bd85f70b8e173471b850b0d261a8413e83a5081e107c3b84437870a38d471080151c7a38b413193011c520dbc71887851c761694a7981970162021c03183e90fb222c401785f70b8e173471b86a90a150fa671093011c52098c1b78e31002a38f41c284371c69098e71680b7260238a41c28e351c42008c013806504c638c41f4852b0a5e158406c93511aca237471243e99c5a098c71894f3002a38f47108197010e0e1471a80b1020e52fc8b14263816e53cc00a8e3d260238a47108197010e0e1471a8063016200b40328263231623cc25c83e90fee22342ce85a51c560e9471d866d052a1a4c3548e37089e208427c4263870a38d47108023004e0194295852f01b238e407e93511aca35e471240b7a9e6005471e93011c5238840cb83851c6a02c4083802f01ae0bb41738e311c560dbc1d39169097205a429a85c71c6e1be42854015a60238a47108197070a38d4058864d0a7a005405b8e2d29e61f3c1b784d71c6102de00a80d7070a38d49808e290c9a38840cb810700ca0b6c16f8e2b1c6207a4a6983a706de3b142ce88f11c76203c3fb882102d100561c28e35260238a43268e21020e008c01380650dc2005406d912529e61b6c06c8e391c5a0dbc2a285411c6238bc71d8e37084a48544774015870a38d429e93011c5219347108197010e018c05887d70fb2444c44187cf106238b413180b71aca005400384a7028244a2418ce21260238a471783851c6a14f40cb80b1010e018c3eb91130c9a0974a038e268f9f0e1471a853d1c42065c0588087260238a432691348dc30e1471a853d260238a43268e21032e021c0588367226a1b6e1c28e351c42041c011802700ca036c89280d91c7215142a08e3b1c8638da368c5450c0910de29d94ba87d3388404381970162018c3eb8443252610dc1f444b99c42021c0cb80b100c61f5c22183a724064a4c21bc41103ae38921c2c4b9070a198c7144385a55e359425c8649086e0d9c710802f06de0e147188e2f0152067c0c88197027a38ec7128e230a9e109c9888e2b121e448c3db807d097648921c2c02f004e008c00e8e21086e0dbc71880b1097219241c292af1aca135c1b380651c5e1b447168425081e47dc4738e39224a018c6c38e2b2622388c09080870b1a44443e787d703c212ec4558e270db612c2368ce21086e38bc1b78e31255e35941c284b90c9202c4083802f29e61b442a886e1084e38940a994c12152051c2ce84b1097644643e746e189721b44332866b0aa202c4a7983850c924abc6b28d871c56388421b836f1c62135c1b3802f003a008c013802d00ca103c9888ed11c4612c40438ece8da302c4a798385097219246c38e2b1c4210dc1b78e3109ae0d9c71e86e126ae1b44043841127391b8625c86610cae38f421b8367005e00740118027005a01943818e3921121634768840f294e276a368d4f326ae0c0c00686d11061135e16f82e51c5a38aca798d86870b0e146b284371c42135c718836f2869135e1c28d650a5600bc011802700ca1b8406c82ed29a238f426b94a88dc301fc07e86e11c7214c471d43858a5612e421b83671c4200bc00e8023004e00b4032838502a653e47178e251c7a382c33586651c520dbc71882ed084e03642078ed128d10e161c280ad017214ac25c86491c4202c4083802f00fa12ec258859d028e42a4a608e290cde53e471e43858a5610dc71091d31c7214b429985311c6e38f471d83851c52490e1b78232a3a700bc2958107017238843db912d028e167493851c39c624ce47154d959c42008c01380651b2946ee85487bd00f5365692181031c6246ec1b78e28897300bc25c84d9096512e621b83671c4202c4083801d005a035c063852b0a9e15242a1824b1c7638dc71c8e29033e022c892836f1c6238bc25c887d09b202048e98d6502a6389225cc5431c72449471080630a56153c71d819f0162152471b808b11721edc21b802f0b3a050425a84cd09b638cca618d64886f38840588107005e10dc295854f0a92150c71d8e371c72067c045912522c6167425c84d9096912e621b854f1c763884295819f0a8638e489280b10a9238dc04580630fae444c3248663047638a221bc01d09b212e471c84371aca03f404044379b2a38b425c8e39005e1364258858d0b3a12cc710810700ca16d471d819f029a42a48e181531c5e38949a8915b0aea10c421b9240a38753cc3248e210162530471486690cde047471e8e230a7e4df26cac4b91c7200bc26c84b10046009c03291c302063654a6844b9805e136425894c9224a00bc26c84b30c9212c42c6859d1c4202c4083819f0a62458c04394451c4638a408e8668870b00b429985311c7a38ec70584b9067a4ddc1c28120a423484403c528981a248460038234a387388403180b1020e00bc90882dd05be0b6c7148e311c56067404491c3228e449471c84d3096212cc2ce864927ba1fa63f48d6aa42338840588107005e008c013806501b2522406d80ff1aca38940a98191028a44cc854808700061ef47118077023a047c25d90a6a3871f9c408814d242235aa8b4c7f9102207a481bc36f0469098ea79864d28de098a767c4bb0f9d38669df8a191ac938561d28e188cdb14ac083802d0aa2154c2a68e351c7638dc2e68e19089e)))) (q (q (ReplayFast.packedGroup 6 0x19406c80b11c521e141f68e31082635940a980ad01764c6c713865f13ae41c4a1d40b19af208ca00ac2eb05da38a46bc8e30801300bc1c28e35002a388c08e811f001214ac29e853b0a6a38f471d8e370bae359c2854009802a388c71080b1020e008c0138065046238ec11d80bd001238f41f4855301b202dc71c93510faa03f47128e2d1aca054c2ac40b7817a08c471d80091c7a0fa426b823b070a38d471080b1020e02dc71281911cca21f4a838d64816f0e1471a93bf001238f41188e3b255e359471080b100c608ec05e84d707d213e48da4009817a08c471d8023002a388c0a68e2d0faa38e41c28e35001238a432684d70476388405880b7032238949578e18829b0e1471a80091c5219341188e3b017a135c11d8e210162008c01380b703223894957929b1aca4e4c71c40bd8476002471483851c6a388405880bd04ae38f4326823d1c620b7c1728e2d1c5642e44878e39102e220c95640bd81ae08ec0048e29046238ec1c28e351c42041c054912529e638e47168d9505c20b6c0a68e3d1c561fac32680bc84af08ec0048e291c4202c408382ed05ce38c4715819d06de474211dc0091c5208c471d83851c6a01942ce823b224a53cc26b8e391c5a035c6ca82e105b6181471e8e2b0c9a35ac751854084770e1471a8e21001238a41188e3b002a388c0118027047606440ce8e251c624abc3c28d651c7a095c94d8e39272638b49b5842b27e9095e06283fd1d1d08ee0048e29070a38d411d8e3104ae0b7c17282ed1c5a38ac71e808903d24ac212bc2d707d2095c71e42d79c420b5c0a08367047638c41c28e3500c602c48a387bb05ba002471480151c46388403180b1005a361c8888e2b03c20efc98793111c4e4d9414b8411221638b216ec49b00fa53ba16bc23b1c6208c471d82d725e508ee1c28e351c420024714806301620dbc11d82d71c7a0fa48a387bb10220b7424d894324224cac71342dd8162002489a8e2885af002471483851c6a02c4326913504af0e1471a80091c52193436582311c760054711802f0112022c34d8e2b1c6e152c2eb850b0d563be211dc0091c5208c471d80151c460e1471a802f01ae08ec044808b1c5638dc17385d70a1638f4355864d1df21a6a11dc0091c52388403180b1228e204411d8e3d05ce4434715423b870a38d4058864d047500261188e3b00120b8c71582eb1c7a022405882dd1c5a53cc710806305d238c40ce87d9112615048a387e701ae041c03282d71c4a168c43e88df1316095c6b245a38b3a18122a0c0151c460e1471a85c70bae23d471b42d780120314118908d1c7500261188e3b002a388c08f811d1c4202c4083802d09ae002416b8e3d07660fa4125836722c613e60ce823285af13e412d8d65070a168c71a400989f20e1471a80090ce238f2004ce21001204fc27c8555046238ec26b80151c46047c08e83851c6a018c0588023004e00b403283b307d2154c12588b901b21edc3c2875529360e1c713825304ae50dc0824009a9be0e1471a8e210b3a13e41188e3b09ae02c4083802d0a8200240c8819d1c4a38c43c282d7018e08c471d80151c46047c08e802d00ca1e0c39d86590496367c0ed42d7870a38d43c28e3d0046009c16b45618a963d322a0c2311c7600547118065011638dc2a585d70c09002603191330fb2464c1b388830012092c32488da89f308c471d84d7002a388c1c28e351c42018c0588023004e019471c929b0a8a389406c819101fa35940a984f90b3a18142e385d71b6e38da27cc3851c6a3884058810710fa1f4c04584bf2705135e011802700ca036c89280d90a8a38e2134d3110f2a4f4a118c23104c74c047144231846238941318e2d070a38d426b8e3d0c9a38840588e2f09f2039413444f9833e169405b423184c638b41c28e3509ae38f432682311c4201942a084f90db60d9c1b792551c6108c61c28e351c42041c16d82df1c5638c41b787e90461150626b8e3d04c638b41c28e351c42041c1d2854105be38c41b793e923ca08c22a0c2631c5a03fc1c28e3509ae38f43268e2100ca13e436d836f1c6238bc21281d289f30e1471a84d71c7a1934710819f0b4a02c405b44d784c638b4710819f070a38d42d280b1020e019417087fd07d2458c26b836f1c4a38c4215926a87d30054711802f005a02240458e2b07d238da26bc2631c5a0b843fe8e21033e0e1471a85a50162041c43e8153131609a61348d6484c7098ca7744b98d52283221bc64d016d098ea798e21033e0e1471a85a5002a388c058802f005a02dc3268e3d04c602240458e2b1c6e0b9c1f4c54d0d520a540b7850a84c73884058819f1c5e0e1471a85a5002a388c08e810700ca21f48b1815306ce0dbc71287691c62109c1d182ed081e099447540b7910224bc2534015816e005471e93011c5238840cb8087070a38d405881070046009c03282e10ffa098c06c948901fe040c6b28e251c72054c297947b2266490c71d4263802a38f47108197010e0e1471a8063016214ac2a685530a8e1f6471b8e3b1c72220c13140b7802a38f47108197010e0e1471a8063016238b4a7983e90fb2220c05b854d0aa6151c71b8e3b1c72098e22785a50cce128205bce2d29e638840cb80b1010e018c1f487d91162462c40d93011c52098c717836f1c620d9c05b80151c7a1e1471d84371c56) (q (ReplayFast.packedGroup 6 0x35941f48e2526a24c04714836f128608cc40991231c6642a43db84e327ba50dc2ce87dc87d34abc6b280871c4638840ce800701b6002403281530826465c3db817110ae0e941f5427d800e031c13e4385828a446c8cb42d79c42001c06d92af1aca018400480651c724d440818e251c5a450c94994871c4509f6a1b857d1c6908ce01d80bb0986167c3db800d224608d2056c6090be9001e0038e35046602b42a783e8815b08cc0568e39000e38d403693011c5253749578d6500ca38840ce8197033e06447188e231c76389499c808f213638ac71e870304fa04f48f4890a84fb001c71a94dd260238a41198e21033a38c403281971c46023c036819f1c76426c71e80ad1c721c0c99c8e2b059253cc13e87bf106a4ecc71782651c4d09f613e80ad1c72001c71a92af1aca5374a7980bb00fa38cc25d8457096109f611980071c6a38840cf94c8847b22642b14233815a38e411980071c6a01b4a6e93011c520b249578d6529e6019413e8e2b047a38cc01d84c30176167c3db808b001a448c71b82350a924ce416b8e30847b09f47158091015a38e411980071c6a01b4a6e93011c520b249578d6529e601840328457047a451c0458e370a924ce406c8e3105ce0e1432494d9223212ec84e4385800e38d40458e3706071524931423d84fa38ac04880ad1c72001c71a806d29ba019411e830309664ce406c84b11c620b9ca6c4303847a02b471c8233000e38d4a6e93011c5253cc2a885491c7a38dc381808b060612d4324843726ae38c2181d4dd260238a416494f3255e35940308233000e38d42a48e3701161f6445980ad1c72154471e870322120a5c06b827d1c561b7c34985b30b723a7a13ec0ad1c7208cc0038e3529ba4c0471482c9255e3594a7980610112361c9c291470c9222ac3dd80bb1c66115c11e92f927f238dc71e86950e061b7a11ed2af1aca02b471c87bb017638cc00384cd1c6902ee01d84c327f502b605680071c6a150c03692af1aca53749808e2929e601941818385267238ac05d8649211638cc01d823d111e1eec4088075027a443211ec3ed000e38d42a180bb0c9212cc223823d1c6e38f4032806d06060e1499c8e2b0d2a08cc27a40bb847a38dc71e80071c6a150c032806d06060e1499c8e2b0d2a4c0471481e9046653741648009121e203c40d888d04fa0e9427b85c702c602ea181c23d1c6e022c0038e350a8608cc03694dd260238a416494f300ca0c0c6c3843723850c0ea6e93011c520b24a79823d1c6e022c9578d6500c208cc3ec88931c7a4a9441680071c6a150c1f680650c92422c2598e33088e00ec8948e2102a60c0c7124437846653749808e29059253cc16b9134870b0e1471843ed800e134c71a423d800e38d4a7b864909ce4c040038e3529ba0fb471882331c520b24a79909d0b3a08f471043ed800e38d42a1823300da53749808e2929e6019499c8e2b09aa4be432494d50ba60fa6710819f1c7508ce29580071c6a01b403294f91c7a08cc71d85310a6e38e471b84d322764be43778574846753e471e80071c6a36fc2da8e33046638e426982578cba4d9a119d2af1aca00ec05c80071c6a53749808e290a5a130c9fd8e370f6e08cc49840079c42001c1c28e3100ca064471291b91c5d04f609e8e20800f095c71c8007015a38f2003c0070c924abc6b294dd260238a471082571c720b24a798065143214f421b84bb00e6361c2d28e2b1c76151484893391099001e71094dd260238a416492af1aca53cc03083e91c7a193429e84370d36444489a88b9000e050453b43e984ae02b471c4257892253749808e2905924abc6b294f300ca4e4c12b84c10a5e38f43ce864907d238ac04882e701b238841f684630116245c71b868d1ae9118e03088b9228e167c8da87b71022001c03e814104690fb60ce84631c610fa69808e29255e3594a6e93931c7a0fa471883ed1c42118e0cf94ba87db4c0471481e9011214bc9578d650982537416494f300c222e48a391b50f6e204403e8235028238821f4d3011c5207a4044852f255e3594a6e82c929e601841c2914710220b5c11a4385833a3882171c08900c200e414c81e300f21edc3df8819106a4c648bf82e305fa0f8436788b886070b348ad841106061b3427a42e3858e4eca16ec4c127f50b6e166914685af0dbc71042579c6a38a416b8e2704ae38f49c994ee85af0b2403391250a564e5c71e854d0aa638dc71d808b089e199ca269147228a5054250425785920bbc2a68e370aa638ec333808b224a14ac7938d65007251042cf81951c4908ee26c931684670b24a7980610c92446445c85330cba38f20a6c61d0c8d02b6a6d8e2d1c5e053412c8e2904ca03f46b28e2700720b2406281791c4a53cc388854709ce1da405682571c6a08cc11d864900f21bfc3db869310324c647108e2b12121c4c0458e3684af197493187170dfe1a4423186b90c8d08ee16494f30466126c71081531212465c00585b08467078416494f3046e448c3db94b3232d02b60568e3b002a3882118d3751c4505e6080814d8e22151ca7a40bd88ae133a05dc1791c4502de0ca9378815b14ec71a84d51bb100567128d6502a6005411980ad017201ac058cea11c5100560588065002a0b848ed40b1801200a400d802b012638dc29a8e350cba135485040159c4a359471680150a56) (ReplayFast.packedGroup 6 0x1e5421f843d1b361e2241bc17102ee06ac2ec4095812a390479b829f1e9d20c604a829b2049206693b84b0902f1b9c6cf48138ea21e2a408d2050f15202e29b934a8ffb0b7429794588ff709d492c411b82363c1a3fbc69927320ea23f7c39f26051fa65328227084d1f7608b81728fb3045c0d181728fab04ac0ab87ef21d51f4e37387cf8ea61e4c3c447bf988a31223cec6b30a2a0b023bdc6bb14f51c8e018828d05260b9c1c5471b8a0a494a389c62b04c51bf602080df02fa4d1237dc3bf15151bbe0d6884c8dd31af414383d105811b8637387888dbf0f740de93548db71bac37446a187ae51aa338c48b0b3519b61e987db00ae20da323c1bd02563b1a117c7411a2a1d0c644873f1a66191c33686771a624fcc3b687250e461d94a0888f9040222f441c8a210c66313c235822f069519b632387431912367c67283db15f24b2c0de8ba48ccf06f4965465f8eca055c3d889008c8f1b2c323865f0dfa1bec3768d371a6a19c4336876b0eda1e5467286670e3519c65258743191207943928723081a0fec06c8ce50ce20bbc17b8c090cee34c4050866f189e4ef410082b904e63b9434c46718e8632241fd8ce507b64d34383466d8c8e197c3768d371a6a1d0c64486cb0e4619b4338870711c2233c34c82731b3a32e413a94b7181119c639e866f1812093417b8ce48cdf0f5c10c8a208cdb197c37e86470dda34dc52581e50df61d0468a8d8b01b234d43658725189e19bc6728d8f0e0a1c1c2aa82ef05ee302405086771a6219b436482b905860f4477785248cdf1d0468a8d8b0e863224337871a849b0f4c19887db071e093421e466f9496079406c8723119a1a64139930b197209d498f8c088cdb08049de46678f5e1c1c17782f71812192c33b8d308cc71dbc8ac465f8e7e34ca323c73f0dea34ca2fbc02f004204da2fac0930a964da22f7cf691dea054470245b1890217122d1caed0bc62bba2bec1ab2679156624085288a831cc439c838689f309d424d902a89ef17143a7838689af0c5421e44d58c46187434844cf810a0b1c14d91088927184442244638206424222cc3270412386c13a8db903020d3221bc6cd0e09109e363864687db1b2c0e443e98ff6059a16dc6bd050e1aca16bc0330c560a2c131427d826a411c00842638a0a495a112c225026a0d8a127ce9503c908ee0de82f71fa23f4c34a8fc28467029406280f7219a0a3a118d3ff0065052e3b5813d8a4202e629380b181ee029203cc531034222e2038c2ed26d9019607582da802b012c932400d81da497a004c3d3106d001e02a8458800b098c7178005059209ac7164005800e00240388e35000a4d44a3285312991001600492af00f2001c08280151c6e38940388e351c4235940068e29000a1edc896912309a6427497c859d0c92522c46f40159c424abc29c853700290016712800d1c5238849578d6502a601e40038105001201c471a80db00ea0fa426980051c66422c40586490b3a530485488de801b525c71092af1aca054c03c8e2d0162001c06d80c500ca465c3db87bf103220d405c8e2b1aee003471840b9816200240388e350cc641c203cc0090172388400380db018a4abc6b28065020603fc42c8e391c4a38f4298807902a638ec71487851d4238c2058c00906ce02c4714813d0a6238ec0388e350b6a519209ece21000e4abc6b28e3926a2040c71288dd1c5902c61b380711c6a02e4710800701b64abc6b2931b1c4e01e471c93511c4a054c8cb87b7225a052c2ce91c880f301c471a85310a6638ec71e866f047501c67108007255e14bc29e853b1c724d4400ace3d002a38ea008c33311d500260048262801b078c8d840098022388400380db018a4abc6b2800900ca093c71381e100f21edc40c9123046a0d9c717800d00e238b48d88e2b0162109c7128909010e08c2058d2af1aca01941278e2703c2001c06d80c5002201e43db9123046a0d9c006881900e238b48d88e2b046e3884058931128a6065c711400d9c42093c71381e100f21edc89182351c5e004400380db255e35940308153027a389445c8427001901e61278e2703c24abc6b280390022388400380db018e01d403c8153097638bc712935101fe02ec16e8e2d1c6638d4119929f08ae498c2ce85b30c92429ca0793412889093e1328e2e801b0224043800d1c56388c24982348467001c71081911c4a4d440cf8e3b255e35942618dbf1c6502c6710800701b64abc6b28089010e02bc7158e2309264472038c0111c42001c06d92af1aca03fc7128191223a38bc1b3842500e2022404393ac80e3388400380ff1c4a06440818e3901b6031c9578d6500c222e489487b7000a00ec03e887d1c6613042ce929f1c690046710800701b64abc6b28e31033a004471680ff1c4a054c05894e10023001c06d92af1aca01847108e31033a08cc8a388110fce22e43db80c707d238cc1278e2906de3a8489a9289206e0b5c324807100220b749ee8e350b3a485a127d2af1aca539c7108e31033a4abc6b28061000e036c11988b90f6e0fa4719912929663894717824f04fa389a1f4d2af1aca00ec1f442339c62388400380c1001202240458003001a38ac71b82331c4e07bc2f78e3307d21edc8919037263638a21f4c00701b64abc6b280bb00ea4d44a7f4233811638dc0058e211c62067400380db255e))) (q (ReplayFast.packedGroup 6 0x277a5e0cbc10c7525de2f38976a23b152c2a68f00a23752944874f7f84a23dfa88cc6ad0d660b9c4f5511385ca3b3a888c1c31e0a039c0ae510d865a0c9c614510b881a48ea42bc857294a1f3a884c4050dc143d63b785289d63023c7584f97853239a26c1cf01081d003e8f1800f1b05396e042808b1cb53e3e83c859a9b5b4c4c6d64f2b8e7616442c780329e2b1cd47cb45698a661c0c2b44dfd8ede1dac2029149278a1e2234cc76111f2233c6c382990d3136be39f8dae884f187421342cf825635ea13dc23f04e107a60f482cf04f5273e35e862b050a1aba0ccc199032e06440ce8f8e8333273c0c781991e55273e4e78f149bab37546fe50e387a20a1c8d350e187ae4eda869c1730795430e0b78591024137060488dc0a173021c8ce50a183520ef48ec508b818603542ba508987ee0f341e15037876a25fa75dc06900963aea760cec1000940b63118f3882ab00dc072815500e9409e04482c7228d40860818574908b082442250038112021473d443fa73e0fec1c7843e83930a1c0e44fe18a4a06d42904c9f993e1812213c21d084d3f46142862b29213d6e14281fe9e9f206433940a782be029a419c4910b890ae605082b88cd319a44194eed8bce316208fc17702ea047c01780d5096616f2248c4911e9e17048624ea3835605d24dac3dd261912464da84911af63f42536cbb10bca34c24dacf4f07ae412a4b9c5470ae919a60bb811f005e19a2248cf4f07ae124482546698eb63a8c0ba80d503564bac0d486690965221e80480330c564f42248c3d509223d3c7f244918b7e1242053c0a7082d12464da8f4f0eda12444438973176a178c0918b5517122e9c3b2875b0b02166c47c88ff08d64f6c45e87af07b64f3c5368bab0fa62eb25dac123285d25ce44384911e9e178c54d48878bce12467a78491098f2be42f28a9c8923048c09585810b3612442448bb089230f441eb8f4f024604ac4da8b57171625cc0aa85810b3611ac1ea876511f223fc45e8887279e131c5da84911b62260c12386231fc23d6a4b9c5810b3611ac4b981e50eda4b2c1ed8d8b27e605d47f08bb30e7e440c47c88bd200636c477650038b02166c247948d20123dcc0908a649fc31bd45da876511f222f49e7942f17613f4e5b5812b15993f467a783d11fdd26d61e889b51e9e3fba4dacf4f07aa3f94196859d07ba41ec9aa939511f2240c0a78191298a214443587e7136a1054402817b231e03ac8f64f9d804e04da419c7370e6a048217ec0eb05fa20cc0e84f978242216a7c5cccb0bce2dca7a7c3d507a2119a78bc3dd1369119e3b685fb1ad21d4c3c584671e9d36ce8ec90e102e123767ce8f8b1f2e3c5c46e8db29cc7139c29046698cd20e32233c75b0b121db42fd8f891ad21e2c77e840b081a17642a684670d4a05c4975802d1cc6199431686830dfd3f0e0e381bd16d53d3e0d488109e9b04244d24f4984aa07d415c4f3785aa0b448024f359fae3f646e28fb71fba044c22480470ff93c9e3b78e9f280214a2714ce2919e62ed40de8b049e0f2a5c5ba81c717153bf62c485fb1ad21d4c3c58f7303524762777c6e71f113bb66618bb118ae52bc5804ecf8e661ce4a7e4ec58c024d4a757c6f5266d3a8e08e81769d431d042bc85ed0ebe4eac2d44e33831e38ca4ebc62313ad01c60808070894b14ec25245018a0240b2519c3d114650de66f4837894c7022453149938a6a51b238ac1030e29137e29784de8dc31e4c370422587ae089220cc395083107ce0f98992937303744dc4a15806a285202fc6b700bd3a7e27491ce9d2b1d4c75746e58d6e1b924d6c0851359399620394b09c870cf41c44e418e82408271ec3cd21c538ee2ff90269c730cec86947e38d821f8a71bc457249515f62eb857c9c6b015c87a4e3381be430a4fbc19713ed38c617386a9256938be3988d8c9c5b06849d14e2ba6fe4162714ce29037e071c5c04e299e6a2b92713c6cb255138961ee8db69c47496c37f45d58e721cc48bb85d51bf538861ca890e8cbf050432f4e1b91f221444da4e198b0216f2487c795121d1bb63768d9e9c1717f49374dd982be177a124c24903fd36de19690e89b2b090c12386fe9b1f1d5419c8405070d361e9ac87608c37186c96e4d67897a359a6bcc2471e6135de1ed92ca80e3151c0384d6b8b0a17dc9f84d678c22194226bc3d50f32135a6b2c73906720cec0b89494988b1cfc088846b220623e419788f6869b18d49d3834c95db3bb46fe4a8b9fc23db40a98e088e2b151c38a4a7b8a0a1dac35986b10e6a1de42ec4a778bfe17742ec81a90e621e3a50cc0d90bfa1bdc2ee85d925061cc439a91771dfa1e3c98886b493af1bd494a86b50d7a3772218c43103ad025604a8e411c891f560a087d493170a2c0ff434d864e0d324a1d003261124f67dd8f4302a63782497c27105d30ba412543938726499a48bc1d7288d243e21f878a8d730fdc21f9176829b1ae40a642a38f2a0f34151490b865a23b2484c5fb24d923d6297856491e7082445e88391e9218d2478c2630e6a4b7a477c06300c2056a475d1fb246d239e18c844491b714bc73241cd83220732459c5f70c5a437400f81368e5b18443a2872c91270c9c49e48818b06141446c859a90b3141446c42338c3a098c362814d279207bc02982b10465215ea52923b259d211639f9154887f) (q (ReplayFast.packedGroup 6 0x4676086863910cd43be1ee81c721de36da107c7551a1a343c123820e93bf14144ef49b5864e26d28cbcc471caa2ffa120c2412819420e841899ca31f03ec0404f4f8e6a1ce47a748579d2a215a2eac5d51d3617621e3c3c722470c648914de59bce05cc1a08de4a3030f3c9204dd989de37628bfc79325f545a610093089f1f179c5ca401980323e3a6e0c0191b813ac600c8eb0a237006488d4f2b80323caa78ac0191e29449600c91249b5b00646d648878032221a71ac0191c69359600c8d6480e30064038490f8032243a35cc0190d710c2e00c830a91d7006447546a180321a823f4c0190fd117d600c85f48237006408d485b8032216a8b1c019282d1b6e00c86da90af006442b513b803244ea003c019000d455600c9324846300641184fc180323f02895c01928e9299600c8a649ffb00647fe4ed180323b42891c01923a9290600c8a4086f300641bc50f180324a2a876c0192949169e00c85a687eb00641fa50d980324b3a6cdc0191b35426e00c9472a0130064804456b803215aa83cc01927d9418e00c91f69fdb00648954885803222127efc01927953e0e00c936a9ec700649ad430780320c1a797c01925453c8e00c929a9e43006484d40d980320362019c01900653c7e00c90789193233c4644f0d84c21c82761c1c102193ad60a090669d5b18a498e4a7b8ed23d9a50cc28714f51c6e8768fce86d3006436087930dce4944282871b06d23a9453b8281060e439c50c4ea58d821b9c282871b0ef6114c39782e50dc13a5e84e867286d3006406b80c701aa0da2717c753279920ee0de812b1075388635d8505236643326c9c6650b79361e0af8d689aff08241a64d7784ea1fda52bc67d1a19177694185dc948f1b2485a49dd8eaa2772522c2f70cde2ffa2f4c32d1e2e0f749ca90f1082e043c0bf81670fea17a251fc6cb1f0528ee3998737066a1b8486b805e8ddb34343768c7e94730a5450682e50f1128c63c9915493f3188ca5149f58d923c824f0d09d2945277e35d88b493bb00641fd8e20938f01549f149c38f5e3ad438349878e5e1b8221fc0190eaa10fa35ac6230dea1ad24bec7510dea460445a49778e6e1e143574965813e149216dc28720c60b6a4afc959077e4b7a4acc6bb0a0a1e14358492da5ae1cd44964955824600424a2c8e125e924b6282826313c21772352c74b0b063f9c78788fd12fe1a94850873a908f2cec1048b8c85af006496f816f05ad164635e828714f64b0221ac3850e750fb61a08333026d0e1600c91fa86e71bd44e14371803250921b4c5071431093e423864d06e50796086932925e9077635d93d6818309cc1f640738dea4f4a036c50525ae17742c8817080d71af43b8406981ce0e12011c3bf02e900660118a450031009630b8ec2803300640f285bf1259006601284350032008c1cd80c1049e0c34052806d00d201cc0358945148e27d478681411eca36847248035142a1ee443984811ec60336224847080d7277c3b188ff0f5e0774011839b01820334035806903ca07542e2893d283e179c127802306360bbc4c387070c9a19fc4be424f86e20da401183d3049e139c6c9424f86e2138c011895507a6033406080190736093c0ea80a51afa11124aac36906e1251e35d92e6926f1b04348437180e60dc40f2491f94620d8a48dc6c121b1115625f8fec849f008c0358069061a257a0f6c3332111045636692f481a3448c3db80d0819f022c0438f1e8047008c2df811503ca295c01185c3049e008c1b480cf0722079422a894712b2008c0f2836912ca247c0a081c7271a25541e7802306d207940f682010442407c4bb41ed80460da40f687310e6a1ce4a6341ed819e008c0f28369072211540f2891b12b2008c0f281c709c6166c091865f138d008e067807312b20334011929903da0e441cf89dd147e3a940de935507b60f744fc8d7f02e624dc2e24a318e72166a0f6c115019e01cc51d8ead1e5e0e8c518812300e628fc39f876311ee23e441c88bd03da27e48ba8327040224fc39f80731472184443792d121ed28c60678073022a28ec79783a3147e1cfc3b188f910723ab442781ed13f1045606781150cfe3c341cf8f2e822b01cc5188115126e079433f9460946319fc2ce85c98eba171208ac67f1461005e08a85c9002d28f639f86cd1b0d26ee091893e815302a403b499787ae3c8a4afc21904e1033e06781dd92360792067c0cf03ba0da62df8024819f033406081db03ba033c4ac806b00d2507c2df81e5038e3ca41b48a47028216944fa894907061e0ca0d436983ca071c794806900d624f44af84550706506c1ed873d25990776067895900d601a40398f0d03ba3a9494c81bd127a3ca41b489dd12bf0dbc9aa492d8bce3a921b4c06b1aee0e0a067c959019e51443a7806b1c5e0da48208389064601cc03486870d1e19f44968a39137627e451d944f040209c4177864712bd033e33e86870d161e443478959019e0304035806900e628f44ee8a3b1472265c138832125863a5a797c5c100493a5e3c8874b019a3f7c408499784024c2446288411f8e3ab410c8e97132d365e6cb84bf1e5d45662aa8708a2ab1b0ca5a495983ca179c4ac51438c461bd477c51358ef61cd496b4459917623148ae882b10821162899c58320f944a639d83c113d544961e683f724261ae24efc7410e86) (ReplayFast.packedGroup 6 0x32b65f98cfb04ea32b28fdc5e719dd478e5ac85e71925469e6a485e71779465e13a9186a30341e4008517b81a645ea8b1c5fb27991bce20586f32999457e2f38c5ca257179c581510d8b0a439e2c390df844608540194fcd8c3e18845ca4b51814a14a223ec47d16a110a620f84289f671874a334f47930606f40e08b029e0f179c6784ec78ae615b406c4eb9a1ba510a74ccd3b0bca2eea74bc6cb2999389e86e94669737179c5cd4e218bce2d0a1f8c3cd07e2437a6fec8b313e1114e22986b09b5b160c46c4da99e3e1cea6c3c5830e75344e78f912a9a1f102c06c4d0d8802100c06c44838906028c79d4d0b89220b025cac1351729340e22b915699b73da40a98e0499af179468a4cbb8bce2a6264fc4ef102931f667785e716f931160d680d897ff4e7c2a98d9e972b04cc0194b938bca34f25c8c5e51a752e3e2f28cba971b2df42f28ce697172a7c2f28afa970f0fc41ca8fb280f30b2c03c4b758bce352a5b2c3db0fed2d468048dac82370e6ca418333217a084c10f811b0266458a591c11b1b512b66281814a93c30ccc1cd930292c705fc9aa4847861a249c75c484587364382376ce9725291b969c4829286270ce40d583130719093693b90a682b7056c345824c88cb17fc78781a911f91166302881088330fdc1e68755273e10646cf431f863e439a126c24d1f1d1066232930a849b336c1268f7502b5093663e8cdb02b61e4c37283670eaa205c1fd8419049a21142f38cb117fe1bb46238d0f0c22082422c8634908b056c3c98cdb0eaa10641fd824d109a205c5c88b23171e211c39f93ba8dcb278463e8cdb02b6258c56c8b6523c6179c5ff8d07221a31fc6238b510412160c0af8639108a35a42ef88d10dca13bc8f68d0e92c7056c66d8c7d16ca04b44b14b6599b6246c0ad49e18bca27825a8c32d17fe311c1048845276a457a422cbff1a1a211462349e18bc62e2a372c6b70dce1d4431189e10dc92bae9cc92aa95b304b40ad496392c62cea52bc5e7188d1bbe6f686ef193d29163088c44947f2a5c2f38aea92bb1e4c8c046998ea617ec3c5420f84ea4d7a0adca3f0bce056c34c820f18fa257462389f5064a295a51fc15b0d32083c63e895d16760c944fa8b23108e513c33e8b8e92bb1d2c3ca8379073a0f4c2e091e3296e228c9d7890f221e28fc2f38d0315d62ffc4ae8d0e947f2a5c5c38b23172225760a0945c8fab06fc3ea439787424492107c15b0d321d2c4ae8c7d23ee291c1cb83fb1b3e44942e0934323c628fc2f385e5188e2bac5ff8d0702560824280834d22ae183c3098611041d28fe8f18b3b17162c8c2f1884717120c9c449934f08d638845c8495d92ba056a21fc3d3273e35c421f46998d3228de6858b928d3331f40ad8a370d3228fc2f38d13148e465a51fcb9516761d0c19287611caa23e45918839216a1af45c886132066218e43188ec8d3328dc63e815b0f2a4b9c52386bb147e179c2f28d1317fe343c68387430c261a648424a3f972a2e2c5918b910e86178c30993bb17121a6634c86cb1f12171251bcc7d02b625745238a370bce465c6894a37a3ee25745ca8b3b0832258e72a8b2292bb0f4c4ae85e723ee28dc21f495d87a6258c21f8b50907f283c3c4483b8b02458a1efc3dd1075056e0ad8d8685f7165409983de82b7056c63e8a3f03ae170441f8d0b0e961e442f38aeb037a17949618d0717fe160c8d3810d188e21941e78333119e475c3b8873b1a1e183c6fe839f05f520fe51f81d70b821d2c3c88c7d02b62e4c5c38a9717163c1c2f192c317122c8c2c191a7021a2cec43283cf0666233c3b891d70e762e443078dfd1d6a2d42396c1bd02190f863a883df90b61cea0adcd8719b62b640eb8c7d02b6342c0ad85c10bce32c45758d03037a0bec2f28d070a020f7c6238327025619f44278d0d096a20fc420872d1d323f621efc331148a2dd217dcaeb1a0631fc0de940282b717043c88b65172625844ae8b8b152e2e1c78391fb16a2178c5c485830a022e3459d8327234e19f45918b8f096a1b24308944f0e8a3f643b882050416127c24e815b024616649868ec71e4e0f841ef82fb0b3e37120adceb30b36049c23586331e8e230c99085a10f620bec997815a971b2e4c19894b716460bdc5bacfcd04aa106a51fc5c518fa335c5c68a3f16e92b6656c839919b7336c2e24d0b8bce344266dcd8718fa28fc66bccd70bce344a66bc76511f2233c2f285e71a0e2bac48485fb12fe199c68784ef07b6184c7138696947f2e545c58a970eca4f6c2f188f907b62e2446789090bf625fc5c88a3f255131f65c685e71a152b660eb8c7d0b82480c5ba8ad919b6335c0df9066a407478c8fb83dd23f6179c575883b073e311a8fdcb8b152e43bc5c34c7d8b8a3e3c63e8d8796ea179c66d4c7da3ee478c3b288f910a231f46c38f16a3ef2d442f38c7ea3c72d942f38cb098fb1d9447c88511fde31f41ee8f1723c64b2a8f6c275255547a60908671006531f65a885e518f947960d6917b081d3e3e7c78d129c5f17ec71751e382fe3c1a187c305061e03628edc73b1e12164c29051d58eda1e228e9c7510dea1e3a8e8c7551bf9472630080d8a3870c9c9a74105820a43b28dcd3af21d946d623d8032a36311ac6fcd0f71bf1295e5ff8209289e295a74cc7b10b42055a711cfe71d32388c4bf51a78412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc0938f5f15663bb211bcb9d1896273457941258d722cec3af88f9117a20e447b884306b21a6c1eb821914fe33445bf8ae3145633e493d93cf008e346c091812506c60c8c11b4d1b8cbe33fe0df8cf099a31ae459d875f11f222f441c88f710860d6453f821907ae33445dd8b0b20e206f44aa4cd1a79e11ac48f812317873d1c32f8b13a2562a8253fcb9d0bce346a1accbc319fe356453f8d29162633444f381bd133a197c80081230426087ca418f1f06b131867e389bb21d5049e34d8b0b024e3182838cb0b1a463894666492785760b0c838892699a334a45898e2519a1444e0c3810ca1e33dec32789bb840226ea093cf7b024e193a849c2211f9b4b7488f8fcd127d40066948b1319fe38940de895519a10bd60de8667083a23bc1f283e305ea0a6495593a526bd3d7e5a28ab317753d162358ea989de489c2904bb79706071c5db47e987ae4f1c3f48135123d37e65de8b0d13ce2672318cf7b08d618c46fc4af5973e04ac57a4d679e8a3d7c7548cee92ab255432f4b5d8d9a359c21b45698246247a201c73916b90c7e360831e8627100c189411b9bd2046a077c0ef0ad102b629880ac839f03b40e748db81ca236a011c1a900450b6e1e882da9ddf1e4c7774ec58ea63b1272dc0871cb53ff61dd91129feb02fc7fe4fed80c24cba6b2c33d1ac9133e07084ce85c70b1c17143f59bd20fd2732c0d31cc91ff626087fc939b1d0c4e6483185de20c27e0c0eb28f900360ca800c815b065405641cf832a073a3f4cdf70fd13d3e8498fc09e93484c87840258e8a0092093c04310860c9449481268c2b11b430a86329e8b2df454f81c717613c6e91d8ab31d9f3a7455e8b4f037e31da74ece9d0bce481274ecb57038e2a42746d065168f3fd474e8b4095671d9447c8839117a184c8d893ce93c31d9447c883913c239545a38bbc93c32acc59748458cb209c2186c39b21c204d44f0830d1d9d0c163988f4e848b091418282708d431b240508e8c87c31b240518059058614a4177915885f70bec10c86a100220ccc6f483d7278e04d491283e08d430bec10c867f0d420e6c422830d1d9e01440258f4904e10a5616182c1060a0a52350c2fb0d92454c10c83d7278e1ae42c086a108de04d442d883b16ba1404256846909de3c6a767c21923ea07d47674f1b8d9219bc10c83d70cee3f945f18fef0eca23e44818851119e21ac78d91e3255650c413986cb1e8a47d27bfc73925053b3e981821904e2500404093b9018a3b3a350c3d7278e11ec245909b1fda165c3504da98ea236a217dc67705f53a4e39c85870b0a41e41b042fb8cf60bea6d4c85b1b512f06312931c86b308041ac8bc09b172e042f38cf2992f15d429142fb85f60cc41c88b8f848e4002575c5e5155929b653685e30bce2e9a491c73927e22d723d9cc170bce2cba17dc2fb0d7319fc2e4458b920621ac47f87af1d250d5e5c78b6c85f70d5c3a8839b275e0f4c48786b924220f6c33f875d0b020bec6b483230e6e0cd419b83ab095a499c7bf867306ca08b42cc858b1fde2f8c27787b323c632b413a8aeb07510eae5ca907906c90d5e2c083571bd20ccc8e5906b0c4a2e54008826529050d5e2c0875106ae0eac5f18d6908ce17ec90885bd0dbf197495443ab92460d5c2c083ab0e6e2d7425686df192e11ec280858b1fde13bc3b288f9119e4aac13a8cad963a179c5ef4c97895a1d443a1875f206623e447b846b119e210c2c584ef28621b2c339822d1c3217ec7f294cb1fdd1b7e8f1857b05aa14047f291970dbe2caa1d5c581239641ac1d5928f0c4a087c5ca835f0eda119c15e81751e292d7619a8b950ce2426a4f1cb5d192d0eae2c091cb20d60d843128b9486af16043b288f9117a21441ab83db275e4a0c8e5906b0c1e18945ca859b08d618cc33891e305aa00cc19683ab02be04821abc5810ea20d5c5f18a710bf64a0c70c927d0f1d0d5e1ab892394e2278c7f28fef232e0f744d093db12450d5e2c09283239641ac65686250eda0d5c2338d8b02ea47a2941c335066e0d4433893f1006532b63b288f910a222f42c091cb20d618945ca859b06c611ac83c93cf23c60b54196812102be0ebc78b8caca4e333cc68e8e25198d49be20484071ec50bee3a882faa4db140484d50bd87360f4c39c85870b0a0dc217dc39b217a4b8c10f82faa4d741ac5ca4db79522179c560417fa32e3c5c1ee8f1102fe2c946db8a8c97370ddc2bd480f9b3218048764127824e08da30ccb9b1a3115ee58085e7153d0dde0a0857b17622df42f181c706ee2e9a2bdc5e70bca33bc6988f5f06ef4dbc97842d596da179c661423790860504874837703c20b5411b880f0f3e18642bd886ea4cf243c3c285bc9b930cb46e452658ed61db415d525f8bce2c1a92acc990bce2d7a912d2251e3d492e2f38c56a47712042df923b18ae324c5d89185139a2c0291dc5e30bce2e9c5a1923b16b1490e5db85e51a6d48ee97881230c9d48de3a08743190548961418240a42f04dc019847900310af630182bca37f1d0c39f8c9c926b1f749ae42a3a3e60a8c49a91bea42b1e4c6c590d90f9d430e204923a96771cfc59d43418682430a908d0a103524bf41af4487890e11e484d5205837a2b02716c53f1c5935de02b8032990b0cb46bb4b3b8e821d0c6424a5794ae2cea901cb5b0bce32526f2c1ab1bc9) (ReplayFast.packedGroup 6 0x179c5ae8cf483673f941e7846682ff04940d9817f037608dc17d875d0d2108de10c83d722de359c96583db0d4248520bfc12505f61d742df86910e8605fc3af41b38e8631f43af812505f616fc3ae869102ff23e445e93cf08d6233c1eb90b70d8609cc75492aa827306cc3ae83a3024a05fc09c82450e861d7c481886b11f220e46b38f110af60b544f38a6d165604342fd9037177d04e62c087430ebe24043d888f9119e20e445e859d0c264acc9e7927b08d618c42cd8b4703ae412c09192cb0b8e04e40dccabb0bce2a3a09cc04702ae0574477813906de0dac037893d11da132422687a91f8a078c3d1417f8e861d7c47c8839037205fc57041b98e861d7c47c883920ca3f3c8758aa902562c820d9c1250e861d7c481886b11f220e43ae83a3037206ec11b81b3048b492c5a141b38d921604248875d1f8e43ac10081230d42504c33880811ace10743b881b305de44543ab8245057621149c48ed129f908de24887430ebe23e441c88bd0eba0e8c9e7927b08d618c41008b4703ae11bc35081b30cf6056c0e294bd1b89071625f84c31fb23f742578574837716fc09241b98e861d7c47c8839117a04942df81b915722b84192861310c64f3a0dcc58109221d0c3af88f9107222f43ae83a302fe4f3c93d846b040206e433d87570d9211bca5086a103760f8409b8081005a04641228b230cae16f40e1c603239106ee5c189cd188506e647c88bd24f60804248875d074606ce09f869082ff30fc4f38b7c827f0c443618926824b1724344812513c604948f1813f02fe04942e486b916761d7c47c88bd24f6240c43588ff0f5e233c90181b3195a3a7408a841d05324aac277881524a906ce1eb829716761d7c47c88bd279e11ac93d8047040212ec481886b12021ec446788ff1d3a247c364841d082e048c17782cb23ea192c13986cd25562454277815d102a2b1209fc17f024a172425d86b916761d7c481886b12021ec447f88cb11f220e40d98c2b16b227a45618c83193a06f4333812b2222127c20e815d069e055c1658039027e167a0d9c17f024a172435c8b3b036e06cc90141b7966a179c61441b383ae1d7c47c88bd279e11ac93d80470402233c95986130eba0e8c25d890310d620e41028f1b083a43dc26c84e709da23b47ec8a691e6a3714195849d1fd905fe0928159969e179c63b41278c2e4072092c5c90d12172435c8b3b0ebe24043d88125024e05fc1bb81c30ebe23fc465849f12d212ec48087b111ee229447c88cf117a49ec9e792b3008e11ac0d981bb0ebe23fc465849f12d224043d8815902464bc47f241b383722a520bfc127036604942e486b916761d7c48087b102fe06dc0e1c481173506de59d875f11fe232c24f8969097624043d888f710861ebc47c88cf107222f493d93cf25660804023846b0c6206dc0e285e7155e045436a41b7836e070c09192f12095071654681150d1a2a920bfc75f11fe1ebc0bf85e7180204543468d1e82ff2c9408a868d1741049e8d38d8b0d722cec0d9812713c22674092875f11f222f47148f1102fe08dc091811108d64bc45f1417fa2d205fa0d9c1c50d7217240928359036648ea0e2c75d0d721724092835903660e8c59d875f11fe232c4b484bb11f2233c41c88bd24f64f3c95980470c62071424f81d71d1a139c2768fdd1b8a53a40a18f28838b1ae459d875f11f220e445e93cf0c622cf42f38c4883670bd41bb8c7d04320f5c25d8b3b0ebe23e446788bd24f64f3c959846b008e06cc54a81bb8bce2b7a0d9c75f11fe232c24f896912021ec447b88a5037215a40acc1410cbe05640d981bb0b3d06e60a08b7b25fe2de497881230cbe05640e281b90b3d0dde5bb85e719bd0bd659d861905ea15ec3af89010f62138c1bb42f596761d7c47f88cb093e08644b484bb120621ac48087b111ee210c47c88cf10a222f493d93cf256611ac02381c305ea179c2f285e90d922b344cb827324b21b563468b0685eb08643468aa51b5e28f413982ef23e9070e71282f5036f050432f8159036e070c2cf449f8c2e1b5424f86508c33086425d8b3b0c320f5c3af88ff119625a414b890310d624043d888f9119e214445e927b279e11ac02389550bce179448f8aef0bd2048c36481bd196605744cb841d04e6496448a49558ebe23e445e927b279e011c47f88cb120621ac48087b115322e644958f1116ce0044091815712aa05724b4c6170dae25a24aac61727b610741f1836f122a1b34329435986b226744aa8b81139a2b924aac359133a193c57a81230d722cec3af88f9107237e47bd820b024a18443ae83a30b9212ec481886b11ee075c7148417203a138c26c84e709da0f941f1857925e23f647ee8dc514a6127ca7443598b921ae459d875f11ee2294093835915ca38a4679865f25fe138c09192f119d50d6635c85c90432049c1eb8b3b0ebe23dc45288431c523c440bf8359024608da1acc01106c62b4c509927125fe121c9788cbc846f197c2f38b0482ff2a8c4aa8b70824f2e7c2f38d1c824b1ae459d875f11ee210c47c8839117a0d64093812502fe3c1c5bf417f8ebe23e445e88cf12021ec4481886b046e05fc5dd85e71a8d05fe3af88f7108623e442888bd24f64f3c100846b02fe2f0c17ac12300224bc47f74237980633845ce8af31a4606f493d810d05e9049e59d875f11ee)) (q (ReplayFast.packedGroup 6 0x9dc2dc87ab026613e417d8e3506aa49da27cc4ad132d046e48d811b05f6088434842fb9f9a1a4208dc39b275e0f4c13b81130b02046c4cb84f90a0211a428182fb2189265e27c91cb066e0cd41d5497b85d2247c125495d8b323dfc1b149498cae3ce2494c6232395228e35d85268227171408983d31145239e4738de087eb05447b242b5851e0a4c06280d301ae0fd2151c2b522e5044e1e9896f0b8a1d7420881130545247e3f4843a8753426c1d448eda9d2167c06e8e8891cf403c260901291930b9c14646af8d5e1ac404983848ff703740728e608fef198440c47e9818a034c0ea474d9bd20ccc7954695806e00d4002443f81ca07421ced17111ce02921bcce2b123e51dc70242778b3211ec13b430d88060dc2127c1e114523d02089c955049e0e7421f83d30f2e1d2c1bc867d061a4ebc4b4890f217a0ff4908910f0e9a044c53f86cd0d2a1bfc92d90b1088a09b4130897b288d1a568178695164a09d45b346958d2a179c659469584ea179c60041138e96243c88783fd0cfa1e5c34a87e902821fdc37f87852162151c222826d1292044c2d281531c011fde82e902f093631b413a8be08fd33d9478c8f6d09361bfc3c2925b267e151c7b58a7b1ed217342ad8d328d2b19f436686950282480a34ac6cb0e96243c3cb8f510d2a3d9c92d892921da0c643f4474d87a61d2c1ce843f275e243c1ed867d12d20c34343824f06f21fec3a68613119223b45498a8d04ea1fdc1968a9091db0f4c3a5839d275e243c1fe90bd0cfa1e5c4ae86ff24b642c422288ed04c225ee09a85992176426c39b846892bb417424d912a91931b3458944f98e6e189431383a9972a0d7a127c39d087e1d2c1bc83d30cfa1a1c18693af121e0f6c88788c912d213e46438cb51a4a34ac602832d0c261d1c13a87f7075240ac127885289f313e40a08f511eca126c4ae44f998de329427c8be492d34c549b38fe692bb334c61048c995ee2b1456a8ab5162a0cb413a861709361fdc81586cb262a3f9a3fdcaf315562afc56486170d9a32123a6c74d15622c2c56788c90ff52556343815a926b2c240a08c9a925340847748444924f353c68f849b1a21247ea2d84bd1bfd2456049852291df0b8437f48eda9060d9490882b50e150a8e6c582a310c7436c6aa4845a1623ba2151c39d07a61d9c1518be314e214042c1840306ba0d7c0998e348ffb165439d47e99eda3da43818f588f53299480493d0842f408c3b04053927e447c24486c5291a3cec0298019042e029406380f70a1643423d1ca7112f51d36587802516151b7e19c850120111b56955935f089614e49fe46b98e7e1d04670465f8b624bc22b4c7550ad1192e10082a48c7b0bac3c4463196ae17946444619840224fa114c93f0912085c11480188bd3179c5a442c18122023416045738d860244046920b057d15a63c9878a893f1ccc5068ffd0f110f962c58b2b0bca302a1bacb93177d050e1f2814306e912761ee8f1702f64d521b7c30b0e410dae5c1802516fd0a0e19f82830792391c3ee427788060d7a113caeb1519071666b8b9882ff089c7e6415988d611ba09cc1bf17e104960de8bb6802f005c4f1817f2126005c09c81590eca240c4358ecf024a32b40869254824b05fc09c8017024a05643b288f9120622f44678ecf10d6478c65686c1279e49ec2c0841d08d60a642cd92ab026a13bc29385210ae602920bfc139002e075c092875d07461d9448089030f6221ac0bf8ecf0d0a1a2433b8cad23ee1224a1786c51fae048c2fb949d1fb2056425f810d02ba2b120bfd1e3195a39540db4139824a04e40bf8df7043216043f4848f08fe18f484d8f7282ff05fc09c82fb06d505fe3b28017024a04e434288f9119e22f485b827309221b0c8f193cf1e8a4aaa09cc1250922005c0eb875d07461d9447c8903117a20e44358277027205fc33b815923c63a7436486a10b7e4f3c20e815b05de071416194011b8905fe3ae81250922005c3b288f9117a20e413b8139120621ac1d1836b02fe1b1c2488e9d0b7e1074177892686d71d741f0812484ef080410e927b16b230ac8148ac283670b2c3a64017802e06cc13b836b0e861d7c481886b1c520dbc08687b2889b179c60b436b86d608647e681b3024a0dac17d875d07c316fc348436f9aa6179c5e3436b824a124413b801703661d0c3af890310d623e441c875d074626747e382011c52107420b82ef07b616fc1b586c70cee249a1b5c75d0d221d5c5f185fb0dbe38621acc4490ff90bd686e8f728367005c13b8e291e2206cc5b885e7198d06ce4ae81b284ef005c6c541b383661d0c00b875f11f220e4092899d21d6048ca1789e0836728c409284910e86005c3af88f910721d744ce8fc7040204e633d8138802f005c8498017024a19dc3a1875f11f220e42df8e2f20962ed4875417f9fca04fe2df8e2e82730e8c346813e802f049409c82fb02fe06cc00b85bf1c5e29b20ddc5e7163d005e3a1903308d616042cd81330b7e4eec023907b11f2233c9598613117a16740ad87531c5e185400b8fef079e0ccc9ae81bb02e6034c06a8a7d081208de37f92a8802f41ec47b884311f221443a1832d1e2e461c13b890b1252005a0ddc7530666430c49a41b385f604942df8c7d0e861d7c47c88bd11fe232c3d793cf0366491c0ad81bb16fe2d745c141bb9e0e) (q (ReplayFast.packedGroup 6 0x5660e2867b0d5e15b419881c502b2217413d8029005618b49e8427b8eb61b0419886f30f263a54885813f1c4e490476e80d906163b1c29292a1101a027c23d803320f209ea42ec1c50b931a342e44597826a04cc2cb43c387864702284c0330a1223aa357c1c50d6e15b43aa86f30dce1e4c92886e1081a1abc7638f0c8d5f1abc0e247cf826a04cc5b8456d951e01fc00b81c50dce1adc3c9885d1e1a087c10992511d4a3c7c920856d06b61d4c3e7859b13b61434929485d838a01fc00b86af8d6e1e4c3738159214628ec1b0813502661abc6ee868d10ba497438e859927d5217639091cf04e11e8e07e82708cd3261c02f456d8f261b9c2b6866900be1cbc3708ed70f0d19a69b190d701a6181442e4375870a00cc7dc88c8838b07141988159171e0dd222ec73b0b36117431645978ede260431680330e76165ca5043e5838e2c921bac1c5066205641ba8b6721450dd60e28755066201fc3348a210402084c10f8a510f463c7c39d860f21ba3e8c8aa9411171a0dd40a583e50ec9294e74980190e76437453e4a518b06361c5288fa311b129465388d8725e243748aa4a21838a1d540ac83310cd24b945108029005618b43fe4a2182b2071420dd2e5026a28843aa833113022e5411f841a93031dbc23d8fb914a5121e03f8583090e141446c865e8cd32bac5c082010cd21e8e3d1901f130217945284669838a2bac5c0821f042605643aa83310eba2dc478f81330e76166c2d885bf0cd12bae5c0821f038a1d540ac83310eba01fc2438aeb0266197a5c0c1c502b20cc49728a21026a04cc3b78b710122024c359860f0f461d9447c88bd0c6611aca504b718eaa0e1439d8389047e3c7a575ca7115d52d9e3aa8405293526be30789ae96af10dc8828eea923711ac2aa90cc87871cd4a4f427d9e2e246c83941c580fe005c13e81c50dea3f541e1892913f30e2c20141c580fe005c3ae827d13f20f840e249f980fe1d7400b827d121227e254ec9db0f11121e6b485fb08ce04fc90891d28737160c1cd8a710ea2188c6c38335172a4bc424385c482b301fc1c8801702b2494435b87930dce1d7413e8b5716461d4c3e78581153a0af44ed86711efe05d409086ae96af3bbc591c68d0b892a762c08351026604d454e415987222a3c0ac4a9d870a3dca547c07f04fa005a0acc39100fe05646b382d523c63c4463e415980fe0e4400b875d02b20f0c0e289f99102166432f41c596761d8c481886b11ee210c47f87af1fca3fbc4fc85e70bca071457c8e25191127e64fc85e3164e22fc5d649f9838a2d5c7128a9c82b3005c35d85bf0b024a747bf87651d5a3dcc47c860f0c5622f45ca81590c650f0e35d87510dea0c747c389f884fb0f3c8bf8333151e0f3c13e83db29060f0c145839d879e37a409a839d17292a3e19983cf04fa0f6c1e283c305162a3c1328010951f0f3c08b86bb026a2a3a1cec6bb073923ee3b9838a84fb01fc13e8b2316ce049420b886711f641ec92a4b67a7b62d9c5ab8cad0bca4af4644890923092d9e9ed874326aa4af4592c1bd16512c8e6db8743163e4af492f8aa4963f2abc2f38a8c84fb0f3c1998b1f07860a2c1e286bb164605bc13e8a8f873a2a3a591c07f1fc92c7e03f83cf1fca24b43be91d6962b071c0de8bb8962311ac4404b0b97de2adc8778c0696132c446518ccf21de349a48dc27302be23c222ac91b08aa071c5dc4af595ca07f48438ad90fb92bae1c28d8695cb0f2456287dc88ab2ba448d8b848167360405984c308a915be360856f0ab12b66069828f15892b4e32f90c49593179c6ab4ac5878606a41e44abba5f248243564ab98d7a3e32559c09502a235b2556c6c905290f4e1e98b1888f311e45534a9982de4312547cde9172a4602515d4a1145529f68aa836094f7013c0404a698426087c00c4a5381724a82515ce930b351c3e38789e304e1286e6678275183d284e3b785290a4e422c07e913a941b3dc429349e3901a1c8e8e785288e1f497419081030a510bae6cb8f2c85c33fac7f884bf1ba10a8e17082a305d609c2328c6110ca24c1c31a44a98c521c8c25442e185c20c82386c70f0e1926be35d88c9a4ae23243564947935e09d450d491b837e06f467b473d802e431223ccb0903822ba21e9cca9028234ba186c47b06190ea655385e716110e7623d8ad90ee10e6e017891a856b3d1c57142a386423c920f6cd2d0282329a03fd3af07a60e6c03f8213043e0ea41cd82a307a61ccc1af87510e7a1e5403f8219128e084c15a81ed043e0884089868f08f21a343ca839d0a020804273852309de43144f18be31dd64eec74c49e397c64eec1ba42a3873601fc109821f275e0f4c1d4807f2826044c1cd83d3275e243c1ff83fd043e08641aa8fb90545251e3ca894688ef179460742a388ee0a8a4f0c6290951246e28489b089f7067c7d744a98a06495a151c14b0ad60a8c2914365a2e210ea03fc39b07a60d9485d87330e6e0cd49d7891b1d76044c03f8739223612a423b84fb08d125ee28090c49237044c1cd90bb0fb60cd448d82710cfe25ea4cbc5e31559246e1cd83d306ca04d418c839b21761cdc3998739275e0f4c089909b090e446c254911d08d118362ad860c823737547b041138226170408d42fb811a024c05f80cb192d09de35d929d0709046e08d891b022616041cd83d3275e) (ReplayFast.packedGroup 6 0x4964c3865f130e160c059875102961b945388133026a49b4092414b930e0e6c05941258166216c3a88da90e76084c12040c982b203241a88ad2819302cc4c385010b06197c538926a8167052c2e080b302960e7c06490a304260ccc3f79483073a0a0a059c14b073e0324a4190a3043e084c19987ef079e37a4343807f26761a2c34787910e9625a40ad826104ce05fc863883f256a045c1b891551f722b942c7874d0bb2183c3c28333079e520c57285d90bd6428c10081d7016604945738ce3170631ec67a814128bd049609286351176230c43088b703f21834714892b0bce0daa0fcccf3044a1b34678412583ae359c67d8cf90d9a0b82059c1d706660f3ca418ae50bb217ac851820103f218d446188c5117a22dc43588e1016608ec2f38aa517422d7c092814105d508ee0eb8b07124e04947ec40b383ae415411d860d016508ee71486cd1e8d02ce059810d0aaa305c21b8c1483f3075c6b382eb05c208ec0fc85e7234e1b345dd423b99422c3c0a08d2483f32ec46a48b010476304a0bfc14b01921e441e791d6819305fc06481f90507052c3a783310cde0e7c3438389047e165c128839283f3052c064874f0d1605fc1cf90f90ede1a3c94e8a208193052c3a587910d1e1a2c0bf868700fe52dc0648283026604d42cc859503f2084c1aa8e3514a63ee44fc8459014a25cc29141f982fe052c3a5807f073e032414181f90ede04d43c894b70d1e1a2c1ae8335080614044fc845901020a8a0fcc14b073e1654343868f0b3204d43c894b70e961a2c03f877113c60d6c1a985970e7626040fc80b10e1e09c471180c508c62d42064c74b0f2203246b888108507052c1cf868712463a4c22e417f82960e7c347817f0d160cc435d929d0f9e052c0bf839f06621d3c97282510711089666f8cf10e8a19420f6d2430bce178c5d6417f82961e44a5b814b0f22475c0a5874b0d7605fc39c873706a64464049892282ff052c347868b0d764a740a5874b0d1e1a2c0bf8133026a165413b873a82ff052c1cf868f00fe075c3a587910d161aec3438a2b1d260d841af846b0402084c13382dd288e4b5c0bf90d712b105fe0ad87f30d9605fc5708ae3157a2b6c3a3865082ff15ec31d88bb117a45744708db7163e09f497a8ad4829705fc0a583911b1d052e0bf83cf248e052c849817f06660f3c6f481ed04321a8400882250ea616fc2c091631ee60a0c572862d04fe49dc0e18e18844b24241438ae483db052c3a9909302fe0ccc1e785bf0b023dcc0f682f526ba458c57a81730022084c56c41ed82b22424862414b8296261c0bf83cf04321a842d88333044a0f3c84085c503da1024203877d1ec613f44bf41ed8d9237a46ce8f4f240e09fc2b59478829701fc0ac814b129a05fc2d88221024607b41ed83a9061a2c5420b886710d21fc43d7815707a6218c1b785e7022a2f121b7c9351a4107b60ac817f0b620884091814b10c6367413983a9162a0c3447d81ed02190c3659985e7183507b64328867119e1fc492c81ed02ad052e0bf83cf0666475c2d8822102960a1c50c8ae4844337a4534801082970f3c8eb8333026a0e740a5828b0a0a2b920bfc17f04421e4c360830d04320f5c98190b706221ccc39b833514721a8c16143638d821e4c37392511d8e0dba186c221061a1d4c3608793248204fc2c08363026604d41a989811ee60dd42cc80b086c708843c9830d0ea604fc16e817f0d0a16041b1841b08bb11741b0441ba75e248a1b1c75324a228ec1af430d9646088211bc49b1ec908860bf822121c24c0c19a81590d92454c4bd8b94835f03640e1840d035d08861868221042608dc3aa833102fe261c2438a50861b056411b817f14b2106a11bc23702b22a7211bc07f0d5d05fe4758a31061a1d4c0bf8987121217e42c48d690bf636cc0d480d3046d0c36475817f00fe05641c8856d061a1b248a983d704323dfc1b190c50b062364282894d075223242f38d511a42332c64d8d550d9a38944e1884882ff05fc475c15911d62a7609f90c486eb4944315837491d72c8c03f83910d5f05642e284810ada431444086af129a23ac58a88c903ca179c6aa86cd1aa12a3e00f80a494fb02fc0404a5391b23e8c39d465189361942510c33125ca084c110821f14a51176109845c86171e4c373830b0dc1286e50d8d5e93f33f9c8f287f293b71d541c3498782b2431222cc0c3018e11621afc35f0ede0d8410f821326063a4c090837485eb163417a48fb95922f2a31ec24b05d218f2475cbe71616306a464cb6117462dcc8778bb890bb0f745f7434180220d0483c4773881e20fa357cad716322adc5638ae923362c5a186c30d19f91ab639787730d591a8e37387930e421444356456d99aa2c646808ca91a5e43bc6ab43378d462a72186cb091a990b760ba81a903561e2a0acc07f02b219bc10c83d7002e1af48a982dd0dea15b44fc835c85bb0b743ae86af0d2205641eb82190ada0d7419b833500fe19bc00b86bd22a60eac18685031cc51abe51881588adb056403f866f002e1af41eb915304324f1c7bf8225070a1abc1298f5b0ad91abe0ac807f0cde005c35e91531efe089410c8ab9050a15b61eb9081278e3dfc1c2803311f6531a185d2490f0d0b760bf815881633cec02880b1014a14840638f0282b3424c0ac427b80720b720e2cec11d7d)))) (q (q (ReplayFast.packedGroup 6 0x36c459641b7836e050c06487430546005c3b0864f11f204ac4288319042612742f28aca86331d0c3b088f910a2193c09186bb0b8e141445a8369093a179c662941d06310da62f38cab148a33c20dbc14301921d0c15180170d261d847bd88f911ee214442181b704263fbc1ee94cb20e6291446987ac84270a8c7f241b78e861d8447c88510d76141445a81b704fa2dbc5888110836f2d8c5228b7e828703243a182a300fe1d8400b8143036e412c47f87af11f222f435d8505116a457c0f4846b1b623bb20f4c5050d7643349e494a10aaa03dc38286cb226a29dc35885fd042506de0a180c90e860a8c03f8761120621ac47f87af002e2ce48258b490d7614142c888b51636106483a891b0221050e15180c9002e050c3a1876111f221440db85e5186230ec1ee89631e2d06de3a1876111f221442f38c3304fa30f20a1c0c90e860a8c00b8b39166e1d8447c885104fa412a064c2a3036e395400b80c90286247410081e906c617945ee43638d760f4414386e9014602844f0808d20c63d24562926f02fe13fc35841e99caa0a8c00b85911959050e1518017163a164424340c9890e0a8c0db80c9002e1aec28288b50bce31a45228c9481932d3424382a3002e1aec28288b5148a2d6a03fc2a3002e01fc3c980c907a20a1c1ad92530812101c27f836281930a8c00b836900fe0a5c34983b306e22cec06484030ec223e441c841b06de0c9487585e70ec223dc42188f910a2178c5b48b9720e63c5ca65814303d2042c1f4436f8546005c1b483711676100c3b088f70bce2d345a98b5516b615e41b7441b8546005c1b48fe488072cec151943f1fca1d8487f88f911ee214420d8441093a32e46598403198911065d28bb308062e6220dcc69192a46a41b7c6110aed0326151801706d201fc1d9837116760dbc3b088f90bce03221d9c49122fd0dbe6278c29168230f4619874302c21d848728f1686db1ba420d80a320c50dae3088e4080ff0a8c00b86bb0f260da48eb83d906de0dac15e807f06da1d8203fc2a3002e0ecc15e88f70546005c1b4857f0bce01fa15ec7930dce1f4c74a82bd080e0d8a1d9cb1b0bce2f3a1b5c2a3002e0da41b5436f8f2601cc1b8884d06de24a21b5ce5520950da637383690ef61cd4397836b0dc10db62808c2686ab1e5484042a380220a8a17cd0cd279215c489742a3948e0be4349835507660f3471e82a31caa0db43a0874317b50db61aa83b3079a0be43498e3d05461d7472a903309f211ac1b643b386aa39541d9874319590ece17c83551caa368c0ddc1bb17d50d5617c86930eba0d541e68e3d0546309c819846b20960db67ba821f07ee0f343ca85831c7617540b792f10bfa17141b680510a4615c40ea91f3076611021aac3550e8606da1aac2f906aa1d84819904b11f211ac2c188cf0b364aac27788d886ab15b42f38355179d15b659b8275163514063a087430ada2f6a226c68d02b50be6523858f05f23954226850085f339543ca86bb27ae13e448485050b1222d44608b3b05f1163e4ce86bb0f2a4f5c2c78c270ec223e445e85892095163e484904a81932cdc59a8b3f168a2cf419680c88b13160c2828881136211ac01689af0c6515fe60a8bdf1802100c604456d84122492280c99d1caa2cba243c6310bce121a27cc4ab0bc6179459444ab9812179c593449f9832179c59844878bc62d52241c057243e04da1fec79308b90cfe19f83fc88cf12441ec4463848e18b222ec6b7271511663aa86f5048e19fc10c44258eaa442220dd2b92036083220ccb4518c62f4c7618c58880718446e94319a5e232e2184c31906124ebc06c43fd8c56262a1ebc1fb093d0926313824887a7188c75743cf8ed61ab218fc799063d0f1e6c391da876710941e343aba82647a21cfc02109050e76008920c87370b64716439381da46221c8c4111e8d0dd620c8fb486e31adc377436f877625da1b5c95f12590d860c786fc85c7039c1714337916a0cdc35a435fa73e367c3aa83fb0f2a15fc98583391f6a09fc6f38a0f076650821aec18d0c090d6e1438a331b790d5613a8c3286a34e9ca244341859a1e9a19ad06d1f710c3e300830e866708fc4c542498676092217ec3fb0eaa243a176c5fb25a50bae07d82c285c31b1c16142a387ee1d4c9698d990bf63792144c3d1050e1e72142cf85249d0a0e165841305f90986142879c83f3116c0fc40d38eaa034c206883e84831034687423b818647e2112d2f927f21ac2110c7350ea6364c3c7421f8afa3a6a10cc6230dd9084e14480d883f3427c93c417f8df21bdc06c41058ea21bd40398789020a3b5a0acd3891471052e3ca83fd297104d648487530b1217ec7c4878b05da1bfc76285bc82671cdc78a41058dea188c08241258246014a082c4ab0a96275c77c40c98af24dc2029d2ef00a502ce3ca8105088101fe59485e3164d0046059867d130e03246b480c900fe0ccc05987511bd205bc0928010819302cc03f8de90666032409a81331b521654835401180fe004410f82131bd202cc3a686250681032603f85b1044101fe06485c100fd049609a883a80ff032403f8125130e119c2fd938f01661d5c27c8e18824b02cc06489870b124e3c0928351178249aa092c0c9130e4bc403f938f08ce09944ae40c9816619f4064898714e2049410c83d726064f1c19a85010755) (q (ReplayFast.packedGroup 6 0x15c629d8f428a7b03f46f080f71ce200d408080db12be260c9e1853d127a01da29ec983201e14f44c090150206401c16680fd1bc2018407b8e71010a04047dd80db0f6e15c445c818f1f31260e4c090150206401c16680fd1bc2018407b8e71006a04047dd85b509a625fc84e90110a723af47cc8571249d26060819007059a03f46f080f71ce200d404281011f76036c29f8195232625fe07e81011279195e6f085bb927a26e22b8c7b70206401c16680fd1bc2018407b8e71010a04047dd80db0ae225dc45c4571820603dc73881011f7625fc3dc87c5018e02fc29e8539201e404422f85d70ae2362411d92f9215e3b342dd8657288638d24bfc7b90f8a401c4bdce1d1fe5257e0808fbb12be25de0c88f4292bf257c807853d0206401c07e8de100c203dc73881011f76392c3dd815512e7166476649639b123b324afc103200e0b3407e8de101ee39c401a808502023eec06d8dbf202a24f429f8195232525766f0901311ce130c931900c92b31e443a58fe724921e221c8cd910c163b4a0edc51d03b50ad61c882b490671a1c344883328ad251e42789bb22e914260b7850890af215c373831e87af0f348ff41f58f3207d41eb838c928b2f142f38d50927715146224935987a317417b8bce8ce71fa412541c5956619cc0e2492d803e27ea493c26d1c12193412a8de0924b1a4c27a49239f7a1d344918fbd08f9248e7de89110e9a3ecc2468fbd0e9a3ecc00f80310f51246e0199009287124461e683392202277242fc2d90a7e217c9f4490f8ea63c02483cb57133923d630e92dc91d7443439d42898d8e1874144814c86b70f441ad883e8a8322dc2a08d0491b306f476448d3802e452c6d748c98c3a3ec2461c8f3128922de317815a90e3452420291d490b7006c53e48499ade39ec2608e7e840f042410347f18d2a01da3f7c067011614d48a347e3859238321c8c983072233fa3e7c5e715491eb648e90828f4f380c70385cd1b691e760f7801104551dee36689c283930f442c8861d03920a1c75b89e11e92418c96c8e4720fa50f23a7c2090e9d16f638285bd0d2d1d3e0088c2e8d4f1244161871920411a9607090268cdf14b44834597897a23d21dec3bd2661163e43687a48a7744b443c85a50a7647842ab458d807601dc77d80e51f7d14760d281a71e1d13de4958aee84331bd410c4477896e12d4063912688cb19bc25a42dd80c2019c700412182420ae633e85c48243056c09082dd05710eb62b6827085bb1d542e282dd12d2015c025805904e20de41c4c71514810ae609085c50b2e1d546b5867105710b762fb82b9a0120e22090c121047f1a2c2e2417fa62a4d9c3c341218a3a091c2e2825104aa096c4b4815b0f221d3c121823f0e9a35ac09085990b2a0de43bd908b0b1a4e1c368837f1fce1cec0bf86a70571048612385c503ae094412d8d8f0f220a5c3a78243047e11dc235848b0b2640243bd873b0c1e048423282a30d4a13dc2c792df01b20f6c4ac815f014209cc16e8d670c6622ec8ae83ad0e8f2a4c2f38acc85bb37141428e6082431e443a782dd0916164c01990090241167e0ce859e88ef11dc3a3451d848e090c11f874d04b60944348896902b61e443ce87391e3e16542c989db06f20174202851d24fd1e766b587910e9e1dec8eb83d9080a524c820477b907e18b449d474d870e1a242a083868e8f017400c45418d0e17121c3c38705fb0e541fd838304aa0e541fd939f0706090c17e876f17fe10ec0d38f231e5e15621c3c39507f60e0c12a83950eaa0fec9cf8383048635e45ff84b702b610ec84b81a71e46371c1bc8541070e359402c86708e1f403c29d90148dfb251c544447d842218742138eb708f91be63ad8e428a030cf428046ef92622824a1985208a4b1d7c47f87af16ad11667638524866f091c22c86f522861dac9e9854f066d1236254803321be12340a646ed8c3a1dea374c25508111b96115891120851ad676393ea8d5f0f448a646ad87aa0bf2351cec70fc6148a339c0051d820a7c76c466f8bee38da328c16118a918ee0d3854125d518c63b5876f088918965ff8605273d084619d821089ef160c96f85ff23b213da306c6111afd16f62aa84ef23dd165e3a78d8c8b1f1a3c3a7868b0b1a1664245847b20120e2412d89168b1b1a9486693c901ee424219bc2470eaa11648a186f50cfe1af484e8305066d0d36308834c8b133cbc15f457f86724ae2204c755081115de19c8405257108461088fd08adb015c115433386720cca2b5c871019914062c6812089f7024404682be88ef028c00c445d881a3b1a220c4ef08d64bda20dc9e108f6140c158852688331e4c373845d0dc21e1c0d68ec6881310146d34403857607d4138407da33e01f21f4c22b03de48621eec50300650dc68c18a1486df422c8ad436989b219ca151c58303d1089e78f8434842716c429141e98bfa52aa0dbc1b709f63c620dbc19703363daa0a1c0d90ad64a9a064c38b266e0a2c019407f80220a8c00b807f0192050c0db82130e861d843278e551ef604ac100836306d2089c47f87af11f222f435d850503d222d42358db10bce30521b4c2a3002e06dc0a180c91ef608041b1864f0246395403f8213135611dc18cd4130b0619c416b42138e861d8472a8f7b11f223fc10088bd0f5e0d8c59884f90d7614140f488b508d6) (ReplayFast.packedGroup 6 0x3f04032c06520160ac63c290168047000c06385b509b21fdc98a4003818e000c011900f09b2093412b84b7060a4292126c4d90b7216cc126423da53e40b41814023a02a008c80880c3018a031c05b90130c123eec7978e7101f2378407f90070a6208f414b829f05363fcc8028e31256a405c34982cd0e0638fc90d889c847b030c06280c7016e404c3048fbb1e5e39c407c8de101df04041b888d6804702dc80986091f7603fc80380c3018a031c7978e7101f237842988101089e008c46b87c70f86451443684850bda13ca011c101018a0a5c14f829b1fe6401495a869309ea13444474003a02a000c80780231ce203bc7dd80f90ca903be0428067016e404c298810101b60ac407780b7202614c4080823d1bc203ec80382cb058e402c80286dd1132225c8a287c5094a404429e8484894b036c06286a91c3a3fcc0f792b509720a5c1df84b3013908f605b90130a62040406d823d072701bc0d881010b7503be80b80ef200e03ec6f080ff1f76019c08080b720260e4c2528905113216ee3dd85ba894b02dc80985310202036c369823d020245142528f4287273eec04280b7202614c408080db056300348de40ef810a019c05b90130a62040406d82cd01de225445c827b833e3d0a011c003201e019c80a8101016e404c07a80f3200e3eec0119011011609ec80b82cd0e060e4a13dc0f11bc202dc809901502020ac413d900c856314c48b6427ba022022c0798fbb032a03d480380f11bc2019c05b90130202031c062827b200a0b1c70f83930c921c0437f923909c6056a13dc055202203c405b90130cae09ec15886430f3909ee6f0827b1fe5195e22780b7202614c408087b710f2128429ec5a51e85008e01187c1113e040405b90130a621a92011c0f11bc202dc32b9012800702dc80990150a62000c01190110a7a39c40788de10dba22643dd86578a2a196a29ed015016e404c298853d0f9a227c36e453da02a000c011901108be02fc29e8de101f603e48038fbb059a0b1c80b90050d5242fc70e8d891fe63b3451281ef1aed13463dd8a14896705f47cc4023816e404c29881010dba226444b87bb111a1f14011900701ea03fc07d86571ce1008e08080b720260b2c16682c72016405c80288011ce238747f981ef0046403402d8a151bc203e425989631f75008e3d285c70b9a008c7cc44b3818e02fc22b84d1006612cc8578665288520060788de1202e02dc80980bd0cb702ec8064003816e404c80a85310cb639c407880f30dba37847dd80b72026040406d893d00051b7608080b720261a9606d85628007018444c88950f76003400180768cb702dc80990150a62040406d80851e86018c0cf908e8cab378429ec035016e404c29881011ce50e6e76688092021040608084bb016e404c063839b04ae19742ce85b512ba405407d80f101f2401c7388fbb0a261f0c45680ac8737040405b901301b6031c80b853d202a1954806926308ae4a7c32489490cc216747a18063033e196c1cd900701ea03fc7388fbb127a18244b9818510025312267c0c3018a02fc83190091b050e6e06180c5017e0e6c738805520c640246c192a8873702dc80990170e060b3480a819f00c614cc06d808527ca0e6c455900b0dba1a4c7fe84cf2009196e05b90130a66036c07d80f1200e39c416680852262144a32ac53d202a02dc809853301b6130c6f080fb01e203e48038e711f761c0c289860922f914f605b90130a66040425d80db018e36fc2e985b5201a404425884c3011600846f090ad01f603c47dd90071ce23d0c28982cd00c606448984101816e404c06d88e7201e03ec07880f900ce14bc25e90071ce23eec80680850a261f140809017059a041e4bb918a820303ec8038067016e404c29780f91f7603c473880850a261f0c7e0900b020e03ec80380f11ce202dc80980f91f76144c3e6889f0a5e036c30481950ace1c0408045139c3a099c7f94101816e404c2978067020240440788e71010a03e47dd80fb200e036c1338ff3007e0a7c28987c30135144e05b80db1f8222e480582c7200a1aa46ba85131ffa196c32a83c6820303c4738808501f23eec07d9007016e404c297806701b6031c062844f04ce3fcc01f8e1d053e1f0c8a0886d1f820b1c27a900b200a1a4c37f8ffd0b264a3a05bc0f701fa39c46f0897f249e14f480b80fd02023eec07b8e710206401c06d80c7018a1edc3dc87bb10da1f1405b84bb12be3cfc7668981202a1a94388865d0e2e4be437f844720221a4c29b84f48d4b3784030803527861c3c02c86a5200a25ec321879d052e026a4c0cde1006a26049e180591c3a026c7f982970536190c3ce9004930312ec4c1480982fa3e6408b8808820f1e1480a40b78a7a405c0808fbb12be041c2698981202202dc80a89838b6a095a4c0c1011f7614f480b895f020e134c93440b782023eec29e901712be036c081900701ee39c407e8de112fe3cfc76687bd100e1edc03080c3016e0b2c163900b200a26040e5817d1f32045c9b949818206401c4bf80fd1bc203dc73882f10509257e0ca8193202a051e3c2900a820f403c3de88070f6e44b44bf853d202e03f46f0806102023eec07b8e710206401c06d895f0a6a1c3c80889810b3a3d0c4fb81471f32041c70749818f0a15f48058f99082649824afc7b7010a3f048058785202a))) (q (ReplayFast.packedGroup 6 0x201c01181cf0132000401f8035001a3fcc6f0825f200e0bc404e402381363b3403c8fbb00ca030c0be8022813702dc8098007202a01e47dd86090a62040406d803d030a4f8404c4079800e405400180c70186031479780ff1ce2401c03c8ecd01de1fe404d829705360d648028f99033607ec14681810216483a04dc0ef0f8e030c06280c71e5e39c407c8de1006a036c04d40ef80f23b3406180c5018e3cbc73880f91bc204043dd89b9012f05447a1407980ca001c80a87d91f32066c001807903e2030c06280c71e5e39c404280f91bc200d407f9007016e404c00390150a62040450a88ed0f720b2c16387c5201640141dd828d052e235a03cc0c3018a031c7978e7101f2378401a80ff200e040406d8ff308a22852032c00700061ce42e385db016e404c00390150a62000c061811d214205c480583c1034240140328e7101e203d40798de1200e3eec53186090826201c49e843e80cb000c032811d018605c41e09005011242848058f37000e40540d080791bc203e47dd818503963b3203cc0b72026001c80a8531020200d4a744065816e404c00390150202036c0328e71010a03bc7dd80f901fe37848038061006a03ec7a1814713da3e641ac810f012e402c03c87c2828f13443fc410fa142000a07dc00704f64052077c0651ce202dc8098007202a14c408080db0c1206547a180ef201a03ec2f988af0fce53144b940fb800e4054063859d0b4a4a7c80740efa7c2385a032c0b72026001c80a80f31f76182407880db1e8624f40e688050f761292003c101016e051c0778fbb12ee001c80680fb1bc211fc2c687b70fea0ac47cc810f028e08ec0328e7101de3eec1588f9902f63b3402880030232001c80680fb08fe0c0c08080b71bc216343db886d202602fc2e387a52022117c84d81368563001c8068101016e03bc07d847f1bc216343db886d0006404c061811d02e6383c1584065800e403408080b701de03ec23f8de10b1a1edc4368fbb0006404c061817d00ca3e64808811d02e6171c3d240fb81de3eec00180c301e239c407d817d030a3e6476691d90397012c1f640fb800e403405b901301e239c407d90070202385c3e6889f145e405c3c280b7202603c47388007201a385c3e4880701f6401c0a380ef1f7625dc06d900b0876104c5bb81cb07063d0c0b3c141169d043e11d85c702ce043c7a1400781de3eec0038de101e239c418284e502023d0c2598a96860b06144b94065830a0c12003c0ef1f763d0c0c8806f08fe018400180b72026036c6df900f0a5e0e4c07a900706e21eec813900503f60194045808720223e6408e800680cb01bc0778fbb1b7e403c1c980f5200e01847a18191016e404c297847f06e21eec032806f01de3eec6df900f072603d480380b7202614bc23f80611f821edc252447f927a03be07c8de101de403423f84b989723d0a23fc0ef201a02fc06380c51f06401c0618f2f1ce203e46f0810113721ee43e280030e661ce406280bf2446387414b829b1fe640140f8805b073a0a3423f906281df02fc06380c51f06401c0618f2f1ce203e46f080030e661ce408080b72026036c2798f9901de384c9118181052e0a7c7668ff30232015c71a839d088e18bca3140ef818603140638f2f1ce203e46f080bf1f06401c0018f4302a23b34077829f21823fca279c0c3018a031c7978e71016e404c05f8f83200e03e46f0814706b2235c3e1886d047615f4158c5c705610d6600187370e661ce40628297053613ca158c7a52021051e1ac81470b6a403a0a3c2b1201a03c47388041016e404c2ce84df10f622343e2814686b31674158900d016e404c6f085b5201e00ec1ac42b1816e404c158852f1b7e403a279d129200912966f0837182024662158c59d000602dc80980c306e216d48078f4309660ac46f08e4f21521292158c4b3201e040406d80fb01f2401c7dd8191001e0b3415844b389e603e42598fba89e7378425cc15112e512964fb93351f310dc680580bf018e03141b88fbb1f06401c16584a51ce203e46f08035010a040406d859f1e850dc6805859d0202036c0c983711bc203ec80382cb0b6a403c7a1800f0967053c4b94371816e0dc480944a5816e404c07880f31bc23eec1b8c5b506e2403a1cdc52d20210c164048ecc828f03c473880f91f76362476680db018602641cd817d0b8e008e3ee8f988007000c011900f060a39c425280b7202603ec8038101028e405c51788970f8a144a0a3c067016e404c297814701f23eec07d9007010a3f043e1851288e722dc23944a5860a39c4011900f1bc202dc809852f0202036c50a80350f721f043e2889f0132179c2b143939ce2378405b90130a5e040406d83931132158c05b860b20250e6e06d80c31b1202644c9839a860b040407880f31bc23eec49e9199016e404c011900f0a5e040406d87b70f82227c182856486e3167446d8f42860b000c01180f101e624f4181900d1f7603d480380b72026403c297806702021c0c80b84e3028e0f6c2098fc10876287a181c0f31f7603d480380f11bc202dc809900f0a5e019c08080db018e031401d929100ee19243db87c10f7621b444f83030e021c0c80b87850dfe402c349819328e2538c80286a920210c0e05b901310f2137c2ce80f31f7603d4803852f00ce040406d8913202215f47cc8087031e) (q (ReplayFast.packedGroup 6 0x137c80785b50132405203ec03f246639c201fc013000e11bc01f4079a78601f201fc013000e3b3400080791f32060401e803f01c612ec84e93c281c7000400380131d9a01e47cc8181007a00fc6f0900d008a043a01fc4e9007d01e604280071d9a000c7a181090ac240540cf80790b4e0b14a7d900f0e1e169443e80dd01c23784136900680f33d0c2b09015033e001c766810900c60214009900d008a000c000901301c6042c298900f0a92427475884bb09b60b148838078821712f4297809d8aae16943f688832479004e0038ecd000614547388013013a403c2869013007a038c0c281811f763e6484a8de111ce1fc43db8f430a76158480a403d807a042c0be403d9bc2001c766901301c600f4001922e82fb404c0038ecd007a000c8068e170f8e1f7c0978147800e3b340848f42821f000c03e410b800204c204ec4cd213902660038ecd000616747ae8f42806b37847f98003092a401a009c4e30b3a001c7668003002600d42e990151e86067ca4087e521521f143de89b91bc2425404c4013813a004c0878de080271674807810b01c6000c0038ecd007a01dc3e0889f0a5e1edc43c84a100263d0c0018e4f215214bc04980071d9a000446d8f0b0aae3eec80590150bea3c8416f9017236e401a087c00114f5042e2aa80010262239a01ac4bb0ba612ec0009015021629ec01a410b897642742ce85490a1a14548098e7101c614c47a18101810a001c7668003000204240cf887d29020b143f28eb10f8a02666c48fba806b378425d909d0b3a001c766803700063e642868515202639c40718f43030200d404c40ff800e3b340c2803d00063d0c08491a3000e3b343e38d8881f7001c76694c51e661f92079c0071d9a143428880cd201a39c43e387c90fce201c07f8f9901e603eca1640ff800e3b34001810b1c66178c1b040f3800e3b3407981ab0bae1b4407dc59d298a3d0a079d00f000e3b340019015032a14f4a408f4281df001c0aa8ecc819b001c76685111b1239c205dcefb233e19ba05bc4d90ba502762869012813714541cd8562812f405c166900680fb26e406e919480f33784001807a80cb03b4001807c806b4a5c4fb40239bc2000c8d74015889e1fbc4de84f5058a1b4c34990170f0a283a006c4df008215aa003c007202616648068015001a13b46f0400d801a000c01d8efb0f7221cc06684d9201d005600390130b3240340068003000252f46f0803b1df61ee443988b708e9003600084bd0986403c00a8de0800f000c0008e9f0b323784806803b000e003480793c3019a21dc3e089b900ee39c40738439200d00362ca859909a6150c77486c103aa1fa40eb908d034606940898f7509ae23f46b59171215e49d479d89eb1405001e8068e9f1bc2000c0008fbb01ca003400393c30a8615d491387110e3a405c80382cd004616742da824d0922405429f80351f324df47a1403586a642841db843b07b1008e2e286791411003607280070076000c03b87b70f7244b443980cd08e2403c22380130a8612c42ce88df1e85001e01d80030976134c03b900f000e1ee2001c0351ce201946f08023202600347dd8001211a40547a180790976134c26e900f0e1e40342d2800280f301946f0800d1f760004011901303aa06940eb87e9006a39c484586c109ae10cc540900700f2235c70e829b1fe64d8c8024079801a3eec0008023202607540d2900b03ae01946f0908b0d8210cc80382cb211a40540c680351ce2037403080850f8622e429f8179202d01960119013001a01367dd800109c213a474f803f83aa422c34587aa806b00347dd800103aa00d46f080610046404c28d900d001a3eec0c681a3034e06947cc90152016021c21c90070a22039c1659011089614dc3e8880a806b008c5419012804700d48078067004600347dd800103aa075c0c681a3034e06942088f99202a402c043803f101a1c7c14b81b3200d00fe0068fbb1e86075c0118de102a23b345239170806b008c01a84db280100d60118555001a3eec0008de1097200d4766805109b2423401f845f25f242742a4875703aa068c9bd81d70c46044c4f8403fa3de45c201ac0971bc1008e011900d001a3eec84a8023201a12e46f040239ce2038c0008023097612f4261900f1bc2099c040826d1fe60084803829f1c3a1c5c3e59017106a0b3418040239ce211ac2aa8023007e24546f08041001a3eec01a80bb1ce61ee43e285e71c2d00fe0118de1200e39c426887c7111e226446b8e1d145e0a5c14d8ff3202e40140f78e3105ce0a3c808869329c5008e7388023004201347f9804109da09b48038e1d0f8e1f3443a889f145e405c38b80cd201d00d62998531202e366c80a400d9e86053c766800d1bc2012c011c001246100360d8806f1279001e43980cc8007112487984a0800301e40008e7101e224f40008e7101e2378403080f5200e001c80a80791f76065405b90130c12019429880030202036c0618023200a003414b919905061edc3de87c12016201c44f83bd03a224147cc82f32171008e03081950a62409c3dd9198801b000473880f11bc2018407a9007000e405403c8fbb032a02dc80986090a62000c39b87330e72036c06281fb051a44a41dd8f992016021c20989d28003001c80a80791f7602dc80986090a62040406d80850ac6225c44a889b0f8a) (ReplayFast.packedGroup 6 0x14d40098fbb0b3a169480a803d0976239c24d920121321c042e38179002a264c80b94d7112100f60098fbb034e001c7668037001e4044807844f0a6a000c01f901301d201dc3db87c110f221b444f89bd132613d401e8564807f403c0098fbb001e404400190990b8e146c4c98e71111e1eec4dc4035800e3b346f080371e8604240079011201e14d40098fbb000640349e1809d006a40542ce803f202642642e38993111e1eec03d403f80263eec0d3800f202214d40018efb01d21edc3e0929110da227ca7187a5122600f636685c7264e405a01ac045247a008e43f888321521f040549480802700d401e8e710046004c030803e8027004c01a90130c1203b400790110a6e065404580071d9a000c0248187244101267a180350026404c30480ed032a001c766800300ca401c03c870100fa405c02487e7100a222a024c0071d9a0424024900d0046004c001806e80fb0b1401a803d1ce20124806800105b20b4c8059005055a147c210832080f3001c7668109009240340118035007a39c400990130c1203b400790110a6e000c2b38899113a1f9c45594c50aae1674807929f2866079c2a88649202e4f0436c4065800e3b340848049201a008c009803520261824076800f202214dc0ca808b00060d0480b80650ace22643f3806fa98a155c2ce8d03201d01960038ecd021201248068013006a404c30480ed032a000c17981d1017a201480787e70aad01260118035007a39c400990130c12003c8088003017600fea008de08047004c01a90130c1203b400790110a6e001c76684bb00464034022844b02c9008e25d8035007a39c400990130c1203b427280231132026a01ac013032a003c80880071d9a000c032900d008a00d401f84bb09d2134c6f0900f01ca01dc3dd87ee807f00d4007901100ca403422580071d9a01140098537032a022c000803f0aea150c80780670092451c8c588750f8a11c46c493c3150639c2024c0df01ca39c45418de0807f001c76680031e8604244d28e71007e03940758de1200e0c44406403f800e3b340848035001e40440098537032a022c001887d0b3a16940244035807e378401a84e900021674037900f224e48aa037c53d002500fe273806f006a1674032800f007e4f0c2a184b70cba198480b831d10320b64169900b1ffa401201fc065006a1674003900d002600fc024d00f282648aa01fc003000e3b3402280ab00ee15c43db40359e8602d4162800f20220194806844b000e3b3402280130a6e065404580030212531491487e5111a00d46f080fb1ce201248038015007d01260ef800f2022097c7f981e3200a0ab4492828e807f000416690170a8e10b201ad0a90f7a03ba00ac71d0e22025a009d0150026005401f8035007a01e44734035807e405400a800f2022004c807844f0a6a019c04580071d9a00042a28575006a4f0c4bb871d0e22401c80b80eb059a462c44687c509ea36249e08e710092489c15980a4806b40542a28015000215d400790110026403c2278535000e3b3428d8e71030a36243e1886d09ea04c4007871d0e22489c01a93c100b6190c157879c807f405401f80150912056a01ec0071d9a061401e40658a3603fc738403f802a003c8088013201e113c29a900d00ca128c03e803f01ca03ac8038715124d00fe03e8545001e4044009900f0a6a113c00a900d007e200c3f280071d9a019c0458003000225dc8c582c51e8604240a280ad011a036449d81ab20163e641f19164815b000403e8545001e00549ea857480fb003c8088013201e14d42278015201a00fc44b80650946019c045901301da244c08387010c92001c7668045001e404416286d3202e154c37f869302b618bc51a4079a80239c2032c015001e4044009900f089e21ec01fc873000e3b340228472802b004c807800f2022001c76684bb09c600542ce848501c63d0a00ac4e7201a12ec00790110026403c22785350006404c07684ed1bc23bec94887b70f821eec324887910da227c3d284f50b2e171c38086cd202e1dfc3bc855306ba0052009c4d90b6a153c2588461000e36fc2cd400f800e3b3401f8fbb001e39c40c2803d0026134c03285d32029004e0078e71007e3eec0038ecd030a00f4009900d008a000c07980791bc1019601f8fbb001e39c40038ecd030a00f4a7d80990fca1f14066400f8a22404c01f8fbb016e4054007859d01321fb445880ac801f1444809803f1f7602dc80a86090a62003c80780ed00fa42742b184db00ca378205bc00f016e403a007c03f1f76144480980071d9a000c0078f99010e063c0bd817d021e042c0498001058a03640d6900b05b23cdc1659017200e1aa41568a8f051d05f6297806701da182c910400f821e042c28890130026403425e852f007e3eec0768093000600040d580d9058a15f42ce8f430322003a087c5112026004c80684bd0a5e00fc7dd80ed202a18242b18899228a14f426f410b8a22404c009900d097a14bc01f8fbb01da000c2a590150c12158c2b8889481c742aca62407d8026403425d84bd213a403a01fc03f1ce2144480980e300fa403c26c909c80fb3d0c29780e3028e000c009900d00fa378477d87b7225a1eec07480610002155c80a857d0bea3e641628087032e451a071c013201a000c07187b71df601f46f040e38b3a004c8068879225a))))) (q (q (q (ReplayFast.packedGroup 6 0x37624d867d198903365f3885d17f502f661186cd184902565f78095196e2b5c0a08c708177513c33f8944816f083c6a140b58b86431203bc07717cd02b60958bb88153170c05483a8815716fc2e1848105f2197a054c0a901561a343e740ab81522c1c05588150a0a131a055c0a9160e02ac3418b008157060c58285bf15de1d043af88f900fe233c0548b07193e50c495586cb04e600443aa88710372291456640a98b7e02a4577907f11fe1ebc0558b050306004436686171dd610dc0dc80350aaa08b40568b0100fe29143aa9423159902b627790d0815702a42df86891602060c577907f11f2407c1008011037223cc5228aaf06c62b32054c0a901561a24008876511f223fc48188390f5e21ac0dc9175123a2b3c7bd8ac30aee244455888bf15c102ae3b280ab01521a24008848100fa3d4a055c2010902170c00880a9037202ac2df80ad016e2bcc56887e10bc602d205bc0a9002202b40dc8a4500fa3fba056c011037223e4479807b015a0d8c55440ad802206e447c88f3015a01f44cb40ad841a0bbc1c840ab802202a433a80ab0c4616fc37a8751016e02b41b440b78ea202a431186f506d2091c03f40ad845a06e43a0875f11ee210c05683db256e091c56140ad92fa474c2be85e314ba2bea055c0a90b7e277c2d140a9815216fc65d40a98b8602a43a0875f11fe1ebc00881b90bc6179c55188f9107223dc2df8481015a43dc05b80bb01562a841ba8a8d022a2a5205dcaa1024e2a4205bc32721ee1f8477f80b58246197c57e40ad89021b242928aa0815319d424080a90bce2a8a054c01103721d043af88f711f202a405587e1065e178c091861325e22bea055c5e7152502a600881b90ebe23e40548b1f0bce23cc54f40a98ea2291c00b8247284502763ca94288137160c2ed92f1208e3c7204cc46503ae2d1c04bc7691fb101f69e4858325e2010c96f407b922201fa03cc3d900df1e4c033c06700de1b0428283c311e21c4c358850902da1bac36d8ec712c901be037868d0b5608fa03bc74f194501be360942b076a175c03740678d82019c037c68b0d1a35a42e2406787721dc2032c0111859018610e8288809b40cc4ce40498bd23172021c0511e3900fe202833921a500f637987930d821c8422e93f2806b1cfc10b8652804700a4048801b012608ac35e86b2802b0804a274013862a1b0c1ea83fb17fe4e7c3aa86f3102e17c40d381f50b11003e0d28dc6800f12441704003901e243a000c00109b2008a000c0351bc2008c00790110116001c76680030002004c806803d0b3a00fc80a85370086130c80985431e8615d4084819f002a1c7443e80e7200d010e01f9015007a001c76680351bc200dc00191bb013100fe01e85b5004500f6011803d0962118400980070b3500f6009900d006a3784011800f2022000c2a1854f202640542618efb017615043db85ed0b1d004e0118457007a167425891572866051c011854f202a00d46f0859d0996404c07490170a5619240038ecd006e003c808808b00063d0c0cf803f0026401c1669192807f00d46f080e9202e003c808808b200a4f0416993e511561b8a009c0230a9e40547a1819f006a3784074901701aa035c03080131f76003c808808b000e3b34001803f0f6e1eec89687f51bbe081c8058367085609a42078e151f3100fe01a8de101d2001c7668037000601d201ec03f007a00d46f0901301d2001c76680370046000c6df90152342026201fc023057250ca01ecf430046146c7388543001e404405e90170a7200d46f0803d007e405201ec0351bc203740038ecd006e000c0cf810129023e643f28181232100d601a802300263eec00784db212a5004291403580260132011d00f00263eec0008f430046169484690148047008c7a1800f2022403c01e8485006a1f9444689930b8e010c80a85cd1f32004c7dd81a3097650140b94043a01e003c8088f43006a1f9444689930b8e1fac22180131f7600040d380431b8240140248785201601947cc81731d46007401783cd1e9101961688411032e0e9c1f54043a01e003c808844f0a6a3d0c01e84a7006a1f9444684f513261fac22184850046405c9e086d704ce3fcc02185cb1f3101260098fbb034e00040ec404380ce003c808808b000e3b34084844f00861e7c0ef80131f76069c29a888d09ea1a4c4c985c709760004022900b033a076420883eb074a2544a254045877e51fa01ac00f2022403c7a1844f0a6a008c0038ecd0212019c0098fbb0116000c00094810292155c4fb8f0b031a0d9c80a8f992016099c7f98043006a13d444787a103c640147ef83bf0bfa05d201ac001011e3c840098fbb001e1a4c01a403d800e3b34084800f2022113c29a80131f76000c000887b10fe223485484f50292155c4fb8f0b0d260d9c80a8f992016023c7908035a7821bec98883bf085e1e0c0ac40239e86403c0079011000e3b340018de1006e00f401a8023090900d601e8035000e3b346f080371e8604240079011201e113c29a806700263eec04580030976239c0bc9017007e40540cf855724521f943f681df111a220c27a84a70d264f0436b887d01ce03748038e71055a46aa01fc0071d9a04240098fbb001e404404580030002480428d8519002a39c406e887d26fa06747cc900b04723a3a01ec0351bc23d0c0079011201e) (ReplayFast.packedGroup 6 0xcec19e84910d7a008c160823080d7500417580808047016c39b801100d63ef4011406b80b60cec19e81270065016e2bb81970b7e01ac9e886290c3a18ac49480110eb612442c0859b00b624240688501006615cc13b41978b7e01ac49486bd0eb612442c082c1032e10d42808577121203420cbc06b0b0219c2035d3d1002201ac2cc80f78d7a04dc02b80511a161aac946406b892216fc03581970efa4f4431489290d7a3b2c07b8224832f1d6c974819584b20e3207bd3d10d56166435e85270b324f4431489290d7a03dc76585bf293903de15693d10c3a24a40ca80f707fa17041f041958b324f4435586bd092216fc29092272121064622a8478813717ec008809a831f069c6e3418d818a46320c5c3511f9d060e3438d1883030044024417d909e004a0bdcd6b016105e6008807882cf24ac0df816682df14748ad41699ed20dbc83341658a3a45aa09cc139151a2aa40e08aae82730f9409c8b2082b3272c0bd884e82af49ec4ce414980220e8a074c39900221704074414784024b72006c4bd0019051692888568253069431d41278d92106a08fc62b0665043e3aa88708217447c11441079bca3a8a080c6bd04c10346751811e807300e406887e281f70bdc1c84079809a291c03c40f39a1a15fa026c02518b203ec07981010eca240c43588ff0f5e23e446788bd18ba013462b802518b21d4461e8079138a2d0482589df133a1eb430993cf040211ac97885bd0d96041c6d684ef03722d1c9558667083a09cc1ed82ef24ca1e22083c58305460f4435791491f0205bc0b6827f1fea0362080c04d18ae040403f8c5e820330f461485c1189206e45a381d71d6903ce012867b18b101360808025809a00943458c5c809b317c39f802518ba1e4c61e8079138a1a1462b861100fe440c3aa86f311f2240c467886b24820f4404c899d009a11ac82582a325e236b427786970d9600f4a6680ef881a0c1a04cc6e120361062012c079004a315c363809918be1cfc2448525084e267204cc0250d0e315a012c10701e6311c61e8099117623048ae886111fe00948818c5e804b004c2e0904b189203bc0128c2904fa267204cc10701e6311c61e864902161704624849b0131042e6d8846b18be1cfc88188ff11961ebc5ae899d1102412a083c07907a2042c4ce90810f22041a085c0790b22412a083c8d318bd03ce0798079020e170c62f9103203e23fc10083d10d920d8c3bd899c820f170c62f807901e60444881846b11fe1ebc364904b1102241a079c68918ad01e603c8c5f272203cc25d807918be271408383990d0e0482083c07918be1e4425d81070e9605fc62c8c49093606e461481410ed23d92083c07901f719f462f40f380f2170462f4079979e042c62c807918ae03cc4ce8107024e31746d78a3d0532407a079c07918ae01fc3aa8bcf0216316439f875d01e6317407d8761022230f449a846b0b161c24825876b0aaa432a079c07918ae01fc3aa810b18b227143c986e70d6e109437994cd08a61e1c206854b02220364825846b01e501e603c904b091208ca03cc10b18b21cfc5e7899d021e30f43b0904b11fe1ebc08a8c5d00f2459a087c6c5021e1e545e7899d021631646d7827527ae004a060c76111f223fc41287af20de030497a410f8d0a3172085c67718ae01fc087867b0215049e037904a821f188c12389c52286043c19b84ad1d5e049c86b801f005a221a093c2470cfe450c8e985d312f9043e3ac9422821731745e7810b187a2d1c15b810c821719dc5c38107a096315c4ce8613179e004c13a85831dc6234434e84ef1b5a16ac2cd8c4908d61d0402641018cee316207fc923133903ee31780fb1b9a316207dcc572096317c03d8b110222317a079c6bb219603dc9e440ef938a1a1c075c39901d31a3c09040dfa0da3ab2009c0eb00261a2466180e901bd03ae009868d01cb039466580e98b86004a072ccc9002230cc00984bb140228140728cab01d216fc2408cb30e821d8487f88f911ee240c394872b06520cac45e8839119e2294435834f0d12330c72a820b0c66433c224844b16d63fbc44085e5198e2b34a1886d50cce3f0c86a85a90d9e068424b8f0481d300447e98c3281cb004c50382fc81bb1da477a401381ba332c0098011186603948788c6881cb004c33b8013198a03943428cc881cb0374665801301ca32cc39f875f11fe1ebc50386c509122d5c9408cc708fa3ecc24640e581ba332c39f875f120621ac47b88a511fe232c47c8839104a0d9c0088c33002632c424d8025198e187449192dd1956080410e8349069e2fac39582f7021a16b40f582a681bb1a1c009cacd0022330c06e8ccb196230cc0098cab0eca23e445e891d0c2a082c1028765120621ac48087b111f220e43ff8a01140a2dac7e1812b0252199c20e81570f4206742f287c70ff238740b4818a802703940088cc301ba332c619801317d623cc47c867b0ebe1cfc662401399860374665801300fd039606e8ccb0022330c03f8c331caa2fac3648395123a080442382470d21037600880dd0732281c2e0812081bb004461985c101b9038e248908081bb1da406e40df80fe332a06ecacd01be32cc634814101ba1fca06fd43f159a31a4659814107b643a442588a701be32cc7f380dd8b8632c412b80dd1ec9037e6348cb30e9217ac2e185af1962)) (q (ReplayFast.packedGroup 6 0x170c1ec896100de2624963882b11d247aa094c5e312e1026e09485e702ae1e4404d92c3002504a604d815712ae1e44961409b8312065c008894f0252048c4b881570106026c4b3892121de254c08580e8832f179c00880790252004403c812b1271062608d817982f2289a0bec011129d05e62f3895a82af26342f38a6e828b41247ed8413207504ce3268e5881e3020c06c8367010e02244d68f9f1e5e03c407a837b11b904c678b89b282534b6c6e1411d8bce255a08dc11b023a179c4c6411d8022015c08e85e70e9604a41cb8956825302140448dc310aa20a46dc868712f1049e36286bb11a904762f389f51295046e537811b13ea267a08dc01100f225c40428089023624e40958ed4823708243438a5e81cf0a1c35e91dd05b502ae72a80f70eca240c43588ff0f5e02ac00880e71672412c14b8011117e0124037810187b2491a055c76500fe367c00886cb01ee395447c88bd119e040402488ff0f5e1c1c08d862f0e0a156c0ad80e7052e178c0558b3e823726749ec8156820301fc72a8d9f0d9600440738817133a1d9447c88cf26be083c139930b166d03de0088e5500f1039e72a85e702f1038e1f987e9284d01667ba805881a30fe448f405980b21a2c346806b828a171202cc0e30d160164035868d0b8a4e84342867b01a2389c2c0875b0ce2504c48d40e380d61fa4858868b00b2034433d868d0d0a0c6c20887010b8a16044b783d50846166c14889c724c60b7407b8271049600b401881df03ee4a1408d81c50b6e06dc2ae8ef701c60b2c17f882f105a206c3e280e71bd609e46da40e781ce235c9bc8e8681ef16042cd86e503e607c48fe40e39dc23d640a88df281a3038c068867b0d0a0c6c26b892d0ada19cc13840e38d0a0c6c06884d722e224b42fb856d04e2090c06f874d0b3242c46f181290d69037e00d8f9c81a31b0411c406b80b219ec342831b0f324c1421d9447125a22cc2b6827105d20e041bf87fc80b319ec34686850d160c6c02c806b25aa10ec06888b3297a012c4f88781063d0346a0087ab09c2198c717865e80d71a3434580f922a204c43d540598d1a500442d831b01ae031c06a81310d45015e2f3894e804f05f403c402180b20b5c42c401d800e008406880df09220074013913900ae1bd449489cf00660464237802100ae24a400e80070b7e026c06880df01c6124401391390dea273c019811d00d6004435e929502321d4c2da91d3099e075c0a483230a2a0b0c385820126c2511c0dc8ee7154d01ae35e8189050212448a18ddb04a21a840e14057804200741d9809b0ea600442df84d513e211bc2448690804f001c06880210766026c3a980110b7e12442c080f700d6040426a91fd0686009c01086bd0b7e47f455d80571bb5040684f862b020101ae177801d01c6001c01080d101be026c35e87530b7e124437a81891faa24a431189cf04e60aa41568033023a510c0a481d700d6511c3858747152a1ed454840f78b7e008404d83b309aa00743a980110b0227c42cd401d81a2008400880070b02007c00e83431ee619c424580f681c7526401040df8022037a068c021050e0dcc35e87530b7e12442c091d706c627848228f49044a1df470c40218042026e3c880e28043001c248802106aa005a02dd0950bdd015e301830e8043016c010808f0ea600442df84910b021b246b5924700ae026c09b8033106e11bc84f93890a2a342a04dc0111ad61d4c2c0802d022e0474a178f730c5a026c2fc90a71231026e75181750352088202bc0111ad6023c8318a990b023dcc41d8a650d2100862df8581003e0074010809b0d92122c02b80a30a5241147fa8a0c81371244046c6c3248902063288c3680b735a486240458066418c6e740078b7e0114040800700b6008c3ad858127a207e400888b30b350116040821b048e02340228599013612bc3008eca81371d6c02d838d0d921be421481d70b02045c01393230d920204011809b08163cec05081ae808b016c9e8875b0102160484f8491011a091c1c686c90df2009c011859b0266011406885ab0a2a097415f40d1835212448a48174811b1244364805b1076471427d8719253902062df86c9011a124404082c101a20aec02d93d10cb21d6c2c0846f0ce2221413586f881a31244160808d00b64f4432c85811c72020401180450ce220ea022c75b0a0201141c6408d8922016c04080070b82008c34886c306220aec3ad858127a24e24316845b0b350206364800700b6008c3ad858127a2020404681f708c50236040808d01a2016c9e88023000e252431640d1811a016c9e880810b32189ca4e408d8eb6016c1c68491243a3862040c0110bed001e02d8491043a001c011875b0b02515c12c826b071a4994205840529f9001e344805b27a2188436380230922160410e8081091e166c02882950dd2001a040c05b27a2187c24886c7043a0b043d486f900d6008c12a86c7043a363c201405b80b60cf419d83390662008c02b813708dd016e02d833b067a020404691b481030cec02d83390662008c24885bf0b322ab4364942f2826402494e8a4f09f5016e19d83390046015e24885810d92028c33880570529008e008805b0e6e0cec19e802301021af406886b3012217dc01940d181260f72040c0230d7a016402b80510b7e149c29484ff0d4d008e2c0867100b6) (q (ReplayFast.packedGroup 6 0x1ec0168201005e23d4093402f801601ec04d875d00fe008c2d8807b10a2370c4408fe913fd00b6428809b068a20e41a7834902461ca4392810b210a049a005c0e7068a01ec04280890d76002c016848b09120fa43ce851504ca39da016c839001608041a781232826020c073859b25e2161c86f802c801701ec073800b091605340178505005b20940428089005900be245807b104a021404488a300a24bc4016c02d1b720622016ca4d0bca25e2005c0831072047403d86bb001600c401785850716140c314847b08d2089c290866b0b72134c377400b810620e4004811d01ce21446e188a9104a22f403d8693010e022c042808900be1ca43958325005a0a2c78f800b127e006423582d700d200141a386371cda39444d18a4d0d520efc96385d11cde217c7354069810601ec016828b00323c7c043808b02a2145475583471f29002e041807b023a00b41458033064a002c05780870116048c08b834f019245c4406925d01e23e4c0678dbb1f4a054c03440f180f61aac96e94430eaa047a064c08300f60a2c01981170012104404d875d010e021472d8e570d521aac0a48e5d1a26510c834869b06fa24c40998e52805b0c94394807b0106032409680f1135a045c1c2803325ba00b408f412d80f6020c043808b01123e8492b8117070903c603d808309fe14540a6811f005a00cc08b80a511ca0f2c06280f0823f04b404d40c9864a1ca404d8083127e032408f8515003200b4096c07f13d1047e04580891ff20d1c76f40c9810a02247338347000900b604d807b010600b419f862b04920324116869b0d9600d202fc0e71072209403d80830696048c49f812d0e6a3c7c145811f00f6002404d8085011201fc4d192c700be29e2096c8390012026c1a58123127e020c08e80e700f610443ae859b090204b4145803302d614540a28151029214042e2415180f614540a283b9077e475c0a881730e5e06520b9c07b079e1cea0a2c009010e022c7d593e3077e079c0a2416b810601ec41c809b0696048c2cd811d010e022c042816b1d0e395c35584ff047a0ee439d8e8523ae39243ba8e8b0b4a363c03f91fd148505ae041807b051620e41a58123023a0eac0418839023a0efc0a8875503290546004841101361d740a4412d90720d2c091859b0902039c47b812d00f6021404580891cfa13fc41c80090696048c2cd8083023a08f424082d70a1a26b473b8151070a00cc0b981ff0352068c1298e791cbe104c73a4151811202144d68e45200639fc0048839069610440b581791cbe074c07c88491ade054451f41798112021473b88391152021c045917902f21694962893282f3021404488db04de35ba096c07b0d76026c04580890a2a146c92b903527c6183c3118fc90d36089439f9031101a3d544378def0b42236a08ec73906460d2c09194130ce2418a073c009120621ac41c807b01060a1c4f0836d00f60f448eb8009050e08041a7834902460c8c96c92b9158a0f6c20a82ef21c644cc2cd851501cd01ee03d809b02f23b94959407b823a01ec34d811b11f2233c04d8089025a36bc0bcca670bce2612096c6850116022454286170d39047603d869b023623e446788510022026c0048411002e022c0448a75024e36bc30b840514f23a5c34f407b823623e446788a910a2026c0048411002e1d5400880870116022433b8a75024e0ce420283170d961a7408e878f0e4e01ec526411d823623e4467809b0012104400b8755011602242c18d87257e183c34e8a7481ff19ec34d407b8bd61742004c09b0eca05e447c885101fe047403d801110a204b40cb8851013601fc0558008832f3dd4093418193d23f1c4e441279b96272203dc09b14f201ec50b8dc303010476008811d11f2233c41c8825024e1afc4e88c6113e5049e49183f1150a049c1af89a8824f022c04280890d3a0a9430b82010c361a6a08ec1270239051e4ca8825010a02243254127802223e44288dc300ae01e208ec685142d03fe47c8179013603fc03f8127023a1e5414b8dab216504a60a38fc6823b233c04580890d3a496418b87290d361b2c428808701121e543a8878907b60fdc1d8811d0025049e04d807f11f2233c42880870112049c92c83170d361b2c09489e9134637243ca87511b4a282a094c8cf01124964094417d810a02241524127813601fc47c8839104a0214044812713de29d44d38011133a43ac4dd82a4824f026c03f81271346187496e817d0313266c2f1899e82fb1874376826305ce4d8c0abc79503b9049e0ab8011024d055e04d807f11f220940428089054a08040ab817d11f220940448085054a08044288dc3013601fc41c808311ea27a450590eb02460c620bec8f51499055e2f188f514bd049e04d807f11f2209404280891392192c47a40ff813605e407f80ab02f20e540bc88f910a203fc00480830d590026317809b010e0214044807b132a370c4c7866d071e1f6c004879d1cee3e7c47292fc81ff004447c812702ae03fc47c812710a2370c0be8923142105f604183cd13b9055e04d80891b5e04a633b869a824f214400889c91b862444505411b8eca026e0c481270136046c2f3899e824f049c08d81570bce1a2c53541278236021404492c7105221a42f3872d1271046e0be81570f2204a44b5811b12b625c41a2809b1296021404481270ee2) (ReplayFast.packedGroup 6 0x19a44ce413180fe46fc3af88f9107204c47ba8acf18d6279c5b64131919e214441c807f237e002c3ae8327109e291c214813102562d645958bbb174e01ac5de82751b92185c48585cf0d3904c65618a9f15f62ac40b08dc9075e2c341398668825b00443ae86910636002c02c812d17fe0fec9cf8d9f102e1bcc80c843b034e1c447978662825b002c03f8b8a824f1d7449b411b80fe29b2071c011066a142a036c75d1eea1a42033c7950f120c7c876400b8016019c09185fb01c5019e538800b0bf6019c08d8011070e01fc91b876311f220e40138f6f1c41002e3ca800b00ce049c3c583ff00d9049e005873125ad002e5238795001623f409386cb0f1a1e1c18f873103d246e2093c00b1bda4e7c033807f0236057c8df875f11f2233c42885830bb2478c8d382d509de04b2005c067273e01fc08d87950b06176c0af85d909de049c365800b029604d459d875f11f2478c8d382d510a2233c096cdc926921a5a093d39f00fe046c0338795121e1e3491b83db0ebe478c70d82d48017019c2c1879500160ffc2ee84fd0dfe019c1ff85db23b24a3a071c75d0cbd002e409878b0dfe1cc400540678f2a038c03385d481c7049c0ab8e3d05da04b41fb91a50eba1e542fe85d72246509c0718f2f1e46084a096c5ff02da3e42093c795079a420208fc7510431046e3ae811b0c3604fc8a7411b8f2a004408d83cd07ee4f5c3228a1d25e1046e3ae87950c7e3bf48a7410b8a1e1c82082c71d0e2200f207fc5ff0ad103be3c993f301de1c82078c3a100b103b61238e9081d30ce4264828f08023a42073c1930a6603b41f7809b8886026a067c9a101562982064c2970eaa3ef410a826504a21024721848c816f02dc4a04009801253a205dc009224102de004879e815f00243cd409b80121f5a046c0070b89022e09c80ab1acd022610493a91f8d021e04381bf037a3392043cadd03822be2041c68b009901c63438afa809b013457c85e715350136018804d09761da42e08071010e022433e89690116020c66e8c751f3633a2045cd1519123e6c6994083809a00c425d87690b8201c404380890cfa25a42ad81c702d2022c0418084811741641b78fd8811300c431784bb00220482043c031097602fc0658a231496076c2ba81c71e7901c63178071273e35c407440718ed2170402680850b8200c425d8071191219f40a08969046e34ca038c0710282179c5aa40718062156c2e084bb1ed2422c36893871fce3dac9d780710c0e419a042cd150bce2e5a041c14109363232026c62f14aa03a457f85c11a2e323c0088c531a6e1f545d64031809a00c40418d450b8628da041c04d0062020c05a815a81071a0c3408d0880f71a1422640318062020c0ad868d002201ec0088c53197e0c9c00e8d170e822eb4a5680a8810700c4008868518a632fc51b83270cea350439f90ff0ec2048c47c88390c3245d2018c03107a20234041815b0d1a07b2018c0110062056c346807a806300c4041c689146d00c6341803080f7314c6078e551a79013601686890063341c2f38b88805b00c40168a6d00fe013403d8fef0aee020c3b288f9117a4f3c62d4083805e2474105807f00f61d9447c88cf1fde0f448a482730daa316a03dc02f045e004c3b083d10aee452447c891d1a6a09cc467820b0daa40ca026c07f005e0e94026822f0ec223e447b801d148a34cc19b8d3500bf184c486404d805e056c02f876b074a01fc3aa8d7b0bce048c00e8a4509022ea42cd8247066e013202fc3a500fe1d543648d7b0bce048c00e8a4509022ea42cd8247020a013639a873906d2139c1e3402d805a02d46844031805a013402f8d090d1200b46088ced006200bc69f807b19223f3c41c8865021a34e40e08bae80f7304410482f700f6043c139906f1a7220a443492e1075101ee60886cb1185017e026802f0956017c344807a80bf336417b83911a0d00c6016802f00be00c43448c111a7e33041048327017500c6017805f0d1200c403dce5519ce0bdc67383911a6100c60188c0a80d33d2c8ba405f97fa3364657802f05ee2e243238a3e809b00bc0168011009a34240ad805f195e01a410092dd0d8a122449f8d6b0c3a02c2034c32717120d2442085e7120608bc3b0405f903a056a026c689009a015e5d385e71a610136026807f19220c946088209017501366cf86cb072a1d54892804d18223304104832722ea513c41e8945119a373405b404d9caa00c65f4867f148a3032017c011209500b62e1895480474094418829d1ff5002e2fe8f790f19002600488f902350026008802f040200b4004836300f500264288009010e008c0058131136d002e011800b10a2026c6e1907b13b1008e016800b10a2026c3b087410046370c00e89fc804701ec01189be805f00bc018802d107201ec04d8083039201fc0c04031805a15dc03d402f8016026c0178760805b0044026802d00162144412807b013600c402b898f1b86440c4ca87610d361d0c3a08623132241a44cc40578012021404492c713a2082453c4031904a00c2026c82500f6187496e8201002200c60be800b1072026c83b898e805f214441c808701121c941d78349136d00b6005809b220603fa005c00b0012104400880570099002e428882500f6021404483451b86002c01689951b72049c30e814725b900b6005834510a2)))) (q (q (ReplayFast.packedGroup 6 0xa4048801b13aa1bf41158ff6809b1b242e1830c80931b1408a81e511c201240e383a8809335344798078807f178c013403d807e004401e875d017235ac244911f0c3a088c10a90df00324fbca21403f807a23d405c403d80fe478c001802480631b9c278402fa08a0e7200bc3790119005612387592841001e00a80070d0a020c5364007807e3f940038d39002e0054342803f0eca23dc47c8d35045e004403c80151a6200b48198613118e004a00bc0071a7208bc5d2801100f200fc00a86850dce015c0168765299a004c47c83db1072214408d4007a18a001c01780171fdd00be3428014802f00fc0168014800f00447f18007040201a48624007a18a005c2f38057002a25b45d380ab164e001c1888b97006219ec01e8ba90d960daa00ac01503d9005e411893e802b00fc7f280112096005400b85e716d20c9c018855b005e2ebc3b28d7b1dce23e447f88f7024608043d79075127e2c9c5d3801d00fe29145cb8ba90e820cdc02f8baa805f005c2f380830109005e00a801100f22e9400980171a62013469c82cf15f1005e00a8af9002201e45d2812b004e210448187650d0e34e200ac03f0022005c00a802f0092339403c8d3700ba34c43a58791010e2be44f388d910720bdc4328c09082e0f4433b83db1cca0d6a02ec083002901262f38016805f01742434015802a00fc02e873c802b004400b805d002a323c6a280490e860c94a568afe802b00fc0088015187633b463a90f1004900562438031007e00bc1928061004a34fc69c81c10ab6473417782f718220dcc10680151289018601890f11a7202642ad806110d230443d79074813334e40e08061021a304200bc05d007e2de45aa8ba5175a02645d78017004a1d0c96488e300c22c9c8f5803081330134042c687174d017602e90c501061a1c536405d80ba0f442bb81ed010a00fc02e857703da10143aa942107a234d446982471a65021601f84050672316c2f388d301da2ea202ec3a500621d94481886b11fe1ebc1b3803f1fca07b427c907525ea04348d691eb0a66157c16c819307de292404d403f80ba00fc038c0110d0e17049cf8d7101d5015e03f8056807f00fc02ec003218900fe2e08085010601c4041803f0d0e322a01fc0830e96170c0468797028219f41d086871a7605fc11b4033838244f2016c02d0eaa1094202856906264324a6690d90de2213437983390f261b0403787711d8e198c784809f254211ec30290c906720bd4834803f03fa00ca016c025002e01fc0378c8b057a19ec3468c83193a023424d8ea119250096008802506ce01fc5be8c3f139a2b82012c367002e1d0c3ae805d0c921d84481886b004a16fc34887530022494492387d30132101c23340258b920d9c02e875d0c921a44012864f024602a42768149122d009602e86490eba1a440088049090212ec1b3801700fa00b42f1802482370564966405d86ce01fc00b87430ec223e4428811b0c9e048c02e8a73177612746668319172101761b380171ef6080432781230e8601fc3b088f910a220e41e989df04e641cc1ab83d30ea21aec91f8623023a0a2c8fe873b1e3e164c33f86bb116a023484e811f04b6096402e851106f1046e1b3801100fe0912085c5e3192503f66a380ab1829032607e9272818303f42a391e6811b25540088a571f1e056c87880c1011a47da060c0c102b63e3c008876511f220e4064805302460d3c100861b020f04b407dce2f0b8903260088a56818303040ad40218b060c646b5802100f9030606080fb0c3a032496e40fb818218747de80fb1f1e1d9447c88390eaa4b741008349064623aa07dc0110c3a3ec45e640c18d0a041c7c78a37018231fc46480fb17b103060838f8f146e00443a1861d25ba080410e8f7b01822f32083cf8f00221874083810b11f220e400181291871042e7c7907b020f000c63940b7859202da071c0110f261b9c37086b706161e1c16f82e524a6042c282846722f5034e03c922d002502e6001801681631cbc39992b90f024aea056c0ad00f101b66b0804919aa319c1a640239a9a004c3068078801740940118f971d01000e0368795106601b4093800317fe0fec6cf86851b2a3cc2001c0b900da002c08d8107024e000c06380e321a1000e05c806d0162041c9d7800b024e1b1408d80031fc2153407140b980da02c49d786850172000c2a386890ae902e6083811b024e01b4098806d024e002c008812d0236049c0368107018e002c07186c50446190405c40b1824e01b400580d30266187c36281350c8202c40294135802204b2069c06d0cee034a099c06d020e049c08d813180224b74029821528861654a2a40d3824e01b400587950d0a034a096c6c525ba24fc244817a81a7034c3124107824e046c0058795079a0fdc8bb8e3d020e1e22093c06d124601b43ca83d700da187496e806d042a12a40368fbd21ce01b430e811b00221cec1a1944325d9046e397806d0016004408d92dd0246080487d904a82371cc4976806c81a31e2c2a9878880db049c03680d10d7616fc24094a1070d0346005811b025a04c45ff8d9f11de1e543aa83fb107e0e5406841318d1a01b6036812d824e0fec6bc41278016046a036c1270eba1a440058011025a0e5403f91bf0ebe23e44288131185631445a1806d148e10a461a8bd1065a05841d78dc904e6) (q (ReplayFast.packedGroup 6 0x4582048c209064e160c741885311a237246ec91ec80f71c6c6fa403d802201ca01ac01d002219ec03e804d007a00d43428002806b00d430b8088803b01ec00e913681170c9c1928034810f016404140859e021e2c3658b648007000c40f408380060ea2040c003010101fe00180cc80fb000c4a2407780063192039c0031eed01b60018f8a80d3000c18640618006253202fc003218901760018a2c80af000c690405380062f2a028c003166501360018c368093000c61740478006306a022c00317f5010e0018c9a807b000c5f74035800631c2019c00317cd00a60018c06804f000c5eb402580062d2a00fc00316c1006e0018862802b007c00185e3000e0ea46b481c7014d000e00a86850006005401980110049005600d84890cee002401980110eba00540a68106802b006c00a8755004e101419c949a803700a4001801b004e0e94019803516fa25d4595803d177d00d6001801b008647ec00d803516e9010e019801b0bce304a01ac0290012023401383a5003644fc52d803c804f00a43ae8009004e19dc07d80070bc6009c3b288f910720044072894700f1009e00d8a6d0012023402180330eba00d401340438066000c00d85e716fa2cac89f8bbe807f160c00340278eca23e441c80110eba009a01ec3670eca23fc48187af10d64bd483a810d235a0b64073403b848203fc06c4039a5e2001a00dc01b00671d74016c01d003d006e001801a80431764003401b8156006c01081ba803701fc3aa876511f222f4008802d0066001c2f3801b024635ec58d401b8b0629c497894130ce211ac804801b0c6500d600489090b8900ce2f1802c804f008c013402d80421d9447c883901562ca45578011004e04ac03c40218c5e02ac0168033019e008427c40338bc6001c538802180220082016c0ab0f6602ac27c862f0012004458f808d00de127c3ae808b00fe1d9448087b111fe1ebc47c88bd279e11ac9788123125a17140ae9069098622cc38280e90d96043a014c0090079008e01180ad0751008e0928123000602e43b280cf0b064bc43aa88f9120611ac45e886b08f619c4804873b0c1e008c012c02d0201008e3198c13176233bc8898d4a803f00242e2401b8c1e361a00cd053209e17347d340158d1200f2004c68f0d1202a400d8009000e00542df8019000601fc91b876311ee210c2f1801319de34647128c9280370024003801509020064001807f01721aeca50801b03920094085401b802a006405c86bb006a006c3b68481002a006405c86bb2942000c008880d015235ac0a481d7288e1654028804320c604f41e483c50d561ddc39d401b802a006405c8003002200242df80a90292075c00d880d288e24b4897925d018a08ec039824b0d120eb200dc01501721aec01a4019a18a002633f8008801b42240a5828e80131a2400489e5002a15bc15180a9090216fc27384ed09b215646be85230ede1b2405c801125e229c4496856d001a006410f8117250e05c405981a92831006647e85ff003100360a481d7032249347ee8e611e523f647db800d028201da00cc0b900220c2471e82931eee0254431830d2386207a004c9e5002a02e44a282a30152004424092f10246160c25d80510036010c47e85df0bfe145c34684ed026e24b46fe81190efe1e0c3ba87710012052421890b51bf63ddc149801f0032286c4a182090619007e008806d017a1b3486d8022801300440218009061242d41b2400983ae06440cc924d15162bb47ee8dc505b214cc01d80088037160c24092f10a22177c0088042803337c47e581531ead005600d80350902006ca5080190d1219fc0088015125a014490b87551d7100560088d6b0b7e120400d94a1002a00643a6876511f22144978859b0152014c0eb80071e761cc439a87390b0e13b427385210a16031c06a907d288e0964132838d07b6007c78f839f0051007e00f81ff014a011413985e301a5006627380330902006ca5085590a42433400384ff002a1d9447c8839002200e410880a101e60064091803e80731204866868900520052019c48100361564344801501464334014c0070bc629b407b84f8802b004400a848100fa02d200ac0150902006ca5085c3002216fc3a68191016a00cc1ec92470b8600440144033803600cc01ac4e70ab100ce240868925e21d5400d94a10022010c02880a111fa1b7c6fe85ff048e3a442058142802b004424083390d1202d43aa840525e2361c00a88b280533ddc2e18583061a23ec2e180290b861a2440f4029841246744a6401b8036000c00d86c10d921aec33f80110d8a00a43d984bb0b7e1b1436486bb0d821d9447f87af006623dc47c88cf0ede120401a8a7f183a2f4c3a08613065e47445f64035806a304c2f38b2a806b00d403c8c19148a234c00940358c2e504408880470eca240c43589010f6223e44678367090212ec2f180070daa4bc40548123038e4b849ed815d00720b8c01a403397ea1ae45fb8bf317e22fe430890332822178c7758e4d086d00a60558c7d01561d94481886b11fe1ebc014803301fa22fc6ad4033822a352c2f38bbe805302ac3b2890310d623fc3d78d5d117e352200dc67f0d761b0436285c300222514026801b129a00a44ce8d631abe35545e482f711e600ca014c6c111f61b34024401b8d761b2436285c3002216fc1ca83871222) (ReplayFast.packedGroup 6 0x1b435d80290015000e2ce805d008600e401380150062002401a8073006600947b2884500f6000a021c0110b3a01740a0800900e63d94019806500861f5402f405582060152042c57520421e8a041ca7f09262bc202cc05b190e2bdc65a89b51a3d001600280588007025c001408181d6000a03fc005056901f6002816f000501ee002816680ef00144ac800280eb00143b9407392d2000a038cd71000501be7f3800280db1e4400140678e96000a032c00519e1017e0028b7e80b700141bb4055800a0c82029c00503ad013e0028ae0809b00145734045800a2b7a021c005188101060028ae28073001463c4031800a31ea016c7690005009e0028c76804b000c347800503ae001402e802720b201440128fdd09ee00cc15a4027800601444b44025800a00940eb8fdc804b336c00185c30006008c0268ef50096463c81e94011d1252f406d80511ed2166482880410cfa096c133847700023ffc82c81e1049e0b245148449008a02ec11a4023800600140b2401f81aa031c06b854500bd003e0018769012e3b6c0218fd6801b000c4b48033012d002e01291b2800b000c1d080030016164c0028a47036a01549f180f5087612242e194010ece00bc02e879707f6019a002c0030f2e47c4001800b001a138402884cb05ba16642c985c30226104400a85190912211484590fd0a1a511c0dc8767005e001476d8eb320ce3f647db8e611fb61a54084924f050a113c3db8203015d0016a2380051b0a35cc7a68da0800b1a543fd80750f6e1ee443687c5001e3bc40028ef31142264c0188ea6801f38446c48e571d0a3a1c0188992801b000c2e18113001e007c006868b004e2ad45ea812b1661003600680151569003600185c3022601440068be5180a30645ea87d51661007e0078023163e000c00585990b86044c028801f00f230045ef802d1651007e01a801e801f008c0074027800601442e1800b0cfa50cc2cc8ef51de21d3401e885b1b09008e0388002801f002c2448003001e00342e1811300a2002c33e943308d6008c013803900ca318c62680331ef900e601c8ca1177e1f54692403983162a1c0958b5e804f01e464c818b1a95008e001800f0ece170c0898051001619f4a1985990b2600bc00f803500ae01e4013802319262ec4016c1411381009e02782091bad007e00180dd00b60132007c003001612242e18113037219f4235857b001e2a849968a90801f179c0c58ac08017000c2e180272802014c3b7800b0e4600e2005c0030ed2014c2e1802700c20f341ea826d04ce500400f800d00da166c2c3802d001610ec3f48a1280175004007870b00de002c1728a1280df178c594406d8006014c2e18f27004d0186343800280a7000c013826d0ed21e5c222800f0879007e00185c3022606e43a383270ed2009c13694010cfa1d9c0288797002a007c3658787031e03243188528804f000c33e87670ed2170c089805100a600e4345868700c221148458027288e06e48928f010e8e1b2c193801e80c3000c33e87690b86044c0288465002d014e00180610b86014433e81130bee12d406f892d0ed21e5c34393050e9a120c029801700d70e240014061800600542e180510cfa044c2fb84b50ed20182034c48300cf00741384061908a005a02fd13b0041014e497843a8033014c00c401f8bc62c0c57780330af22c04308801e80a71e9c021805280b3204402c91df1041017633e8002808f00cc023405981a2208202bc03d07ea3bc2024c0490f4e00f4029d05b1f52173482b40518b82000a024c04920bd013e0088a7b01f2013ca008267231e11ac03c8a870412224c009809d04de3fec7348fb7030a0bdc5bd404d9ed2053c7ee4049a0c217347d640278a8a2082010c03f0041009637b8027004a48d2023c4c50119011624c808c808712fc046403d8982023201dc46d011900d62ad808c8067126c04640318b8e05d2016c5c702ed001e2f080068053141400340278a0e001a012c5fd000d008e0c18056803713ac060400d802203c2001c00900be03ec008807300be277c00d802d00d219dc001800d269e0c9c036400d805a01a402f89df0036004403980150b06184c104863910ce238c9a78635064623148358841001a0d3c03080230bce22fc0294015804a00540378028804b0094008868b072a021a012c0270e1a00943aa801107b2101419c81951b1d009e012879300224fcc6cf840502010096361802524a2009c3c98771020a00cc01892510dce1b0c1fe80ef0556152c92940338eaa02c400a4025804a1d540134025804a009e7898014804b00a434580271c161a140018a710de61b0c082802501de030c05086cb27d6110422c40298d16017a013c68b003500963aa8e0b0de600ea00fc745238d00760fb863c802b1a2c00a801b0d1a01ac00a801b0d1a4fbc0714015803a004400f8027009a0124196869300ee00549d7867b00fa185c3c98b231d2a1d4c04285fb0022013433d807d0c2e019c01286cb01024e6a00fc01d003e00cc00a8051008e1e4c00886c10ee2020c2f280590faa001c20f86990051007e342800301164d3a00ac0150086179c00f4015806a00f4342801d0cf601f4380805d008e011403f801480bb000c03d805d0006185c0488007207e01ec1048275064e209c42988d11b720a846e4948526be47b4070816307ce))) (q (ReplayFast.packedGroup 4 0x1600480150022000c00f800100260094422800d031a0144036805d000a4b0c02a800b288e06e455f8af1265a2aaa005c06d00ce00442ca8068800b002400a80110006007c0008013004a2114006818d21160144036806700ba001403b800b0d9611ac2cc94470105004e028806d002a1efc00b80351a323204577861101123004961801307be2e6200bc05100da00546438d2515ee18440448c0525862e840958058801b0054064801b00dd00062ce8009003e0174000805300190006004859d0002007c019805d00e63d9400b8ef10212269474294011c0200dc0aa87b9222e061c09740178012167400a805d00e601b403385990b2a0bec00e8023002e422c035800b04e2009c002402380221664036806728023a7c02590f523ae37f2000c00900ba1674039801f0066000c0088f6500c604ec0a08023001a053c0e381531de201e46498e010b32250c12d826d209a082c1028001207200ec05b4023804601f47008025002e166402b401f80120174589805d2406014453f807302823d9400f807f1e51007e011807d1b4200f401240038006014402d4003800601740208009002a0114026804f006a009400f846b0bc6002a00fc047111236c2005c009002a0634845806d00ce017401f801f0016007403a8085004f4b0c017400b802a) (q (ReplayFast.packedGroup 2 0xe0038015011e00ac04980bf019615d4030859300a201c400284b10005001e028800700a2023c0158093019601c442d802109620062003c0010022018409040058002004442d812080070124003400180c201740088003003e002400a800100a201cc0098025001a21140028d1f15ee071ca238599001d) (ReplayFast.packedGroup 0 0xb400480610006000400880510101)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38066 : (runProg 6 (evenMask 217) (s38066,get4 s38066 0) p38066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h75 h76 h78 h84 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,Z7541,(R u1 Z3 1)⟩,⟨Z864,(R Z4393 u112 112),Z864,Z864⟩,⟨Z1590,(R Z5278 u112 112),Z1590,Z1590⟩,⟨(R u127 Z2444 127),(R Z6841 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R Z189 u76 76),Z3649,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1053,Z4702,Z1053,Z1053⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5474 u112 112),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u116 Z2703 116),(R Z6982 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3863,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),(R (R Z4883 u76 76) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z1902 102),Z5650,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2878,Z7146,Z2878,Z2878⟩⟩,⟨⟨Z657,(R Z4104 u78 78),Z657,Z657⟩,⟨Z1385,(R Z4987 u78 78),Z1385,Z1385⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6735,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u127 Z3255 127),(R Z7278 u75 75),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3524,Z7613,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),Z4438,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1634,Z5304,Z1634,Z1634⟩,⟨(R u121 Z2542 121),(R Z6884 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u102 Z289 102),Z3703,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4746 u76 76) u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1787,Z5496,Z1787,Z1787⟩,⟨Z2748,(R Z7052 u75 75),Z2748,Z2748⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z3975 u76 76) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1232,(R Z4924 u78 78),Z1232,Z1232⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5800 u112 112),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2928,(R Z7183 u75 75),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z725 7),(R Z4228 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 Z1438 84),(R Z5026 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2204,(R (R Z6754 u28 28) u75 75),Z2204,Z2204⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,Z7705,(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z4594 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1656,Z5347,Z1656,Z1656⟩,⟨Z2596,(R Z6903 u75 75),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z319 71),Z3780,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R (R Z4806 u76 76) u112 112),Z1127,Z1127⟩,⟨Z1825,Z5564,Z1825,Z1825⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7084,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z503,(R Z4034 u76 76),Z503,Z503⟩,⟨(R u121 Z1280 121),(R (R Z4945 u78 78) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2007 71),Z5829,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z7216 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z774,Z4282,Z774,Z774⟩,⟨Z1490,(R Z5045 u78 78),Z1490,Z1490⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6780,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3359,Z7420,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R Z7760 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4652 u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u65 Z1700 65),Z5403,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),(R Z6936 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3827,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z4832 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1857,Z5620,Z1857,Z1857⟩,⟨(R Z2850 u63 63),(R Z7118 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z609,(R Z4075 u78 78),Z609,Z609⟩,⟨(R Z1338 u122 122),(R Z4964 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2050,Z5860,Z2050,Z2050⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7248 u28 28) u75 75),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4338,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1556,Z5217,Z1556,Z1556⟩,⟨(R Z2347 u125 125),(R Z6808 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3417,(R Z7452 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3489,Z7581,(R u1 Z7 1)⟩,⟨Z882,Z4398,Z882,Z882⟩,⟨(R u127 Z1595 127),(R Z5285 u112 112),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2463,(R Z6847 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3658,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,Z4716,Z1064,Z1064⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5481 u112 112),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6996 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1213 84),(R (R Z4887 u76 76) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1914,Z5685,Z1914,Z1914⟩,⟨(R (R Z2903 u52 52) u64 64),Z7153,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4111 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1391 u75 75),(R Z4994 u78 78),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2121 121),Z6740,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7294,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R Z7644 u28 28),(R u65 Z29 65)⟩,⟨Z909,Z4446,Z909,Z909⟩,⟨Z1639,(R Z5320 u112 112),Z1639,Z1639⟩,⟨(R u121 Z2550 121),Z6888,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3735,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z4771 u76 76),Z1103,Z1103⟩,⟨Z1792,Z5506,Z1792,Z1792⟩,⟨Z2761,Z7061,Z2761,Z2761⟩⟩,⟨⟨Z446,(R Z3994 u76 76),Z446,Z446⟩,⟨(R u57 Z1244 57),(R (R Z4930 u78 78) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5807,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z2946 57),(R (R Z7192 u28 28) u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4243,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5031 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2210 u44 44),(R Z6758 u75 75),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3327,(R Z7355 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R Z7735 u28 28),(R u65 Z62 65)⟩,⟨Z958,(R Z4621 u112 112),Z958,Z958⟩,⟨(R u1 Z1663 1),(R Z5383 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z6907 u28 28) u75 75),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z3786,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z4817 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5569 u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7095,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z517,(R Z4054 u78 78),Z517,Z517⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4949 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2016 71),(R Z5839 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z7220 u75 75),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z778,Z4291,Z778,Z778⟩,⟨(R Z1498 u125 125),(R Z5052 u78 78),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u46 Z2302 46),Z6786,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3376,Z7428,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3617,Z7798,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4662 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1706,(R Z5424 u112 112),Z1706,Z1706⟩,⟨Z2655,(R Z6949 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),Z3832,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z4836 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z1862 108),Z5627,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2854,Z7123,Z2854,Z2854⟩⟩,⟨⟨Z625,(R Z4090 u78 78),Z625,Z625⟩,⟨Z1352,(R Z4971 u78 78),Z1352,Z1352⟩,⟨Z2055,Z6715,Z2055,Z2055⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z7252 u28 28) u75 75),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u1 Z823 1),Z4347,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1574,Z5227,Z1574,Z1574⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6818,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3427,Z7465,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R Z7591 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z4407,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1606,Z5290,Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6858,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3668,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R (R Z4736 u76 76) u78 78),Z1073,Z1073⟩,⟨Z1765,Z5486,Z1765,Z1765⟩,⟨(R u116 Z2713 116),(R Z7038 u75 75),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u1 Z401 1),Z3911,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1221 84),(R Z4892 u76 76),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z1954 102),(R Z5690 u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 Z2910 116),Z7164,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4195,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1422 84),(R Z4998 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2128 121),Z6745,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7300,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,Z7667,(R u65 Z33 65)⟩,⟨Z932,Z4478,Z932,Z932⟩,⟨Z1644,Z5332,Z1644,Z1644⟩,⟨Z2570,Z6892,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z309 7),Z3756,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R Z4778 u76 76),Z1108,Z1108⟩,⟨Z1813,(R Z5525 u112 112),Z1813,Z1813⟩,⟨(R Z2769 u125 125),Z7071,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4018 u76 76),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1265 121),(R Z4934 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1986 7),(R Z5817 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7197 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z758,Z4254,Z758,Z758⟩,⟨(R Z1473 u61 61),(R (R Z5036 u78 78) u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2216 108),Z6764,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3337,Z7370,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R Z7743 u28 28),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4632,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u1 Z1674 1),Z5391,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2634 u52 52),Z6918,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3805,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R Z4821 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1848,Z5577,Z1848,Z1848⟩,⟨Z2831,Z7100,Z2831,Z2831⟩⟩,⟨⟨Z548,(R Z4062 u78 78),Z548,Z548⟩,⟨Z1317,(R Z4954 u78 78),Z1317,Z1317⟩,⟨(R u71 Z2022 71),(R Z5845 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7228 u28 28) u75 75),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z783,Z4303,Z783,Z783⟩,⟨(R u126 Z1535 126),Z5202,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2321 u61 61),Z6792,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3384,Z7438,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z156,Z3632,Z156,Z156⟩,⟨(R u84 Z1017 84),(R Z4668 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5429,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2659,(R Z6961 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z361 71),Z3840,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R Z4870 u76 76),Z1184,Z1184⟩,⟨Z1883,(R Z5633 u112 112),Z1883,Z1883⟩,⟨(R u127 Z2859 127),(R Z7130 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4095 u78 78) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1361,(R Z4975 u78 78),Z1361,Z1361⟩,⟨(R u102 Z2069 102),Z6720,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7258 u75 75),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4358,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1580,(R Z5240 u112 112),Z1580,Z1580⟩,⟨Z2408,Z6828,Z2408,Z2408⟩,⟨Z3434,Z7473,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7598,(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z4414,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5295 u112 112),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6864,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z269 u38 38),Z3691,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1077,(R (R Z4742 u76 76) u78 78),Z1077,Z1077⟩,⟨Z1771,(R Z5491 u112 112),Z1771,Z1771⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7046 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3947 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),(R Z4901 u76 76),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z1962 102),(R Z5796 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2920,(R (R Z7178 u28 28) u75 75),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z719 7),Z4219,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1429 84),(R (R Z5022 u78 78) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6750 u75 75),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3305 126),(R Z7322 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R Z7690 u28 28),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4490,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1652,Z5340,Z1652,Z1652⟩,⟨(R (R Z2585 u54 54) u58 58),Z6896,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3763,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R Z4786 u76 76),Z1123,Z1123⟩,⟨Z1817,(R Z5559 u112 112),Z1817,Z1817⟩,⟨(R u126 Z2803 126),Z7077,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z496,(R (R Z4023 u76 76) u112 112),Z496,Z496⟩,⟨(R u121 Z1274 121),(R Z4939 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),(R Z5821 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7204 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z765,Z4262,Z765,Z765⟩,⟨Z1481,(R (R Z5040 u78 78) u112 112),Z1481,Z1481⟩,⟨(R u108 Z2223 108),Z6772,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3352,Z7404,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R Z7749 u28 28),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4644,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u65 Z1692 65),(R Z5398 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2643 116),Z6925,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3821,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z4826 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5590,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2846 u63 63),Z7107,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4070 u78 78),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1328,(R Z4960 u78 78),Z1328,Z1328⟩,⟨Z2036,Z5853,Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R (R Z7238 u28 28) u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z4315,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R Z1547 u78 78),Z5210,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6798,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,(R Z7446 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3642,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1044,Z4683,Z1044,Z1044⟩,⟨(R u106 Z1740 106),Z5438,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2697 116),Z6973,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z365 71),Z3859,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,(R (R Z4876 u76 76) u112 112),Z1198,Z1198⟩,⟨Z1897,Z5638,Z1897,Z1897⟩,⟨(R u127 Z2866 127),(R Z7136 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z651,(R Z4099 u78 78),Z651,Z651⟩,⟨Z1368,(R Z4983 u78 78),Z1368,Z1368⟩,⟨(R u57 Z2095 57),(R Z6731 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3245 127),(R Z7269 u75 75),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u65 Z853 65),Z4374,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1584,Z5244,Z1584,Z1584⟩,⟨Z2438,Z6834,Z2438,Z2438⟩,⟨Z3445,Z7506,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,Z7547,(R u1 Z4 1)⟩,⟨Z869,(R Z4394 u112 112),Z869,Z869⟩,⟨Z1591,Z5280,Z1591,Z1591⟩,⟨(R u127 Z2446 127),(R Z6842 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z194,Z3651,Z194,Z194⟩,⟨Z1054,Z4710,Z1054,Z1054⟩,⟨(R u102 Z1751 102),Z5475,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2704 116),Z6985,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3864,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u20 20),(R (R Z4884 u76 76) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z1903 102),(R Z5673 u112 112),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2888,Z7147,Z2888,Z2888⟩⟩,⟨⟨(R u46 Z659 46),(R Z4106 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1388 u75 75),(R Z4988 u78 78),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6737,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u127 Z3256 127),(R Z7284 u75 75),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,Z7617,(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z4440,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1635,Z5308,Z1635,Z1635⟩,⟨(R u121 Z2544 121),Z6885,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3706,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4747 u76 76) u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨Z2749,Z7055,Z2749,Z2749⟩⟩,⟨⟨Z440,(R Z3984 u76 76),Z440,Z440⟩,⟨Z1235,(R Z4925 u78 78),Z1235,Z1235⟩,⟨(R (R u102 Z1972 102) u110 110),Z5802,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2939 57),(R Z7188 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4231,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1443 u76 76),(R Z5027 u78 78),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2206,(R Z6755 u75 75),Z2206,Z2206⟩,⟨Z3323,Z7346,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,Z7707,(R u1 Z43 1)⟩,⟨(R u84 Z948 84),Z4599,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1657,Z5349,Z1657,Z1657⟩,⟨(R u116 Z2602 116),(R Z6904 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3782,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,(R Z4807 u76 76),Z1128,Z1128⟩,⟨Z1831,(R Z5566 u112 112),Z1831,Z1831⟩,⟨(R u126 Z2813 126),Z7087,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z512,(R Z4038 u76 76),Z512,Z512⟩,⟨Z1282,(R Z4946 u78 78),Z1282,Z1282⟩,⟨(R u71 Z2010 71),Z5833,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R (R Z7217 u28 28) u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z775,(R Z4286 u112 112),Z775,Z775⟩,⟨(R Z1495 u125 125),(R Z5047 u78 78),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6782,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3372,Z7423,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3614,Z7769,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4654 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u65 Z1701 65),Z5409,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),Z6939,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3828,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z4833 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5622,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2851 u63 63),Z7120,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z615,(R Z4076 u78 78),Z615,Z615⟩,⟨(R Z1339 u122 122),(R Z4966 u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2052 u38 38),Z5869,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7249 u28 28) u75 75),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4340,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1558,Z5218,Z1558,Z1558⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6810,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3422,Z7454,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7588 u28 28),(R u1 Z12 1)⟩,⟨Z884,Z4399,Z884,Z884⟩,⟨(R u127 Z1597 127),Z5286,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u46 Z2469 46),Z6848,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3661,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z4722,Z1067,Z1067⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5482,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6998 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1215 84),(R Z4889 u76 76),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1923,(R Z5687 u112 112),Z1923,Z1923⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7157,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4114 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1392 u75 75),(R (R Z4995 u78 78) u112 112),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u121 Z2123 121),Z6741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7295,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,(R Z7645 u28 28),(R u65 Z30 65)⟩,⟨Z915,Z4449,Z915,Z915⟩,⟨Z1640,Z5321,Z1640,Z1640⟩,⟨(R u121 Z2551 121),Z6889,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3742,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1104,(R Z4775 u76 76),Z1104,Z1104⟩,⟨Z1797,(R Z5514 u112 112),Z1797,Z1797⟩,⟨Z2764,Z7062,Z2764,Z2764⟩⟩,⟨⟨Z452,(R Z3998 u76 76),Z452,Z452⟩,⟨(R u57 Z1245 57),(R Z4931 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1977,Z5808,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z7193 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4244,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5032 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),(R Z6759 u75 75),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R Z7356 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R Z7736 u28 28),(R u65 Z63 65)⟩,⟨Z969,(R Z4624 u112 112),Z969,Z969⟩,⟨(R u1 Z1666 1),Z5385,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z6910 u75 75),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z326 71),Z3789,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z4818 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1845,(R Z5570 u112 112),Z1845,Z1845⟩,⟨Z2825,Z7096,Z2825,Z2825⟩⟩,⟨⟨Z518,(R Z4055 u78 78),Z518,Z518⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4950 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2018 71),(R Z5840 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7222 u75 75),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z779,Z4294,Z779,Z779⟩,⟨(R Z1499 u125 125),(R Z5054 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u46 Z2304 46),Z6787,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3378,Z7433,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3619,Z7800,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4663 u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1712,Z5425,Z1712,Z1712⟩,⟨Z2656,Z6950,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z342 7),Z3833,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),(R (R Z4842 u76 76) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u116 Z1863 116),Z5628,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2855,Z7127,Z2855,Z2855⟩⟩,⟨⟨Z637,(R Z4091 u78 78),Z637,Z637⟩,⟨Z1353,(R (R Z4972 u78 78) u112 112),Z1353,Z1353⟩,⟨(R u102 Z2057 102),Z6716,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 Z3201 126),(R (R Z7254 u28 28) u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4350,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1577 u63 63),(R Z5228 u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2401,(R Z6819 u28 28),Z2401,Z2401⟩,⟨Z3428,Z7467,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R Z7592 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z4408,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1614,(R Z5292 u112 112),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6860,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3670,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,(R (R Z4737 u76 76) u78 78),Z1074,Z1074⟩,⟨Z1767,(R Z5488 u112 112),Z1767,Z1767⟩,⟨Z2719,(R Z7040 u75 75),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z402 1),Z3919,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,(R Z4894 u76 76),Z1222,Z1222⟩,⟨(R u102 Z1956 102),(R Z5691 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u116 Z2911 116),Z7166,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z713 7),Z4198,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1424,(R Z4999 u78 78),Z1424,Z1424⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6747,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7301,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3548,Z7668,(R u65 Z34 65)⟩,⟨Z935,Z4482,Z935,Z935⟩,⟨Z1646,(R Z5333 u112 112),Z1646,Z1646⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6893,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3757,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1110,(R Z4780 u76 76),Z1110,Z1110⟩,⟨Z1814,(R Z5552 u112 112),Z1814,Z1814⟩,⟨(R Z2770 u125 125),(R Z7072 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4019 u76 76),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1268 121),(R Z4935 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1987 7),(R Z5818 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z7199 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z759,Z4255,Z759,Z759⟩,⟨Z1475,(R (R Z5037 u78 78) u112 112),Z1475,Z1475⟩,⟨(R u108 Z2217 108),Z6767,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3339,Z7377,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R Z7745 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),Z4635,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u1 Z1675 1),Z5394,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2635 u52 52),Z6919,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3806,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R Z4822 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z1849 108),Z5578,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2832,Z7101,Z2832,Z2832⟩⟩,⟨⟨Z551,(R Z4063 u78 78),Z551,Z551⟩,⟨Z1320,(R Z4957 u78 78),Z1320,Z1320⟩,⟨(R u71 Z2023 71),(R Z5847 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7230 u75 75),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4306,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u126 Z1539 126),Z5203,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2332,Z6794,Z2332,Z2332⟩,⟨Z3385,Z7443,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3633,Z159,Z159⟩,⟨Z1023,Z4676,Z1023,Z1023⟩,⟨(R Z1735 u38 38),Z5431,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,Z6964,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z362 71),Z3841,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,(R Z4871 u76 76),Z1191,Z1191⟩,⟨(R Z1893 u38 38),(R Z5634 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2860 127),(R Z7131 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4096 u78 78) u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1363 u28 28),(R Z4977 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u102 Z2072 102),(R Z6721 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3242 127),(R Z7260 u75 75),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u65 Z847 65),Z4359,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1581,Z5241,Z1581,Z1581⟩,⟨Z2423,(R Z6829 u28 28),Z2423,Z2423⟩,⟨Z3437,(R Z7491 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7605,(R u65 Z20 65)⟩,⟨(R u84 Z902 84),Z4416,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5296 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),Z6869,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3692,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1079,(R (R Z4743 u76 76) u78 78),Z1079,Z1079⟩,⟨Z1773,(R Z5492 u112 112),Z1773,Z1773⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7047 u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z3963,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),(R Z4921 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z1963 102),(R Z5797 u112 112),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u116 Z2921 116),(R Z7179 u75 75),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z720 7),Z4223,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1431 84),(R Z5023 u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6751 u75 75),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3317,Z7325,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R Z7691 u28 28),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),Z4494,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1653,Z5344,Z1653,Z1653⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6898,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3775,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R (R Z4792 u76 76) u112 112),Z1124,Z1124⟩,⟨Z1818,Z5560,Z1818,Z1818⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7079,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z497,(R (R Z4024 u76 76) u112 112),Z497,Z497⟩,⟨(R u121 Z1276 121),(R Z4940 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1995 7),Z5823,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7207 u75 75),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z769,Z4266,Z769,Z769⟩,⟨Z1484,(R Z5042 u78 78),Z1484,Z1484⟩,⟨Z2226,Z6773,Z2226,Z2226⟩,⟨Z3353,(R Z7413 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R Z7751 u28 28),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4649 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u65 Z1694 65),(R Z5399 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2644 116),Z6926,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z4829 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z1853 108),(R Z5591 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2847 u63 63),(R Z7108 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4071 u78 78),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1331,(R Z4961 u78 78),Z1331,Z1331⟩,⟨Z2047,Z5854,Z2047,Z2047⟩,⟨(R u121 Z3060 121),(R Z7240 u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4318,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z6799,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3412,(R Z7447 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3644,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1046,Z4686,Z1046,Z1046⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5440,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6975,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3860,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1202,(R Z4877 u76 76),Z1202,Z1202⟩,⟨(R u102 Z1898 102),Z5639,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u127 Z2868 127),Z7138,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z653,(R Z4100 u78 78),Z653,Z653⟩,⟨Z1372,(R (R Z4984 u78 78) u112 112),Z1372,Z1372⟩,⟨(R u57 Z2097 57),Z6732,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3246 127),(R Z7271 u75 75),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u65 Z854 65),Z4386,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1586 127),Z5245,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2439 127),Z6838,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3446,(R Z7512 u28 28),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨Z873,(R Z4395 u112 112),Z873,Z873⟩,⟨(R u127 Z1592 127),Z5282,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2449 u112 112),(R Z6843 u28 28),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3654,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z4711,Z1056,Z1056⟩,⟨(R u106 Z1752 106),Z5476,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6994 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨(R u84 Z1209 84),(R (R Z4885 u76 76) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z1905 102),Z5674,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7151,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z663,(R Z4107 u78 78),Z663,Z663⟩,⟨Z1389,(R Z4989 u78 78),Z1389,Z1389⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6738 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u127 Z3257 127),(R Z7286 u75 75),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,(R Z7633 u28 28),(R u65 Z26 65)⟩,⟨Z907,(R Z4442 u112 112),Z907,Z907⟩,⟨Z1637,Z5310,Z1637,Z1637⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z294 u78 78),Z3716,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4748 u76 76) u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1790,Z5500,Z1790,Z1790⟩,⟨Z2757,Z7057,Z2757,Z2757⟩⟩,⟨⟨Z441,(R Z3986 u76 76),Z441,Z441⟩,⟨(R u57 Z1239 57),(R Z4928 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5804,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2941 57),(R Z7189 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4238,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1447,(R (R Z5029 u78 78) u112 112),Z1447,Z1447⟩,⟨Z2207,(R Z6756 u75 75),Z2207,Z2207⟩,⟨Z3325,Z7347,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,Z7712,(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z4610,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1658,Z5354,Z1658,Z1658⟩,⟨Z2605,(R Z6905 u75 75),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z321 71),Z3783,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z4810 u76 76),Z1129,Z1129⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5567 u112 112),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7088,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z514,(R Z4042 u76 76),Z514,Z514⟩,⟨Z1288,(R Z4947 u78 78),Z1288,Z1288⟩,⟨(R u71 Z2012 71),Z5835,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z7218 u75 75),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z776,(R Z4288 u112 112),Z776,Z776⟩,⟨(R Z1496 u125 125),(R Z5049 u78 78),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R Z6783 u28 28),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3373,(R Z7424 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3615,Z7776,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4655 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u65 Z1703 65),Z5413,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6940,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),Z3829,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z4834 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z1859 108),(R Z5625 u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2852,Z7121,Z2852,Z2852⟩⟩,⟨⟨Z620,(R Z4086 u78 78),Z620,Z620⟩,⟨(R Z1340 u122 122),(R Z4967 u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2053 u38 38),Z6713,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7250 u28 28) u75 75),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4342 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1559,Z5219,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6811,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3424,Z7461,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7589 u28 28),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z4402,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1598 127),Z5287,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6851,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3663,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R Z4734 u76 76) u78 78),Z1070,Z1070⟩,⟨(R u102 Z1757 102),Z5483,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7002,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3895 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u84 Z1219 84),(R Z4890 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z1951 102),(R Z5688 u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 Z2905 116),Z7158,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z705,(R Z4115 u78 78),Z705,Z705⟩,⟨(R Z1393 u75 75),(R Z4996 u78 78),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2125 121),Z6742,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7297 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R Z7647 u28 28),(R u65 Z31 65)⟩,⟨Z917,Z4461,Z917,Z917⟩,⟨Z1641,Z5324,Z1641,Z1641⟩,⟨Z2556,Z6890,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z306 7),Z3750,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R Z4776 u76 76),Z1105,Z1105⟩,⟨Z1805,Z5515,Z1805,Z1805⟩,⟨(R Z2766 u125 125),Z7069,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z454,(R Z4002 u76 76),Z454,Z454⟩,⟨(R u57 Z1248 57),(R Z4932 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1981 7),Z5809,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7194 u75 75),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z751 71),Z4246,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5033 u78 78),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2213 u44 44),(R Z6761 u75 75),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3333,(R Z7357 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R Z7741 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z997 84),Z4627,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1668 1),Z5387,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2632,(R Z6912 u75 75),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),Z3801,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z4819 u76 76) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z1846 108),Z5572,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2826,(R Z7097 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z519,(R Z4058 u78 78),Z519,Z519⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4952 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2019 71),(R Z5841 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),(R Z7224 u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z780,Z4298,Z780,Z780⟩,⟨(R u126 Z1530 126),Z5196,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2310,Z6788,Z2310,Z2310⟩,⟨Z3380,(R Z7434 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,Z7822,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4666 u112 112),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1715,Z5426,Z1715,Z1715⟩,⟨Z2657,Z6953,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z343 7),Z3835,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),(R Z4868 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5630,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u127 Z2856 127),(R Z7128 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z641,(R Z4092 u78 78),Z641,Z641⟩,⟨Z1355,(R Z4973 u78 78),Z1355,Z1355⟩,⟨(R u102 Z2059 102),Z6717,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 Z3203 126),(R (R Z7256 u28 28) u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4354,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1578 u63 63),Z5230,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2402,Z6822,Z2402,Z2402⟩,⟨Z3430,Z7469,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R Z7594 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),Z4410,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5293 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),Z6862,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨Z1075,(R (R Z4738 u76 76) u78 78),Z1075,Z1075⟩,⟨Z1768,(R Z5489 u112 112),Z1768,Z1768⟩,⟨Z2735,(R Z7041 u75 75),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z405 1),Z3923,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1223,(R Z4895 u76 76),Z1223,Z1223⟩,⟨(R u102 Z1957 102),(R Z5789 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2914,(R Z7173 u75 75),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z714 7),Z4199,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1425 84),(R Z5000 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6748 u75 75),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7314,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7673,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z4486 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1649,Z5334,Z1649,Z1649⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6894,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3760,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R Z4781 u76 76),Z1114,Z1114⟩,⟨Z1815,Z5556,Z1815,Z1815⟩,⟨(R Z2771 u125 125),Z7075,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4021 u76 76) u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1270 121),(R Z4937 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1990 7),(R Z5819 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7202 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z761,Z4258,Z761,Z761⟩,⟨Z1476,(R (R Z5038 u78 78) u112 112),Z1476,Z1476⟩,⟨(R u108 Z2220 108),(R Z6769 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3341,Z7378,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R Z7747 u28 28),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4640,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1680,Z5395,Z1680,Z1680⟩,⟨(R u116 Z2640 116),Z6920,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3809,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z4823 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u116 Z1850 116),Z5584,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2837,Z7102,Z2837,Z2837⟩⟩,⟨⟨Z557,(R Z4066 u78 78),Z557,Z557⟩,⟨Z1322,(R Z4958 u78 78),Z1322,Z1322⟩,⟨Z2030,(R Z5848 u112 112),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7232 u75 75),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z4308,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u126 Z1541 126),Z5205,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,⟨Z3386,(R Z7444 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3635,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1032,Z4679,Z1032,Z1032⟩,⟨(R (R Z1738 u38 38) u42 42),Z5435,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u116 Z2695 116),Z6971,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,(R Z4872 u76 76),Z1196,Z1196⟩,⟨(R Z1894 u38 38),(R Z5635 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2862 127),(R Z7132 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4097 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1364 u28 28),(R Z4979 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2081 u112 112),Z6724,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u127 Z3243 127),(R Z7265 u75 75),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u65 Z849 65),Z4362,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1582,Z5242,Z1582,Z1582⟩,⟨(R Z2426 u63 63),Z6831,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3441,Z7494,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z7607,(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z4422,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5298,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z6875,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z271 u38 38),Z3694,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1082,(R (R (R Z4744 u76 76) u78 78) u112 112),Z1082,Z1082⟩,⟨Z1779,Z5494,Z1779,Z1779⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7048 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z3967,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),(R Z4922 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z1966 102),(R Z5798 u112 112),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u116 Z2923 116),(R Z7181 u75 75),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4225 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1433,(R Z5024 u78 78),Z1433,Z1433⟩,⟨Z2189,(R Z6752 u75 75),Z2189,Z2189⟩,⟨Z3318,Z7332,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3568,(R Z7692 u28 28),(R u1 Z40 1)⟩,⟨Z943,Z4502,Z943,Z943⟩,⟨Z1654,(R Z5345 u112 112),Z1654,Z1654⟩,⟨(R u116 Z2589 116),Z6900,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3776,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R Z4800 u76 76),Z1125,Z1125⟩,⟨Z1819,Z5562,Z1819,Z1819⟩,⟨(R u126 Z2807 126),Z7081,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z499,(R Z4026 u76 76),Z499,Z499⟩,⟨(R u121 Z1277 121),(R Z4943 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),Z5825,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z7210 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z770,Z4278,Z770,Z770⟩,⟨Z1485,(R Z5043 u78 78),Z1485,Z1485⟩,⟨(R Z2241 u75 75),Z6774,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3355,Z7416,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3611,(R Z7753 u28 28),Z87⟩,⟨(R u84 Z1007 84),(R Z4650 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1695 65),(R Z5400 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),Z6931,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3824,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z4830 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z1855 108),Z5617,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2848,Z7110,Z2848,Z2848⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4073 u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1336 u122 122),(R Z4962 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2048,Z5857,Z2048,Z2048⟩,⟨Z3071,(R Z7241 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z4322,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1554,Z5214,Z1554,Z1554⟩,⟨(R (R Z2345 u110 110) u125 125),Z6801,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3413,(R Z7448 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3645,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1049,Z4688,Z1049,Z1049⟩,⟨(R u102 Z1744 102),Z5446,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6976,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3861,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u20 20),(R Z4878 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z1899 102),Z5641,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2869 127),Z7140,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z654,(R Z4102 u78 78),Z654,Z654⟩,⟨Z1376,(R Z4985 u78 78),Z1376,Z1376⟩,⟨(R u57 Z2099 57),Z6733,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3247 127),(R Z7272 u75 75),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u65 Z856 65),Z4387,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1588 127),Z5250,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),(R Z6839 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3449,Z7515,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R Z7578 u28 28),(R u1 Z6 1)⟩,⟨Z881,(R Z4396 u112 112),Z881,Z881⟩,⟨(R u127 Z1594 127),Z5283,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u46 Z2458 46),(R Z6845 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3656,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z4714,Z1058,Z1058⟩,⟨(R u106 Z1753 106),Z5478,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6995 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z387,Z3868,Z387,Z387⟩,⟨Z1212,(R (R Z4886 u76 76) u112 112),Z1212,Z1212⟩,⟨Z1911,(R Z5680 u112 112),Z1911,Z1911⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7152,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4110 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1390 u75 75),(R Z4993 u78 78),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6739,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7291 u75 75),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3530,Z7636,(R u65 Z28 65)⟩,⟨Z908,(R Z4443 u112 112),Z908,Z908⟩,⟨Z1638,Z5318,Z1638,Z1638⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3722,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4749 u76 76) u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1791,Z5501,Z1791,Z1791⟩,⟨Z2758,(R Z7058 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z443,(R Z3990 u76 76),Z443,Z443⟩,⟨(R u57 Z1242 57),(R Z4929 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5805,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2945 57),(R Z7191 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4239,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1461,(R Z5030 u78 78),Z1461,Z1461⟩,⟨Z2209,(R Z6757 u75 75),Z2209,Z2209⟩,⟨Z3326,(R Z7354 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3575,Z7713,(R u1 Z45 1)⟩,⟨(R u84 Z952 84),Z4614,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1659,(R Z5356 u112 112),Z1659,Z1659⟩,⟨(R Z2611 u122 122),(R Z6906 u75 75),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3784,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z4811 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5568 u112 112),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z2816 126),Z7090,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z515,(R Z4053 u78 78),Z515,Z515⟩,⟨Z1296,(R Z4948 u78 78),Z1296,Z1296⟩,⟨(R u71 Z2013 71),(R Z5838 u112 112),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),(R Z7219 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z777,Z4290,Z777,Z777⟩,⟨(R Z1497 u125 125),(R Z5051 u78 78),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨Z3375,Z7427,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,Z7777,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4659 u112 112),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u65 Z1704 65),Z5415,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6947,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),Z3830,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z4835 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5626,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u127 Z2853 127),Z7122,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z621,(R Z4087 u78 78),Z621,Z621⟩,⟨Z1341,(R Z4970 u78 78),Z1341,Z1341⟩,⟨(R Z2054 u38 38),(R Z6714 u75 75),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7251 u28 28) u75 75),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u1 Z821 1),(R Z4344 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1564,Z5220,Z1564,Z1564⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6813,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3425,Z7463,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z7590 u28 28),(R u1 Z14 1)⟩,⟨(R Z888 u20 20),Z4406,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1600,Z5289,Z1600,Z1600⟩,⟨Z2507,Z6856,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3665,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R (R Z4735 u76 76) u78 78),Z1072,Z1072⟩,⟨(R u106 Z1758 106),Z5485,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7017,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3899 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1220 84),(R Z4891 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z1953 102),(R Z5689 u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u116 Z2909 116),Z7162,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4191,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1421,(R Z4997 u78 78),Z1421,Z1421⟩,⟨(R u121 Z2126 121),Z6743,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7298,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R Z7651 u28 28),(R u65 Z32 65)⟩,⟨Z928,Z4462,Z928,Z928⟩,⟨Z1642,Z5325,Z1642,Z1642⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),Z3753,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1107,(R (R Z4777 u76 76) u112 112),Z1107,Z1107⟩,⟨Z1808,Z5524,Z1808,Z1808⟩,⟨(R Z2767 u125 125),Z7070,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4014 u76 76),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1251 57),(R Z4933 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1984 7),Z5814,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7195 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z754 u75 75),Z4248,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5034 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2214 u44 44),(R Z6763 u75 75),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3335,(R Z7359 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R Z7742 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z998 84),Z4628,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1672 1),(R Z5390 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,(R Z6916 u75 75),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z328 71),Z3803,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z4820 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u116 Z1847 116),Z5575,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2828,Z7099,Z2828,Z2828⟩⟩,⟨⟨Z547,(R Z4059 u78 78),Z547,Z547⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4953 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2021 71),(R Z5844 u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3048 121),(R Z7227 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z782,Z4302,Z782,Z782⟩,⟨(R u126 Z1533 126),(R Z5201 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2313,Z6790,Z2313,Z2313⟩,⟨Z3382,Z7437,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3627,Z141,Z141⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4667 u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1728,Z5428,Z1728,Z1728⟩,⟨Z2658,Z6958,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z344 7),Z3839,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z4869 u76 76) u112 112),Z1182,Z1182⟩,⟨Z1871,(R Z5632 u112 112),Z1871,Z1871⟩,⟨Z2858,(R Z7129 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z644,(R (R Z4094 u78 78) u112 112),Z644,Z644⟩,⟨Z1358,(R Z4974 u78 78),Z1358,Z1358⟩,⟨(R u102 Z2068 102),Z6719,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 Z3208 126),(R Z7257 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4355,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1579 u63 63),Z5233,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2406,Z6823,Z2406,Z2406⟩,⟨Z3433,Z7471,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7596 u28 28),(R u1 Z18 1)⟩,⟨Z897,Z4411,Z897,Z897⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5294 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6863,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z268,Z3690,Z268,Z268⟩,⟨Z1076,(R (R Z4739 u76 76) u78 78),Z1076,Z1076⟩,⟨Z1770,(R Z5490 u112 112),Z1770,Z1770⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7043 u28 28) u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z3927,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z4899 u76 76),Z1224,Z1224⟩,⟨(R u102 Z1960 102),Z5793,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u116 Z2916 116),(R Z7176 u75 75),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4206,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1427,(R Z5021 u78 78),Z1427,Z1427⟩,⟨(R u106 Z2171 106),(R Z6749 u75 75),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3303 126),Z7320,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R Z7689 u28 28),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4488 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1651,Z5338,Z1651,Z1651⟩,⟨(R (R Z2584 u52 52) u58 58),Z6895,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3762,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z4782 u76 76),Z1119,Z1119⟩,⟨Z1816,Z5557,Z1816,Z1816⟩,⟨(R u126 Z2800 126),Z7076,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4022 u76 76) u112 112),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u121 Z1271 121),(R Z4938 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1992 7),(R Z5820 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7203 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z764,Z4259,Z764,Z764⟩,⟨Z1479,(R (R Z5039 u78 78) u112 112),Z1479,Z1479⟩,⟨(R u108 Z2221 108),Z6771,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3351,(R Z7401 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3606,(R Z7748 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),Z4642,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1689 65),(R Z5397 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),(R Z6922 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3818,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z4824 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1851,Z5589,Z1851,Z1851⟩,⟨Z2838,Z7106,Z2838,Z2838⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4067 u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1326,(R (R Z4959 u78 78) u112 112),Z1326,Z1326⟩,⟨Z2035,(R Z5850 u112 112),Z2035,Z2035⟩,⟨(R u121 Z3058 121),(R Z7237 u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z4314,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u126 Z1544 126),Z5206,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3388,(R Z7445 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z163,Z3641,Z163,Z163⟩,⟨Z1041,Z4682,Z1041,Z1041⟩,⟨(R u102 Z1739 102),(R Z5436 u112 112),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6972 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3858,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1197,(R Z4873 u76 76),Z1197,Z1197⟩,⟨(R Z1895 u38 38),(R Z5636 u112 112),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u127 Z2865 127),(R Z7134 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4098 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1365 u28 28),(R Z4982 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨(R u127 Z3244 127),(R Z7267 u75 75),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u65 Z851 65),Z4370,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1583 127),Z5243,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2427 u63 63),Z6832,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3443,(R Z7502 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,Z7612,(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z4423,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1633,Z5301,Z1633,Z1633⟩,⟨(R u121 Z2541 121),Z6877,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u102 Z286 102),Z3696,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1088,(R (R Z4745 u76 76) u78 78),Z1088,Z1088⟩,⟨Z1782,Z5495,Z1782,Z1782⟩,⟨(R Z2745 u61 61),(R Z7050 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3974 u76 76) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z4923 u78 78),Z1228,Z1228⟩,⟨(R u102 Z1969 102),(R Z5799 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2924,(R Z7182 u75 75),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z723 7),(R Z4227 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1435 84),(R Z5025 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2200,(R Z6753 u75 75),Z2200,Z2200⟩,⟨Z3319,(R Z7333 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,Z7698,(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z4506,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1655,Z5346,Z1655,Z1655⟩,⟨(R u116 Z2590 116),(R Z6902 u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3778,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R Z4804 u76 76),Z1126,Z1126⟩,⟨Z1822,Z5563,Z1822,Z1822⟩,⟨(R u126 Z2809 126),Z7083,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z500,(R Z4030 u76 76),Z500,Z500⟩,⟨(R u121 Z1279 121),(R Z4944 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1997 7),Z5826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z7214 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z771,Z4279,Z771,Z771⟩,⟨Z1487,(R Z5044 u78 78),Z1487,Z1487⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6779,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3357,Z7418,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3612,(R Z7754 u28 28),Z88⟩,⟨(R u84 Z1008 84),(R Z4651 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1698 65),(R Z5401 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),Z6934,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3825,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R (R Z4831 u76 76) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u116 Z1856 116),(R Z5618 u112 112),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2849 u63 63),Z7112,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z599,(R Z4074 u78 78),Z599,Z599⟩,⟨(R Z1337 u122 122),(R Z4963 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2049,Z5858,Z2049,Z2049⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7243 u75 75),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z811,Z4334,Z811,Z811⟩,⟨Z1555,(R Z5215 u112 112),Z1555,Z1555⟩,⟨(R (R Z2346 u110 110) u125 125),Z6805,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3415,(R Z7450 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3647,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1051,Z4696,Z1051,Z1051⟩,⟨(R u106 Z1746 106),(R Z5447 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6977,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3862,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1204 u20 20),(R Z4880 u76 76),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u102 Z1900 102),Z5643,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2874,Z7145,Z2874,Z2874⟩⟩,⟨⟨(R u46 Z656 46),(R Z4103 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1378,(R Z4986 u78 78),Z1378,Z1378⟩,⟨(R Z2105 u42 42),Z6734,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3254 127),(R Z7273 u75 75),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z859,Z4391,Z859,Z859⟩,⟨(R u127 Z1589 127),(R Z5251 u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),(R Z6840 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3452,(R Z7526 u28 28),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38066 ok38066)
